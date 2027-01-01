package com.eignex.klause.meta.coreguided

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact

@InternalKlauseApi
class SeparableObjectiveView private constructor(
    val problem: BakedProblem,
    val sourceObjective: LinearObjective,
    val objective: LinearObjective,
) {
    @InternalKlauseApi
    class Preparer internal constructor(
        private val problem: BakedProblem,
        private val source: LinearObjective,
    ) {
        private var currentCancellation: ExecutionControl = ExecutionControl.Never
        private val steps: Iterator<Unit> = sequence {
            result = try {
                expand()?.let { SeparableObjectiveView(problem, source, it) }
            } catch (_: CheckedLongOverflowException) {
                null
            }
        }.iterator()

        var result: SeparableObjectiveView? = null
            private set

        var isDone: Boolean = false
            private set

        fun advance(cancellation: ExecutionControl): Boolean {
            if (isDone) return true
            currentCancellation = cancellation
            try {
                while (!cancellation()) {
                    if (!steps.hasNext()) {
                        isDone = true
                        break
                    }
                    steps.next()
                }
            } finally {
                currentCancellation = ExecutionControl.Never
            }
            return isDone
        }

        private suspend fun SequenceScope<Unit>.expand(): LinearObjective? {
            val root = resolveRoot() ?: return null
            val definitions = indexDefinitions()
            val selection = if (definitions[root] != null) selectDefinitions(root, definitions) else null
            val terms = selection?.let {
                val inDegree = computeInDegrees(it)
                propagateTopological(root, source.intCoefficientValues[root], it, inDegree)
            } ?: return null
            chargeAndCheck(
                2L * problem.numIntVars +
                    source.boolWeightValues.size.toLong() +
                    source.realCoefficientValues.size.toLong(),
            )
            val coefficients = LongArray(problem.numIntVars)
            terms.leafCoefficients.forEach { variable, coefficient -> coefficients[variable] = coefficient }
            return source.copy(intCoefficients = coefficients, constant = terms.constant)
        }

        private suspend fun SequenceScope<Unit>.resolveRoot(): Int? {
            if (!eligible()) return null
            val headerWork = source.boolWeightValues.size.toLong() +
                source.intCoefficientValues.size.toLong() +
                source.realCoefficientValues.size.toLong()
            chargeAndCheck(headerWork)
            val root = source.singleIntObjective()?.varId ?: return null
            val coefficient = source.intCoefficientValues[root]
            return if (coefficient != Long.MIN_VALUE && hasFiniteBounds(root)) root else null
        }

        private fun eligible(): Boolean = !problem.semantics.relaxesFeasibility &&
            problem.numRealVars == 0 &&
            source.intCoefficientValues.size <= problem.numIntVars &&
            source.boolWeightValues.size <= problem.numBoolVars &&
            source.intCoefficientValues.isNotEmpty()

        private fun hasFiniteBounds(variable: Int): Boolean =
            variable in 0 until problem.numIntVars &&
                problem.intBounds.hasLower(variable) &&
                problem.intBounds.hasUpper(variable)

        private suspend fun SequenceScope<Unit>.indexDefinitions(): MutableIntObjectMap<ArrayList<Linear>> {
            val definitions = MutableIntObjectMap<ArrayList<Linear>>()
            for (factor in problem.factors) {
                chargeAndCheck()
                val row = factor as? Linear ?: continue
                if (!row.isPlainIntegerRow || row.op != LinearOp.EQ) continue
                val constants = row.integerConstants ?: continue
                for (index in row.vars.indices) {
                    chargeAndCheck()
                    val coeff = constants.coeff(index)
                    if (coeff == 1L || coeff == -1L) {
                        val variable = row.vars[index]
                        val list = definitions[variable] ?: ArrayList<Linear>().also { definitions.put(variable, it) }
                        list.add(row)
                    }
                }
            }
            return definitions
        }

        // Select pivots breadth first before expanding terms, so a shared partner cannot
        // reverse an equality already chosen to define another coordinate.
        private suspend fun SequenceScope<Unit>.selectDefinitions(
            root: Int,
            definitions: MutableIntObjectMap<ArrayList<Linear>>,
        ): Selection? {
            val selected = MutableIntObjectMap<Linear>()
            val pivotIndices = MutableIntIntMap()
            val rows = HashSet<Linear>()
            val frontier = IntArrayDeque()
            val queued = IntHashSet()
            val reachable = IntArrayList()
            frontier.addLast(root)
            queued.add(root)
            while (frontier.isNotEmpty()) {
                chargeAndCheck()
                val variable = frontier.removeFirst()
                reachable.add(variable)
                val definition = firstUnusedDefinition(definitions[variable], rows) ?: continue
                selected.put(variable, definition)
                rows.add(definition)
                pivotIndices.put(variable, enqueuePartners(variable, definition, queued, frontier))
            }
            return if (selected[root] == null) null else Selection(selected, pivotIndices, reachable)
        }

        private suspend fun SequenceScope<Unit>.firstUnusedDefinition(
            candidates: ArrayList<Linear>?,
            usedRows: HashSet<Linear>,
        ): Linear? {
            if (candidates != null) {
                for (i in candidates.indices) {
                    chargeAndCheck()
                    val candidate = candidates[i]
                    if (candidate !in usedRows) return candidate
                }
            }
            return null
        }

        private suspend fun SequenceScope<Unit>.enqueuePartners(
            variable: Int,
            definition: Linear,
            queued: IntHashSet,
            frontier: IntArrayDeque,
        ): Int {
            val constants = checkNotNull(definition.integerConstants)
            var pivot = -1
            for (index in definition.vars.indices) {
                chargeAndCheck()
                val partner = definition.vars[index]
                if (partner == variable) {
                    pivot = index
                } else if (constants.coeff(index) != 0L && queued.add(partner)) {
                    frontier.addLast(partner)
                }
            }
            check(pivot >= 0) { "definition must contain its pivot variable" }
            return pivot
        }

        private suspend fun SequenceScope<Unit>.computeInDegrees(selection: Selection): MutableIntIntMap {
            val inDegree = MutableIntIntMap()
            for (i in 0 until selection.reachable.size) {
                chargeAndCheck()
                val variable = selection.reachable[i]
                val definition = selection.selected[variable] ?: continue
                val constants = checkNotNull(definition.integerConstants)
                val pivot = selection.pivotIndices.getOrDefault(variable, -1)
                for (index in definition.vars.indices) {
                    chargeAndCheck()
                    if (index == pivot || constants.coeff(index) == 0L) continue
                    val partner = definition.vars[index]
                    inDegree.put(partner, inDegree.getOrDefault(partner, 0) + 1)
                }
            }
            return inDegree
        }

        // Expand in topological order so shared subexpressions accumulate in linear time without recursion.
        private suspend fun SequenceScope<Unit>.propagateTopological(
            root: Int,
            rootCoefficient: Long,
            selection: Selection,
            inDegree: MutableIntIntMap,
        ): ExpandedTerms? {
            val ready = IntArrayDeque()
            for (i in 0 until selection.reachable.size) {
                chargeAndCheck()
                val variable = selection.reachable[i]
                if (inDegree.getOrDefault(variable, 0) == 0) ready.addLast(variable)
            }
            val pending = MutableIntLongMap()
            pending.put(root, rootCoefficient)
            val state = TopologicalState(pending, MutableIntLongMap(), inDegree, ready, source.constant)
            var processed = 0
            var valid = true
            while (ready.isNotEmpty()) {
                chargeAndCheck()
                val variable = ready.removeFirst()
                processed++
                val coefficient = pending.getOrDefault(variable, 0L)
                if (!hasFiniteBounds(variable) || coefficient == Long.MIN_VALUE) {
                    valid = false
                    break
                }
                val definition = selection.selected[variable]
                if (definition == null) {
                    if (coefficient != 0L) state.leafCoefficients.put(variable, coefficient)
                } else {
                    val pivot = selection.pivotIndices.getOrDefault(variable, -1)
                    if (!substituteDefinition(coefficient, definition, pivot, state)) {
                        valid = false
                        break
                    }
                }
            }
            return if (valid && processed == selection.reachable.size) {
                ExpandedTerms(state.leafCoefficients, state.constant)
            } else {
                null
            }
        }

        private suspend fun SequenceScope<Unit>.substituteDefinition(
            coefficient: Long,
            definition: Linear,
            pivot: Int,
            state: TopologicalState,
        ): Boolean {
            val constants = checkNotNull(definition.integerConstants)
            val multiplier = if (coefficient != 0L) mulExact(coefficient, constants.coeff(pivot)) else 0L
            if (multiplier != 0L) {
                val updated = addExact(state.constant, mulExact(multiplier, constants.bound))
                if (updated == Long.MIN_VALUE) return false
                state.constant = updated
            }
            var ok = true
            for (index in definition.vars.indices) {
                chargeAndCheck()
                if (index == pivot) continue
                val rowCoeff = constants.coeff(index)
                if (rowCoeff == 0L) continue
                val partner = definition.vars[index]
                if (multiplier != 0L) {
                    val term = mulExact(mulExact(multiplier, rowCoeff), -1L)
                    val merged = addExact(state.pending.getOrDefault(partner, 0L), term)
                    if (merged == Long.MIN_VALUE) {
                        ok = false
                        break
                    }
                    if (merged == 0L) state.pending.remove(partner) else state.pending.put(partner, merged)
                }
                val nextDegree = state.inDegree.getOrDefault(partner, 0) - 1
                state.inDegree.put(partner, nextDegree)
                if (nextDegree == 0) state.ready.addLast(partner)
            }
            return ok
        }

        private suspend fun SequenceScope<Unit>.chargeAndCheck(units: Long = 1L) {
            if (currentCancellation.stoppedAfter(units)) yield(Unit)
        }
    }

    @InternalKlauseApi
    companion object {
        fun prepare(problem: BakedProblem, objective: LinearObjective): Preparer = Preparer(problem, objective)

        fun create(
            problem: BakedProblem,
            objective: LinearObjective,
            cancellation: ExecutionControl = problem.cancellation,
        ): SeparableObjectiveView? {
            val preparer = prepare(problem, objective)
            return if (preparer.advance(cancellation)) preparer.result else null
        }
    }
}

private class Selection(
    val selected: MutableIntObjectMap<Linear>,
    val pivotIndices: MutableIntIntMap,
    val reachable: IntArrayList,
)

private class TopologicalState(
    val pending: MutableIntLongMap,
    val leafCoefficients: MutableIntLongMap,
    val inDegree: MutableIntIntMap,
    val ready: IntArrayDeque,
    var constant: Long,
)

private class ExpandedTerms(
    val leafCoefficients: MutableIntLongMap,
    val constant: Long,
)
