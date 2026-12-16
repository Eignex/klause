package com.eignex.klause.solver.objective

import com.eignex.klause.factor.arithmetic.saturatedIntegerPower
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.IndependentClauseEvaluation
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.definitionOutputSlots
import com.eignex.klause.localsearch.objectiveValue
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs

// Integer and Boolean definitions share a topological order and retain separate coordinate spaces.
internal class FunctionalObjective internal constructor(
    // Each term is a cone var evaluated through nodes, or a bare int leaf.
    private val terms: IntArray,
    termCoeffs: LongArray,
    constant: Long,
    private val minimize: Boolean,
    // Topological: every node's inputs are leaves or earlier nodes.
    nodes: List<Node>,
    // The decision vars local search should seed candidate moves on to descend this objective.
    val leafVars: IntArray,
    // Bool cone vars or bare bool leaves, e.g. OPB product terms over AND/OR indicators.
    private val boolTerms: IntArray = emptyIntArray(),
    private val boolTermCoeffs: LongArray = emptyLongArray(),
    boolNodes: List<BoolFold> = emptyList(),
    val boolLeafVars: IntArray = emptyIntArray(),
    definitions: List<DefinitionalSweep.SweepNode> = emptyList(),
    internal val booleanCostSweep: DefinitionalSweep? = null,
    private val compactFolds: List<BoolFoldDefinition> = emptyList(),
    private val booleanTerms: LinearObjective? = null,
    private val independentClauses: IndependentClauseEvaluation? = null,
) : IncrementalObjective {

    internal constructor(objectiveVar: Int, minimize: Boolean, nodes: List<Node>, leafVars: IntArray) :
        this(intArrayOf(objectiveVar), longArrayOf(1L), 0L, minimize, nodes, leafVars)

    // A negative varId marks a literal constant.
    class Operand internal constructor(val varId: Int, val const: Long) {
        fun value(valOf: (Int) -> Long): Long = if (varId >= 0) valOf(varId) else const
        companion object {
            fun v(id: Int) = Operand(id, 0L)
            fun c(value: Long) = Operand(-1, value)
        }
    }

    sealed interface Node {
        val out: Int
        fun compute(valOf: (Int) -> Long): Long
    }
    class Abs(override val out: Int, val a: Operand) : Node {
        override fun compute(valOf: (Int) -> Long): Long = abs(a.value(valOf))
    }
    class Extreme(override val out: Int, val ins: Array<Operand>, val max: Boolean) : Node {
        override fun compute(valOf: (Int) -> Long): Long {
            var acc = ins[0].value(valOf)
            for (k in 1 until ins.size) {
                val v = ins[k].value(valOf)
                acc = if (max) maxOf(acc, v) else minOf(acc, v)
            }
            return acc
        }
    }
    class Power(override val out: Int, val base: Operand, val exponent: Int) : Node {
        override fun compute(valOf: (Int) -> Long): Long = saturatedIntegerPower(base.value(valOf), exponent)
    }
    class Times(override val out: Int, val a: Operand, val b: Operand) : Node {
        override fun compute(valOf: (Int) -> Long): Long = a.value(valOf) * b.value(valOf)
    }
    class Plus(override val out: Int, val a: Operand, val b: Operand) : Node {
        override fun compute(valOf: (Int) -> Long): Long = a.value(valOf) + b.value(valOf)
    }

    // `outCoeff·out + Σ coeffs(k)·ins(k) = c`; the compiler guarantees the quotient is integral.
    class Lin(override val out: Int, val outCoeff: Long, val coeffs: LongArray, val ins: Array<Operand>, val c: Long) :
        Node {
        override fun compute(valOf: (Int) -> Long): Long {
            var rhs = c
            for (k in ins.indices) rhs -= coeffs[k] * ins[k].value(valOf)
            return rhs / outCoeff
        }
    }

    // `out ↔ ⋀ ins` (or `⋁` when not isAnd) over Lit-encoded literals, so a negated member is legal.
    class BoolFold(val out: Int, private val ins: IntArray, private val isAnd: Boolean) {
        fun compute(boolOf: (Int) -> Boolean): Boolean {
            var acc = isAnd
            for (lit in ins) {
                val v = if (Lit.isPositive(lit)) boolOf(Lit.variable(lit)) else !boolOf(Lit.variable(lit))
                acc = if (isAnd) acc && v else acc || v
                if (acc != isAnd) break
            }
            return acc
        }
    }

    private class Definition(
        val out: Int,
        val outIsBool: Boolean,
        val compute: ((Int) -> Long, (Int) -> Boolean) -> Long,
    )

    private val coneMemo = if (independentClauses == null) {
        ConeMemo(
            nodes, terms, termCoeffs, constant, boolNodes, boolTerms, boolTermCoeffs, definitions, compactFolds,
            booleanTerms?.boolWeightValues,
        )
    } else null

    internal fun prepareBooleanDelta(numBooleans: Int): Sequence<PreparedBooleanObjectiveDelta?> = when {
        terms.isNotEmpty() || coneMemo?.hasSourceDefinitions == false -> sequenceOf(PreparedBooleanObjectiveDelta(null))
        compactFolds.isNotEmpty() && boolTerms.isEmpty() -> sequenceOf(PreparedBooleanObjectiveDelta(null))
        compactFolds.isNotEmpty() -> BooleanObjectiveDelta.preparationFromFolds(
            compactFolds, boolTerms, boolTermCoeffs, minimize, numBooleans,
        )
        else -> BooleanObjectiveDelta.preparation(
            checkNotNull(coneMemo).sourceDefinitions, boolTerms, boolTermCoeffs, minimize, numBooleans,
        )
    }

    // Agrees with the cones wherever every cone variable holds its definition's value; null when a combined
    // coefficient leaves the Long range.
    internal val termForm: LinearObjective? =
        booleanTerms ?: termForm(terms, termCoeffs, constant, boolTerms, boolTermCoeffs)

    internal fun conesMaintained(maintains: (DefinitionalSweep.SweepNode) -> Boolean): Boolean =
        compactFolds.isEmpty() && coneMemo?.hasSourceDefinitions == true && coneMemo.sourceDefinitions.all(maintains)

    internal fun coneMaintenanceSteps(
        maintains: (DefinitionalSweep.SweepNode) -> Boolean,
    ): Sequence<Boolean?> = sequence {
        if (compactFolds.isNotEmpty() || coneMemo?.hasSourceDefinitions != true) {
            yield(false)
            return@sequence
        }
        for ((index, definition) in coneMemo.sourceDefinitions.withIndex()) {
            if (!maintains(definition)) {
                yield(false)
                return@sequence
            }
            if ((index + 1) % 256 == 0) yield(null)
        }
        yield(true)
    }

    private fun termForm(
        terms: IntArray,
        termCoeffs: LongArray,
        constant: Long,
        boolTerms: IntArray,
        boolTermCoeffs: LongArray,
    ): LinearObjective? {
        val sign = if (minimize) 1L else -1L
        return try {
            val ints = LongArray((terms.maxOrNull() ?: -1) + 1)
            for (k in terms.indices) ints[terms[k]] = addExact(ints[terms[k]], mulExact(sign, termCoeffs[k]))
            val bools = LongArray((boolTerms.maxOrNull() ?: -1) + 1)
            for (k in boolTerms.indices) {
                bools[boolTerms[k]] = addExact(bools[boolTerms[k]], mulExact(sign, boolTermCoeffs[k]))
            }
            LinearObjective(bools, ints, mulExact(sign, constant))
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    private fun objValue(intBase: (Int) -> Long, boolBase: (Int) -> Boolean): BigInt {
        val v = independentClauses?.evaluate(boolBase) ?: checkNotNull(coneMemo).evaluate(intBase, boolBase)
        return if (minimize) v else -v
    }

    // Flat slots in topological order avoid a boxed map on the per-move path. The value array is allocated
    // per evaluate, so one instance is safe to share across concurrent local-search workers.
    private class ConeMemo(
        nodes: List<Node>,
        private val terms: IntArray,
        private val termCoeffs: LongArray,
        private val constant: Long,
        boolNodes: List<BoolFold>,
        private val boolTerms: IntArray,
        private val boolTermCoeffs: LongArray,
        val sourceDefinitions: List<DefinitionalSweep.SweepNode>,
        private val compactFolds: List<BoolFoldDefinition>,
        private val weights: LongArray?,
    ) {
        private val nativeDefinitions = if (sourceDefinitions.isNotEmpty() || compactFolds.isNotEmpty()) {
            emptyList()
        } else {
            nodes.map { node -> Definition(node.out, false) { intOf, _ -> node.compute(intOf) } } +
                boolNodes.map { node ->
                    Definition(node.out, true) { _, boolOf -> if (node.compute(boolOf)) 1L else 0L }
                }
        }
        val hasSourceDefinitions: Boolean get() = nativeDefinitions.isEmpty()
        private val definitionCount = sourceDefinitions.size + compactFolds.size + nativeDefinitions.size
        private val intSlots = slots(false)
        private val boolSlots = slots(true)

        private fun slots(isBool: Boolean) = when {
            compactFolds.isNotEmpty() -> definitionOutputSlots(compactFolds) { if (isBool) it.out else null }
                .also { slots ->
                    if (isBool) for ((i, fold) in compactFolds.withIndex()) slots[fold.out] = i
                }
            hasSourceDefinitions -> definitionOutputSlots(sourceDefinitions) {
                if (it.outIsBool == isBool) it.out else null
            }
                .also { slots ->
                    for ((i, node) in sourceDefinitions.withIndex()) if (node.outIsBool == isBool) slots[node.out] = i
                }
            else -> definitionOutputSlots(nativeDefinitions) { if (it.outIsBool == isBool) it.out else null }
                .also { slots ->
                    for ((i, node) in nativeDefinitions.withIndex()) if (node.outIsBool == isBool) slots[node.out] = i
                }
        }

        private inline fun forEachBooleanTerm(visit: (Int, Long) -> Unit) {
            if (weights == null) {
                for (i in boolTerms.indices) visit(boolTerms[i], boolTermCoeffs[i])
            } else {
                for (id in weights.indices) {
                    val weight = weights[id]
                    if (weight != 0L) visit(id, weight)
                }
            }
        }

        fun evaluate(intBase: (Int) -> Long, boolBase: (Int) -> Boolean): BigInt {
            val values = LongArray(definitionCount)
            val intOf: (Int) -> Long = { id ->
                val slot = intSlots[id]
                if (slot >= 0) values[slot] else intBase(id)
            }
            val boolOf: (Int) -> Boolean = { id ->
                val slot = boolSlots[id]
                if (slot >= 0) values[slot] != 0L else boolBase(id)
            }
            if (compactFolds.isEmpty()) {
                for (i in sourceDefinitions.indices) {
                    values[i] = sourceDefinitions[i].objectiveValue(intOf, boolOf, intBase)
                }
            } else {
                for (i in compactFolds.indices) values[i] = compactFolds[i].objectiveValue(boolOf)
            }
            for (i in nativeDefinitions.indices) {
                values[i] = nativeDefinitions[i].compute(intOf, boolOf)
            }
            try {
                var total = constant
                for (k in terms.indices) total = addExact(total, mulExact(termCoeffs[k], intOf(terms[k])))
                forEachBooleanTerm { id, weight -> if (boolOf(id)) total = addExact(total, weight) }
                return bigIntOf(total)
            } catch (_: CheckedLongOverflowException) {
                var total = bigIntOf(constant)
                for (k in terms.indices) total += bigIntOf(termCoeffs[k]) * bigIntOf(intOf(terms[k]))
                forEachBooleanTerm { id, weight -> if (boolOf(id)) total += bigIntOf(weight) }
                return total
            }
        }
    }

    override fun evaluate(sample: Sample): Double =
        objValue({ id -> sample.intValue(id) }, { id -> sample.boolValue(id) }).toDouble()

    override fun evaluate(assignment: Assignment): Double =
        objValue({ id -> assignment.intValue(id) }, { id -> assignment.boolValue(id) }).toDouble()

    internal fun evaluateExact(assignment: Assignment): BigInt =
        objValue({ id -> assignment.intValue(id) }, { id -> assignment.boolValue(id) })

    internal fun evaluateExact(sample: Sample): BigInt =
        objValue({ id -> sample.intValue(id) }, { id -> sample.boolValue(id) })

    override fun deltaIfApplied(assignment: Assignment, move: Move): Double {
        val moved = MutableIntLongMap()
        val flipped = IntHashSet()
        collectMoves(move, moved, flipped)
        if (moved.isEmpty() && flipped.isEmpty()) return 0.0
        val cur = objValue({ id -> assignment.intValue(id) }, { id -> assignment.boolValue(id) })
        val nxt = objValue(
            { id -> moved.getOrDefault(id, assignment.intValue(id)) },
            { id -> if (id in flipped) !assignment.boolValue(id) else assignment.boolValue(id) },
        )
        return (nxt - cur).toDouble()
    }

    // Toggling nets out a bool var flipped an even number of times within a compound move.
    private fun collectMoves(move: Move, moved: MutableIntLongMap, flipped: IntHashSet) {
        when (move) {
            is Move.IntSet -> moved.put(move.varId, move.newValue)
            is Move.BoolFlip -> if (!flipped.remove(move.varId)) flipped.add(move.varId)
            is Move.RealSet -> {}
            is Move.Compound -> for (p in move.parts) collectMoves(p, moved, flipped)
        }
    }
}
