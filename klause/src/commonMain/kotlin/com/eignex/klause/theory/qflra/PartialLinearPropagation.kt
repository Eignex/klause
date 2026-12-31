package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Incremental partial linear implication propagation over reified static source rows and
// index-guarded disjunctions, backed by IncrementalLiraCore's live bounds and affine slack columns.
internal class PartialLinearPropagation(
    private val model: Problem,
    private val rowIndex: StaticSourceRowIndex,
    private val bools: IntArray,
    private val boolLevels: IntArray,
    private val coreProvider: () -> IncrementalLiraCore,
    private val lpProvider: () -> LpPropagator,
) {
    var enabled = false
    var incrementalAffine = false
    var incrementalSourceRows = false
    var cacheDeclines = false

    private var candidates: List<PreparedSourceRow>? = null
    private var candidateIndex: CandidateIndex? = null
    private val declines = HashMap<PreparedSourceRow, PartialLinearInputs>()
    private var inputModel: ExactLpModel? = null
    private var inputAffine = false
    private val sharedInputs = HashMap<ExactOrderedTerms, List<PartialLinearSide?>>()
    private var unchanged = 0L

    fun release() {
        sharedInputs.clear()
        inputModel = null
    }

    fun markBool(variable: Int) {
        candidateIndex?.markBool(variable, bools)
    }

    fun markRetractedBool(variable: Int) {
        candidateIndex?.let { index ->
            val activated = index.byActivator[variable]
            if (activated >= 0 && index.deferredWhileAssigned[activated]) {
                index.deferredWhileAssigned[activated] = false
                index.rows.pending.mark(activated)
            }
        }
    }

    fun markChangedIntVar(variable: Int, decisionLevel: Int) {
        candidateIndex?.let {
            it.markColumn(model.numRealVars + variable, decisionLevel, bools, boolLevels)
            it.markIntVar(variable)
        }
    }

    fun markAll() {
        candidateIndex?.let {
            it.rows.pending.all = true
            it.deferredWhileAssigned.fill(false)
            it.guarded.pending.all = rowIndex.indexGuardedDisjunctions.isNotEmpty()
        }
    }

    fun markGuardedAll() {
        candidateIndex?.guarded?.pending?.all = rowIndex.indexGuardedDisjunctions.isNotEmpty()
    }

    fun markComparison(ordered: ExactOrderedTerms, decisionLevel: Int) {
        val index = candidateIndex ?: return
        if (ordered.size == 0) return
        if (ordered.size == 1) {
            index.markColumn(ordered.columnAt(0), decisionLevel, bools, boolLevels)
            return
        }
        val core = coreProvider()
        val reduced = if (decisionLevel == 0) {
            val state = lpProvider().state
            if (core.hasDeclaredFixed || state != null) {
                stripFixed(ordered) { column ->
                    core.isDeclaredFixed(column) || state?.isRootFixed(column) == true
                }
            } else {
                ordered
            }
        } else if (core.hasDeclaredFixed) {
            stripFixed(ordered, core::isDeclaredFixed)
        } else {
            ordered
        }
        if (reduced.size == 1) {
            index.markColumn(reduced.columnAt(0), decisionLevel, bools, boolLevels)
        } else if (reduced.size > 1 && index.hasAffine) {
            index.markAffine(normalizeSmtTerm(reduced).ordered, decisionLevel, bools, boolLevels)
        }
    }

    // Null when nothing was implied.
    fun derive(
        current: SearchContext,
        operationStop: ExecutionControl,
        operationAccounting: WorkMeter?,
        lpStop: LinearOperationCancellation,
        completeTraversalObserved: Boolean,
        smtStats: SmtStatsSink?,
        acceptDecision: (SearchDecision, SearchContext) -> ComponentResult,
        onPublishedIntBound: (Int, Boolean) -> Unit = { _, _ -> },
    ): ComponentResult? {
        var visited = 0
        var deductions = 0
        var affineProbes = 0
        var affineDeductions = 0
        var indexDeductions = 0
        var terminal: ComponentResult? = null
        val previousUnchanged = unchanged
        try {
            val lp = lpProvider()
            val core = coreProvider()
            val state = lp.state ?: return null
            val candidateList = candidateRows(operationAccounting, lpStop) ?: return null
            val index = if (incrementalSourceRows) ensureIndex(candidateList, core) else null
            val fullCandidates = index == null || index.rows.pending.all
            val candidateCount = if (fullCandidates) candidateList.size else index.rows.pending.size
            var completedCandidates = true
            for (pos in 0 until candidateCount) {
                val candPos = if (fullCandidates) pos else index.rows.pending[pos]
                val prepared = candidateList[candPos]
                operationAccounting?.charge(1)
                if (lpStop.poll()) {
                    completedCandidates = false
                    break
                }
                visited++
                val variable = prepared.row.activator
                if (current.boolValue(variable) != null) {
                    if (index != null && variable in boolLevels.indices && boolLevels[variable] != 0) {
                        index.deferredWhileAssigned[candPos] = true
                    }
                    continue
                }
                val row = prepared.row
                operationAccounting?.charge(row.size.toLong() + prepared.booleans.size)
                if (prepared.booleans.any { it != variable && bools[it] == UNASSIGNED_BOOL }) continue
                val comparison = prepared.form.comparison(true) { bools[it] == LIRA_TRUE }
                val inputs = if (cacheDeclines) {
                    partialLinearInputs(
                        comparison, declines[prepared], core, lp, operationStop, operationAccounting, lpStop,
                    )
                } else {
                    null
                }
                // Only declines can be reused: a consequence needs fresh witnesses and trail premises.
                if (inputs != null && declines[prepared] == inputs) {
                    unchanged++
                    continue
                }
                val hasAffineSides = inputs == null ||
                    (inputs.sides.size >= 2 &&
                        (inputs.sides[inputs.sides.size - 2] != null || inputs.sides[inputs.sides.size - 1] != null))
                val affine = if (incrementalAffine && comparison.ordered.size > 1 && hasAffineSides) {
                    affineProbes++
                    core.affineImplication(comparison, operationStop)
                } else {
                    null
                }
                val bounds = ActiveSourceBounds(state, lp)
                val implication = affine ?: partialLinearImplication(comparison, bounds, operationStop)
                if (implication == null) {
                    if (inputs != null && !bounds.unavailable && !lpStop.poll()) {
                        declines[prepared] = inputs
                    }
                    continue
                }
                declines.remove(prepared)
                val rhs = prepared.booleans.filter { it != variable }.map { input ->
                    SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(input, bools[input] == LIRA_TRUE)))
                }
                val decision = SearchDecision.Bool(Lit.make(variable, implication.truth))
                val reason = current.explainAtoms(SearchAtomPremise.All(rhs + implication.premise), decision)
                    ?: continue
                operationAccounting?.charge(reason.literals.size.toLong() + rhs.size + 1L)
                if (lpStop.poll()) {
                    completedCandidates = false
                    break
                }
                val implied = current.imply(decision.literal, reason)
                if (implied !is ComponentResult.Consistent) {
                    terminal = implied
                    completedCandidates = false
                    break
                }
                val accepted = acceptDecision(decision, current)
                if (accepted !is ComponentResult.Consistent) {
                    terminal = accepted
                    completedCandidates = false
                    break
                }
                deductions++
                if (affine != null) affineDeductions++
            }
            if (completedCandidates) index?.rows?.pending?.clear()
            if (terminal == null && !lpStop.poll() && rowIndex.indexGuardedDisjunctions.isNotEmpty()) {
                val fullGuarded = index == null || index.guarded.pending.all
                val guardedCount = if (fullGuarded) {
                    rowIndex.indexGuardedDisjunctions.size
                } else {
                    index.guarded.pending.size
                }
                var completedGuarded = true
                for (pos in 0 until guardedCount) {
                    val guardedIdx = if (fullGuarded) pos else index.guarded.pending[pos]
                    val guarded = rowIndex.indexGuardedDisjunctions[guardedIdx]
                    if (rowIndex.sourceAssertionLevels[guarded.preparedIndex] >= 0) continue
                    operationAccounting?.charge(1)
                    if (lpStop.poll()) {
                        completedGuarded = false
                        break
                    }
                    val lo = current.intLowerBound(guarded.intVar) ?: continue
                    val hi = current.intUpperBound(guarded.intVar) ?: continue
                    if (lo >= hi || (guarded.value != lo && guarded.value != hi)) continue
                    val prepared = rowIndex.preparedRows[guarded.preparedIndex]
                    val comparison = prepared.form.comparison(true) { bools[it] == LIRA_TRUE }
                    val affine = if (incrementalAffine && comparison.ordered.size > 1) {
                        affineProbes++
                        core.affineImplication(comparison, operationStop)
                    } else {
                        null
                    }
                    val bounds = ActiveSourceBounds(state, lp)
                    val implication = affine ?: partialLinearImplication(comparison, bounds, operationStop)
                    if (implication == null || implication.truth || bounds.unavailable) continue
                    val boundPremise = if (guarded.value == lo) {
                        current.intLowerBoundPremise(guarded.intVar)
                    } else {
                        current.intUpperBoundPremise(guarded.intVar)
                    }
                    if (boundPremise === SearchAtomPremise.Unavailable) continue
                    val decision = if (guarded.value == lo) {
                        SearchDecision.IntAtLeast(guarded.intVar, guarded.value + 1L)
                    } else {
                        SearchDecision.IntAtMost(guarded.intVar, guarded.value - 1L)
                    }
                    val premise = SearchAtomPremise.All(listOf(boundPremise, implication.premise))
                    val published = current.publish(decision, premise)
                    if (published !is ComponentResult.Consistent) {
                        terminal = published
                        completedGuarded = false
                        break
                    }
                    onPublishedIntBound(guarded.intVar, guarded.value != lo)
                    indexDeductions++
                    if (affine != null) affineDeductions++
                }
                if (completedGuarded) index?.guarded?.pending?.clear()
            }
            return terminal ?: ComponentResult.Consistent.takeIf { deductions + indexDeductions > 0 }
        } finally {
            if (completeTraversalObserved && enabled) {
                smtStats?.observeCompleteSearchStage("PARTIAL_LINEAR_VISITED", visited.toLong())
                smtStats?.observeCompleteSearchStage("PARTIAL_LINEAR_DECLINE_REUSE", unchanged - previousUnchanged)
                smtStats?.observeCompleteSearchStage("PARTIAL_LINEAR_DEDUCTION", deductions.toLong())
                smtStats?.observeCompleteSearchStage("PARTIAL_LINEAR_AFFINE_PROBE", affineProbes.toLong())
                smtStats?.observeCompleteSearchStage("PARTIAL_LINEAR_AFFINE_DEDUCTION", affineDeductions.toLong())
            }
        }
    }

    private fun candidateRows(
        operationAccounting: WorkMeter?,
        lpStop: LinearOperationCancellation,
    ): List<PreparedSourceRow>? {
        candidates?.let { return it }
        operationAccounting?.charge(bools.size.toLong() + 1L)
        if (lpStop.poll()) return null
        val heads = IntArray(bools.size)
        for (prepared in rowIndex.preparedRows) {
            operationAccounting?.charge(1)
            if (lpStop.poll()) return null
            if (prepared.row.activator != LinearRow.ALWAYS) heads[prepared.row.activator]++
        }
        val list = ArrayList<PreparedSourceRow>()
        for (prepared in rowIndex.preparedRows) {
            operationAccounting?.charge(1)
            if (lpStop.poll()) return null
            val row = prepared.row
            if (prepared.disjunction || row.activator == LinearRow.ALWAYS || heads[row.activator] != 1) continue
            operationAccounting?.charge(row.size.toLong())
            if ((0 until row.size).none {
                    Term.isBool(row.ref(it)) && Lit.variable(Term.lit(row.ref(it))) == row.activator
                }
            ) {
                list += prepared
            }
        }
        operationAccounting?.charge(list.size.toLong() + 1L)
        if (lpStop.poll()) return null
        return list.toList().also { candidates = it }
    }

    private fun ensureIndex(candidateList: List<PreparedSourceRow>, core: IncrementalLiraCore): CandidateIndex {
        candidateIndex?.let { return it }
        val columns = model.numRealVars + model.numIntVars
        fun RowOccurrences.addTerms(row: Int, ordered: ExactOrderedTerms) =
            add(row, ordered, if (core.hasDeclaredFixed) stripFixed(ordered, core::isDeclaredFixed) else ordered)
        val rows = RowOccurrences(columns, model.numBoolVars, candidateList.size, all = true)
        val byActivator = IntArray(model.numBoolVars) { -1 }
        val activators = IntArray(candidateList.size)
        for (idx in candidateList.indices) {
            val prepared = candidateList[idx]
            val activator = prepared.row.activator
            activators[idx] = activator
            if (activator in byActivator.indices) byActivator[activator] = idx
            rows.addTerms(idx, prepared.form.ordered)
            for (b in prepared.booleans) if (b != activator) rows.addVariable(idx, b)
        }
        val disjunctions = rowIndex.indexGuardedDisjunctions
        val guarded = RowOccurrences(columns, model.numIntVars, disjunctions.size, all = disjunctions.isNotEmpty())
        for (idx in disjunctions.indices) {
            guarded.addVariable(idx, disjunctions[idx].intVar)
            guarded.addTerms(idx, rowIndex.preparedRows[disjunctions[idx].preparedIndex].form.ordered)
        }
        return CandidateIndex(rows, guarded, byActivator, activators).also { candidateIndex = it }
    }

    private fun partialLinearInputs(
        comparison: ExactComparison,
        previous: PartialLinearInputs?,
        core: IncrementalLiraCore,
        lp: LpPropagator,
        operationStop: ExecutionControl,
        operationAccounting: WorkMeter?,
        lpStop: LinearOperationCancellation,
    ): PartialLinearInputs? {
        val state = lp.state ?: return null
        if (inputModel !== state.model || inputAffine != incrementalAffine) {
            operationAccounting?.charge(sharedInputs.size.toLong() + 1L)
            if (lpStop.poll()) return null
            sharedInputs.clear()
            inputModel = state.model
            inputAffine = incrementalAffine
        }
        operationAccounting?.charge(4L)
        if (lpStop.poll()) return null
        sharedInputs[comparison.ordered]?.let { sides ->
            return if (previous != null && previous.bound == comparison.bound && previous.sides === sides) {
                previous
            } else {
                PartialLinearInputs(comparison.bound, sides)
            }
        }
        fun retain(inputs: PartialLinearInputs): PartialLinearInputs? {
            operationAccounting?.charge(4L)
            if (lpStop.poll()) return null
            sharedInputs[comparison.ordered] = inputs.sides
            return inputs
        }
        val affine = if (incrementalAffine && comparison.ordered.size > 1) {
            core.affineInputSides(comparison, operationStop) ?: return null
        } else {
            emptyList()
        }
        if (previous != null && previous.bound == comparison.bound &&
            previous.sides.size == comparison.ordered.size * 2 + affine.size
        ) {
            var unchangedSides = true
            var index = 0
            for (column in comparison.ordered.columns) {
                operationAccounting?.charge(3)
                if (lpStop.poll()) return null
                val metadata = state.model.column(column)
                if (metadata.tag != column || !metadata.origin.value.isZero) return null
                for (upper in 0..1) {
                    val side = state.activeSide(column, upper == 1)?.side
                    val retained = previous.sides[index++]
                    if (retained?.value != side?.number?.value || retained?.strict != side?.strict) {
                        unchangedSides = false
                    }
                }
            }
            for (side in affine) if (previous.sides[index++] != side) unchangedSides = false
            if (unchangedSides) return retain(previous)
        }
        val sides = ArrayList<PartialLinearSide?>(comparison.ordered.size * 2)
        for (column in comparison.ordered.columns) {
            operationAccounting?.charge(3)
            if (lpStop.poll()) return null
            val metadata = state.model.column(column)
            if (metadata.tag != column || !metadata.origin.value.isZero) return null
            for (upper in listOf(false, true)) {
                sides += state.activeSide(column, upper)?.side?.let { PartialLinearSide(it.number.value, it.strict) }
            }
        }
        sides += affine
        return retain(PartialLinearInputs(comparison.bound, sides))
    }

    private fun stripFixed(ordered: ExactOrderedTerms, isFixed: (Int) -> Boolean): ExactOrderedTerms {
        var fixedCount = 0
        for (i in 0 until ordered.size) {
            if (isFixed(ordered.columnAt(i))) fixedCount++
        }
        if (fixedCount == 0) return ordered
        val remaining = ordered.size - fixedCount
        val cols = IntArray(remaining)
        val coeffs = ArrayList<BigFraction>(remaining)
        var write = 0
        for (i in 0 until ordered.size) {
            val column = ordered.columnAt(i)
            if (!isFixed(column)) {
                cols[write++] = column
                coeffs.add(ordered.coefficientAt(i))
            }
        }
        return ExactOrderedTerms(cols, coeffs)
    }

    private class ActiveSourceBounds(
        private val state: LpExactState,
        private val lp: LpPropagator,
    ) : (Int, Boolean) -> ExplainedLinearBound? {
        // Set once a used bound has no premise, so the outcome cannot be explained or cached.
        var unavailable = false

        override fun invoke(column: Int, upper: Boolean): ExplainedLinearBound? {
            val metadata = state.model.column(column)
            if (metadata.tag != column || !metadata.origin.value.isZero) return null
            val active = state.activeSide(column, upper) ?: return null
            val premise = lp.activeBoundPremise(column, upper) ?: SearchAtomPremise.Unavailable
            if (premise === SearchAtomPremise.Unavailable) unavailable = true
            return ExplainedLinearBound(active.side.number.value, active.side.strict, premise)
        }
    }

    // The rows over each column, affine term and controlling variable, and those among them to visit again.
    private class RowOccurrences(columns: Int, variables: Int, rows: Int, all: Boolean) {
        private val byColumn = arrayOfNulls<IntArrayList>(columns)
        private val byVariable = arrayOfNulls<IntArrayList>(variables)
        private val byAffine = HashMap<ExactOrderedTerms, IntArrayList>()
        val pending = PendingIndices(rows, all)
        val hasAffine: Boolean get() = byAffine.isNotEmpty()

        fun add(row: Int, ordered: ExactOrderedTerms, reduced: ExactOrderedTerms) {
            for (column in ordered.columns) byColumn.addAt(column, row)
            if (reduced.size > 1) {
                byAffine.getOrPut(normalizeSmtTerm(reduced).ordered) { IntArrayList() }.add(row)
            }
        }

        fun addVariable(row: Int, variable: Int) = byVariable.addAt(variable, row)

        fun atColumn(column: Int): IntArrayList? = byColumn.getOrNull(column)

        fun atVariable(variable: Int): IntArrayList? = byVariable.getOrNull(variable)

        fun atAffine(key: ExactOrderedTerms): IntArrayList? = byAffine[key]

        fun mark(rows: IntArrayList?) {
            if (rows != null) for (i in 0 until rows.size) pending.mark(rows[i])
        }

        private fun Array<IntArrayList?>.addAt(index: Int, row: Int) {
            if (index in indices) (this[index] ?: IntArrayList().also { this[index] = it }).add(row)
        }
    }

    private class CandidateIndex(
        val rows: RowOccurrences,
        val guarded: RowOccurrences,
        val byActivator: IntArray,
        val activators: IntArray,
    ) {
        // Candidates skipped while their activator was assigned above root, so retraction re-queues them once.
        val deferredWhileAssigned = BooleanArray(activators.size)
        val hasAffine: Boolean get() = rows.hasAffine || guarded.hasAffine

        // Bounds asserted at a strictly lower level than an assigned activator survive its retraction, so record
        // deferred re-evaluation for that activator without visiting it while assigned.
        private fun markRelevant(
            candidates: IntArrayList?,
            decisionLevel: Int,
            bools: IntArray,
            boolLevels: IntArray,
        ) {
            if (candidates == null) return
            for (i in 0 until candidates.size) {
                val candidate = candidates[i]
                val activator = activators[candidate]
                if (activator !in bools.indices) continue
                if (bools[activator] == UNASSIGNED_BOOL) {
                    rows.pending.mark(candidate)
                } else if (boolLevels[activator] > decisionLevel) {
                    deferredWhileAssigned[candidate] = true
                }
            }
        }

        fun markColumn(column: Int, decisionLevel: Int, bools: IntArray, boolLevels: IntArray) {
            markRelevant(rows.atColumn(column), decisionLevel, bools, boolLevels)
            guarded.mark(guarded.atColumn(column))
        }

        fun markAffine(key: ExactOrderedTerms, decisionLevel: Int, bools: IntArray, boolLevels: IntArray) {
            markRelevant(rows.atAffine(key), decisionLevel, bools, boolLevels)
            guarded.mark(guarded.atAffine(key))
        }

        fun markBool(variable: Int, bools: IntArray) {
            val candidates = rows.atVariable(variable) ?: return
            for (i in 0 until candidates.size) {
                val activator = activators[candidates[i]]
                if (activator in bools.indices && bools[activator] == UNASSIGNED_BOOL) {
                    rows.pending.mark(candidates[i])
                }
            }
        }

        fun markIntVar(variable: Int) {
            guarded.mark(guarded.atVariable(variable))
        }
    }

    private companion object {
        const val UNASSIGNED_BOOL = -1
    }
}
