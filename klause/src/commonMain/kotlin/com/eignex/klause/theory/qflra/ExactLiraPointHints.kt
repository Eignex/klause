package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactRowForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.floatHintTruth
import com.eignex.klause.ir.holds
import com.eignex.klause.ir.linearRows
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundPredicate
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction

// Point-guided Boolean polarity hints and disjunction/disequality branch ordering for ExactLiraSearchComponent.
internal class ExactLiraPointHints(
    private val model: Problem,
    private val preparedRows: List<PreparedSourceRow>,
    private val exactForms: List<List<ExactRowForm>>,
    private val bools: IntArray,
    private val disjunctOwner: Any,
    private val operationStop: () -> ExecutionControl,
    private val operationAccounting: () -> WorkMeter?,
    private val parentStop: () -> ExecutionControl,
    private val observeStage: (String) -> Unit,
) {
    var defaultDisjunctionHints = false
    var useSourcePolarityForRetainedPoint = false
    var defaultRetired = false
        private set

    private var rows: List<PreparedSourceRow>? = null
    private var values: IntArray? = null
    private var cacheable = false
    private var point: List<BigFraction>? = null
    private var retainedRowValues: IntArray? = null
    private var retainedValues: IntArray? = null
    private var floatPoint: DoubleArray? = null
    private var retainedFloatValues: IntArray? = null
    private var level = -1
    private var stop = ExecutionControl.Never
    private val hintStop = LinearOperationCancellation(operationStop) { stop() }

    val hasRows: Boolean get() = rows != null

    fun beginOperation() = hintStop.begin()

    fun endOperation() = hintStop.end()

    fun clearActive() {
        values = null
    }

    fun snapshotValues(): IntArray? = values

    fun restoreValues(prior: IntArray?, decisionLevel: Int) {
        values = prior
        level = decisionLevel
    }

    fun retireDefault(smtStats: SmtStatsSink?) {
        if (rows != null) {
            defaultRetired = true
            release()
            smtStats?.hintUsage?.providerMissing()
        }
    }

    fun release() {
        defaultDisjunctionHints = false
        rows = null
        values = null
        point = null
        retainedRowValues = null
        retainedValues = null
        floatPoint = null
        retainedFloatValues = null
        cacheable = false
        level = -1
        stop = ExecutionControl.Never
    }

    fun available(context: SearchContext?, dirty: Boolean): Boolean {
        val current = context ?: return false
        return values != null && !dirty && current.decisionLevel == level &&
            !current.cancelled() && !stop() && !parentStop()()
    }

    fun prepare(
        hintControl: ExecutionControl,
        defaultOpening: Boolean,
        contextProvider: () -> SearchContext?,
        dirtyProvider: () -> Boolean,
    ): Pair<IntArray, SearchCandidateHints>? {
        if (model.numRealVars == 0 && (!defaultOpening || model.numIntVars == 0)) return null
        if (model.numBoolVars == 0 || model.numBoolVars > MAX_POINT_HINT_ENTRIES ||
            preparedRows.size > MAX_POINT_HINT_ENTRIES || hintControl()
        ) {
            return null
        }
        var entries = model.numRealVars.toLong() + model.numIntVars + model.numBoolVars
        val accounting = hintControl.accounting
        val stride = PollStride(calls = 2048)
        val collected = ArrayList<PreparedSourceRow>()
        val variables = LinkedHashSet<Int>()
        for (prepared in preparedRows) {
            accounting?.charge(1)
            if (stride.due() && hintControl()) return null
            if (prepared.row.activator == LinearRow.ALWAYS) continue
            if (prepared.row.activator !in bools.indices) return null
            entries += prepared.row.size.toLong() + 1L
            if (entries > MAX_POINT_HINT_ENTRIES) return null
            collected += prepared
            variables += prepared.row.activator
        }
        accounting?.charge(2L * collected.size + variables.size + 1L)
        if (hintControl() || collected.isEmpty()) return null
        rows = collected.toList()
        cacheable = collected.none { it.form.hasBooleanTerms }
        stop = hintControl
        return variables.toIntArray() to SearchCandidateHints { variable ->
            if (rows == null) return@SearchCandidateHints null
            observeStage("POINT_HINT_CONSULTED")
            if (!available(contextProvider(), dirtyProvider())) {
                observeStage("POINT_HINT_UNAVAILABLE")
                null
            } else {
                val pointHint = if (useSourcePolarityForRetainedPoint) null else values?.getOrNull(variable)
                val preference = when (pointHint) {
                    LIRA_TRUE -> true
                    FALSE_BOOL -> false
                    else -> null
                }
                observeStage(if (preference == null) "POINT_HINT_NO_PREFERENCE" else "POINT_HINT_PREFERRED")
                preference
            }
        }
    }

    // Numeric-only preferences depend on the owned point coordinates; Boolean-dependent rows
    // must use the current assignment. Publish only a completed, mutually agreeing preference snapshot.
    fun captureExact(candidate: List<BigFraction>, context: SearchContext, smtStats: SmtStatsSink?) {
        values = null
        val hintRows = rows ?: return
        val opStop = operationStop()
        if (candidate.size != model.numRealVars + model.numIntVars || opStop() || stop()) return
        val accounting = operationAccounting()
        accounting?.charge(candidate.size.toLong() + 1L)
        val retained = retainedValues
        val sourcePolarity = useSourcePolarityForRetainedPoint
        if (cacheable && retained != null && (sourcePolarity || retained !== SOURCE_POLARITY_HINTS) &&
            candidate == point
        ) {
            present(retained, "POINT_HINT_REUSE", context, smtStats)
            return
        }
        val preferenceEntries = if (sourcePolarity) 0L else
            model.numBoolVars.toLong() + if (cacheable) hintRows.size else 0
        accounting?.charge(preferenceEntries + candidate.size + 1L)
        if (opStop() || candidate.any { hintStop.poll() || !hintScalar(it) }) return
        if (opStop() || stop()) return
        if (sourcePolarity) {
            publish(candidate, context, SOURCE_POLARITY_HINTS, null, smtStats)
            return
        }
        val nextValues = IntArray(model.numBoolVars) { UNASSIGNED_BOOL }
        val rowValues = if (cacheable) IntArray(hintRows.size) { UNASSIGNED_BOOL } else null
        val previousPoint = point
        val previousRows = retainedRowValues
        for (index in hintRows.indices) {
            val prepared = hintRows[index]
            accounting?.charge(1)
            if (hintStop.poll()) return
            val variable = prepared.row.activator
            if (nextValues[variable] == DECLINED_HINT) continue
            val cached = previousRows?.get(index) ?: UNASSIGNED_BOOL
            if (rowValues != null && previousPoint != null && cached != UNASSIGNED_BOOL &&
                prepared.form.sameNumericInputs(previousPoint, candidate) {
                    accounting?.charge(1)
                    !hintStop.poll()
                }
            ) {
                rowValues[index] = cached
                nextValues[variable] = mergedHint(nextValues[variable], cached)
                continue
            }
            val comparison = if (prepared.disjunction) {
                null
            } else {
                prepared.form.hintComparison(
                    { v -> bools[v].takeIf { it != UNASSIGNED_BOOL }?.let { it == LIRA_TRUE } },
                    { !hintStop.poll() && hintScalar(it) },
                    ::hintPreflight,
                )
            }
            val preference = comparison?.let { hintTruth(it, candidate) }
            val hint = hintValue(preference)
            rowValues?.set(index, hint)
            nextValues[variable] = mergedHint(nextValues[variable], hint)
        }
        publish(candidate, context, nextValues, rowValues, smtStats)
    }

    // Heuristic branching polarity from a partial float primal without exact rational reconstruction.
    fun captureFloat(candidate: DoubleArray, context: SearchContext, smtStats: SmtStatsSink?) {
        values = null
        val hintRows = rows ?: return
        val opStop = operationStop()
        if (candidate.size != model.numRealVars + model.numIntVars || opStop() || stop()) return
        val accounting = operationAccounting()
        accounting?.charge(candidate.size.toLong() + 1L)
        val retained = retainedFloatValues
        if (cacheable && retained != null && floatPoint?.contentEquals(candidate) == true) {
            present(retained, "POINT_HINT_REUSE", context, smtStats)
            return
        }
        accounting?.charge(model.numBoolVars.toLong() + hintRows.size + 1L)
        if (opStop() || stop()) return
        val nextValues = IntArray(model.numBoolVars) { UNASSIGNED_BOOL }
        for (index in hintRows.indices) {
            val prepared = hintRows[index]
            accounting?.charge(1)
            if (hintStop.poll()) return
            val variable = prepared.row.activator
            if (nextValues[variable] == DECLINED_HINT) continue
            val preference = if (prepared.disjunction) {
                null
            } else {
                prepared.form.floatHintTruth(candidate) { boolVar ->
                    bools[boolVar].takeIf { it != UNASSIGNED_BOOL }?.let { it == LIRA_TRUE }
                }
            }
            nextValues[variable] = mergedHint(nextValues[variable], hintValue(preference))
        }
        if (cacheable) {
            floatPoint = candidate
            retainedFloatValues = nextValues
        }
        present(nextValues, "POINT_HINT_LP_CAPTURE", context, smtStats)
    }

    fun preferredDisjunct(
        factor: Int,
        disjuncts: List<DisjunctAtom>,
        first: DisjunctAtom,
        context: SearchContext,
        mixedPointCompletion: Boolean,
        exact: List<BigFraction>?,
        numerical: DoubleArray?,
        core: IncrementalLiraCore,
        onStop: () -> Unit,
    ): DisjunctAtom? {
        if (!mixedPointCompletion || !defaultDisjunctionHints || stop()) return first
        if (exact == null && numerical == null) return first
        val opStop = operationStop()
        val accounting = operationAccounting()
        observeStage("DISJUNCTION_GUIDE_ATTEMPT")
        for (disjunct in disjuncts) {
            accounting?.charge(1L)
            if (opStop()) {
                onStop()
                return null
            }
            if (stop()) return first
            if (context.truth(disjunct.holds) != null) continue
            val comparison = disjunctHintComparison(factor, disjunct, core) ?: continue
            val holds = hintTruth(comparison) { column ->
                val value = exact?.getOrNull(column) ?: numerical?.getOrNull(column)?.let { BigFraction.ofDouble(it) }
                value?.takeIf(::hintScalar)
            }
            if (opStop()) {
                onStop()
                return null
            }
            if (holds == true) {
                observeStage(if (exact == null) "DISJUNCTION_FLOAT_GUIDE" else "DISJUNCTION_EXACT_GUIDE")
                if (disjunct !== first) observeStage("DISJUNCTION_GUIDED_ALTERNATIVE")
                return disjunct
            }
        }
        if (opStop()) {
            onStop()
            return null
        }
        return first
    }

    fun disequalityBranches(
        comparison: ExactComparison,
        first: RegisteredTheoryDecision,
        second: RegisteredTheoryDecision,
        mixedPointCompletion: Boolean,
        exact: List<BigFraction>?,
        numerical: DoubleArray?,
        core: IncrementalLiraCore,
        onStop: () -> Unit,
    ): List<SearchDecision>? {
        val choices = listOf(first, second)
        if (!mixedPointCompletion || !defaultDisjunctionHints || stop()) {
            return choices.map { SearchDecision.Theory(it) }
        }
        if (exact == null && numerical == null) return choices.map { SearchDecision.Theory(it) }
        val opStop = operationStop()
        val accounting = operationAccounting()
        observeStage("DISEQUALITY_GUIDE_ATTEMPT")
        val value: (Int) -> BigFraction? = { column ->
            val coordinate = exact?.getOrNull(column) ?: numerical?.getOrNull(column)?.let { BigFraction.ofDouble(it) }
            coordinate?.takeIf(::hintScalar)
        }
        var preferred = first
        if (hintScalar(comparison.bound) &&
            comparison.ordered.coefficients.all { !hintStop.poll() && hintScalar(it) }
        ) {
            val different = hintTruth(comparison, value)
            if (different == false) observeStage("DISEQUALITY_POINT_ON_ROW")
            if (different == true) {
                for (choice in choices) {
                    accounting?.charge(1L)
                    if (opStop() || stop()) break
                    val atom = (choice.payload as? SourceBoundPredicate)?.sourceBound
                    val side = if (atom != null) {
                        sourceAtomHintComparison(atom, core)
                    } else {
                        val private = choice.payload as? NamedPrivateDisequality
                        if (private == null || private.owner !== disjunctOwner) continue
                        ExactComparison(
                            comparison.ordered,
                            comparison.bound,
                            private.direction,
                            true,
                            comparison.hasReals,
                        )
                    }
                    if (side != null && hintTruth(side, value) == true) {
                        preferred = choice
                        observeStage(
                            if (exact == null) "DISEQUALITY_FLOAT_GUIDE" else "DISEQUALITY_EXACT_GUIDE",
                        )
                        break
                    }
                }
            }
        }
        if (opStop()) {
            onStop()
            return null
        }
        if (preferred !== first) observeStage("DISEQUALITY_GUIDED_ALTERNATIVE")
        return if (preferred === first) {
            choices.map { SearchDecision.Theory(it) }
        } else {
            listOf(SearchDecision.Theory(second), SearchDecision.Theory(first))
        }
    }

    private fun publish(
        candidate: List<BigFraction>,
        context: SearchContext,
        nextValues: IntArray,
        rowValues: IntArray?,
        smtStats: SmtStatsSink?,
    ) {
        if (cacheable) {
            operationAccounting()?.charge(candidate.size.toLong() + 1L)
            if (hintStop() || operationStop()() || stop()) return
            point = candidate.toList()
            retainedValues = nextValues
            retainedRowValues = rowValues
        }
        present(nextValues, "POINT_HINT_LP_CAPTURE", context, smtStats)
    }

    private fun present(nextValues: IntArray, stage: String, context: SearchContext, smtStats: SmtStatsSink?) {
        if (hintStop() || operationStop()() || stop()) return
        level = context.decisionLevel
        values = nextValues
        smtStats?.observePointHintCapture()
        observeStage(stage)
    }

    private fun disjunctHintComparison(
        factor: Int,
        disjunct: DisjunctAtom,
        core: IncrementalLiraCore,
    ): ExactComparison? {
        val row = model.factors[factor].linearRows[disjunct.address.row]
        if (row.activator != LinearRow.ALWAYS) return null
        disjunct.row?.let { return sourceAtomHintComparison(it, core) }
        return exactForms[factor][disjunct.address.row].hintComparison(
            { v -> bools.getOrNull(v)?.takeIf { it != UNASSIGNED_BOOL }?.let { it == LIRA_TRUE } },
            ::hintScalar,
            ::hintPreflight,
        )
    }

    private fun sourceAtomHintComparison(atom: SourceBoundAtom, core: IncrementalLiraCore): ExactComparison? {
        val width = atom.terms.size.toLong() + 1L
        operationAccounting()?.charge(width * width + 3L * width)
        if (operationStop()() || stop()) return null
        val terms = core.sourceTerms(atom) ?: return null
        if (!hintScalar(atom.threshold) || terms.values.any { hintStop.poll() || !hintScalar(it) }) return null
        return ExactComparison(
            terms,
            atom.threshold,
            if (atom.upper) LinearOp.LE else LinearOp.GE,
            atom.strict,
            terms.keys.any { it < model.numRealVars },
        )
    }

    private fun hintValue(preference: Boolean?): Int = when (preference) {
        null -> DECLINED_HINT
        true -> LIRA_TRUE
        false -> FALSE_BOOL
    }

    private fun mergedHint(current: Int, hint: Int): Int =
        if (current != UNASSIGNED_BOOL && current != hint) DECLINED_HINT else hint

    private fun hintTruth(comparison: ExactComparison, candidate: List<BigFraction>): Boolean? =
        hintTruth(comparison) { candidate.getOrNull(it) }

    private inline fun hintTruth(comparison: ExactComparison, value: (Int) -> BigFraction?): Boolean? {
        var activity = BigFraction.ZERO
        comparison.ordered.forEach { column, coefficient ->
            if (hintStop.poll()) return null
            val coordinate = value(column) ?: return null
            if (!hintPreflight(coefficient, coordinate)) return null
            val product = coefficient * coordinate
            if (!hintScalar(product) || !hintPreflight(activity, product)) return null
            activity += product
            if (!hintScalar(activity)) return null
        }
        if (!hintPreflight(activity, comparison.bound)) return null
        return comparison.op.holds(activity.compareTo(comparison.bound), comparison.strict)
    }

    private fun hintScalar(value: BigFraction): Boolean {
        val bits = value.maxBitLength()
        operationAccounting()?.charge(1L + bits / Long.SIZE_BITS)
        return bits <= MAX_POINT_HINT_BITS
    }

    private fun hintPreflight(left: BigFraction, right: BigFraction): Boolean {
        val bits = left.maxBitLength().toLong() + right.maxBitLength() + 2L
        if (bits > MAX_POINT_HINT_BITS * 2L + 2L) return false
        val words = bits / Long.SIZE_BITS + 1L
        operationAccounting()?.charge(bits + words * words)
        return true
    }

    private companion object {
        const val UNASSIGNED_BOOL = -1
        const val DECLINED_HINT = -2
        const val FALSE_BOOL = 0
        val SOURCE_POLARITY_HINTS = intArrayOf()
    }
}
