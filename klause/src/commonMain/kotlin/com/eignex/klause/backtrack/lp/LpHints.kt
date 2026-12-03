package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpHintSink
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedRows
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.min
import kotlin.math.roundToLong

// LP values, reduced-cost pseudo-costs and directional history from node solves, read by the descent to
// order variables and values. Advisory only: it changes search order, never feasibility or the optimum.
internal class LpHints(
    numIntVars: Int,
    numBoolVars: Int,
    private val directionalGains: Boolean = false,
    private val observe: (String) -> Unit = {},
    private val charge: (Long) -> Unit = {},
    private val applyAdvice: Boolean = true,
    private val automaticVariableOrder: Boolean = false,
    deferAutomaticAdviceUntilResume: Boolean = false,
    private val traceVariable: ((String) -> Unit)? = null,
) : LpHintSink {
    private val collect = directionalGains && numIntVars.toLong() + numBoolVars <= 8192L
    private val history = LpDirectionalHistory(observe, charge = charge)
    private var tracedVariables = 0
    private var tracedCollections = 0
    private var tracedReferenceDeclines = 0
    private val passiveChoice = if (collect) LpPassiveVariableChoice(applyAdvice, observe, charge,
        trace = traceVariable?.let { emit -> { baseline, proposal, stamp, decision ->
            if (tracedVariables < 16) {
                tracedVariables++
                emit("stamp=$stamp gap=${history.traceGap(cutoff - scopeConstant.toDouble())} " +
                    "baseline=${baseline.variable} point=${baseline.point} " +
                    "gains=${history.traceProjectedGains(baseline.variable, baseline.point)} " +
                    "proposal=${proposal.variable} point=${proposal.point} " +
                    "gains=${history.traceProjectedGains(proposal.variable, proposal.point)} decision=$decision")
            }
        } }) else null
    private val passiveValues = if (collect && !automaticVariableOrder) LpPassiveValueChoice(applyAdvice, observe, charge)
    else null
    private var passiveCollection = if (collect && !automaticVariableOrder) LpPassiveCollection(observe, charge) else null
    private var variableAdviceReady = !automaticVariableOrder || !deferAutomaticAdviceUntilResume
    private var committedLpSplit = false
    private var passivePoint: LpRelaxation? = null
    private var passiveState: LpExactState? = null
    private var freshRecord = false
    private var objectiveRecorded = false
    private var directionalChoice: VarRef? = null
    private var scopeModel: ExactLpModel? = null
    private var scopeRows: LpScopedRows? = null

    // Bound views share the relaxation's read-only structural column maps.
    private var scopeVariables = IntArray(0)
    private var scopeBooleans = BooleanArray(0)
    private var scopeConstant = 0L
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN

    fun beginNode(depth: Int, bound: Double) {
        clearPassivePoint()
        if (scopeModel != null) charge(1L)
        cutoff = bound
        freshRecord = false
        objectiveRecorded = false
        directionalChoice = null
        if (collect) history.beginNode(depth)
    }

    override fun recordObjective(relaxation: LpRelaxation, objective: Double) {
        if (passiveChoice != null) {
            charge(2L)
            observe("PASSIVE_VARIABLE_OPTIMUM_CHECK")
            passiveChoice.clear()
            passiveValues?.clear()
            passiveCollection?.clear()
            passiveState = null
        }
        if (!collect || relaxation.colVarId.size > 8192) return
        val state = relaxation.model.exactState ?: return
        charge(5L)
        val difference = scopeDifference(relaxation, state)
        if (difference != null) {
            if (scopeModel != null) reportScopeDifference(difference)
            history.clear(report = scopeModel != null)
            scopeModel = state.baseModel
            scopeRows = state.rows
            scopeConstant = relaxation.objectiveConstant
            scopeCutoff = cutoff
        }
        charge(2L)
        scopeVariables = relaxation.colVarId
        scopeBooleans = relaxation.colIsBool
        // The scoped constant cancels in every gain; adding it can round away a small difference.
        objectiveRecorded = objective.isFinite()
        if (passiveChoice != null && passivePoint === relaxation) passiveState = state
        history.record(objective)
    }

    private fun scopeDifference(relaxation: LpRelaxation, state: LpExactState): String? = when {
        scopeModel !== state.baseModel -> "INCOMPATIBLE_MODEL"
        scopeRows !== state.rows -> "INCOMPATIBLE_ROWS"
        scopeConstant != relaxation.objectiveConstant -> "INCOMPATIBLE_OBJECTIVE_CONSTANT"
        scopeCutoff != cutoff -> "INCOMPATIBLE_CUTOFF"
        !matchesScope(relaxation.colVarId) -> "INCOMPATIBLE_VARIABLE_MAPPING"
        !matchesScope(relaxation.colIsBool) -> "INCOMPATIBLE_VARIABLE_KIND"
        else -> null
    }

    private fun reportScopeDifference(difference: String) {
        charge(1L)
        observe("INCOMPATIBLE")
        observe(difference)
    }

    private fun matchesScope(variables: IntArray): Boolean {
        charge(1L)
        if (scopeVariables === variables) return true
        if (scopeVariables.size != variables.size) return false
        for (index in variables.indices) {
            charge(1L)
            if (scopeVariables[index] != variables[index]) return false
        }
        return true
    }

    private fun matchesScope(booleans: BooleanArray): Boolean {
        charge(1L)
        if (scopeBooleans === booleans) return true
        if (scopeBooleans.size != booleans.size) return false
        for (index in booleans.indices) {
            charge(1L)
            if (scopeBooleans[index] != booleans[index]) return false
        }
        return true
    }

    override fun recordInfeasible() {
        clearPassivePoint()
        history.infeasible()
    }

    fun finishNode(state: LpExactState? = null) {
        passiveChoice?.clear()
        passiveValues?.clear()
        passiveCollection?.clear()
        history.finishNode()
        if (scopeModel == null || state == null) return
        val difference = when {
            scopeModel !== state.baseModel -> "INCOMPATIBLE_MODEL"
            scopeRows !== state.rows -> "INCOMPATIBLE_ROWS"
            else -> null
        }
        if (difference != null) {
            reportScopeDifference(difference)
            resetHistory()
        }
    }

    fun branch(variable: VarRef) {
        passiveValues?.clear()
        passiveCollection?.clear()
        passiveChoice?.branch(variable, if (passivePointCurrent()) solveStamp else -1)
        if (directionalGains && scopeModel != null) {
            observe(if (directionalChoice == variable) "CONSUMED" else "FALLBACK")
        }
        directionalChoice = null
        if (collect && scopeModel != null) {
            history.branch(variable, value(variable))
        }
    }

    fun commit(decision: SearchDecision, depth: Int, cancelled: ExecutionControl = ExecutionControl.Never) {
        if (passiveChoice?.nominatedVariable != null) {
            charge(2L)
            passiveChoice.commit(decision) { !cancelled() && passivePointCurrent() }
        }
        passiveValues?.commit(decision, solveStamp) { !cancelled() && passivePointCurrent() }
        val changedCollection = passiveCollection?.commit(decision, solveStamp) { !cancelled() && passivePointCurrent() }
        if (changedCollection == true && traceVariable != null && tracedCollections < 16) {
            tracedCollections++
            traceVariable("collection stamp=$solveStamp decision=$decision")
        }
        if (collect && scopeModel != null) {
            val matched = history.commit(decision, depth)
            if (matched && !variableAdviceReady) committedLpSplit = true
        }
    }

    fun pauseSearchSlice() {
        if (!variableAdviceReady && committedLpSplit) {
            variableAdviceReady = true
            passiveCollection = LpPassiveCollection(observe, charge, changedOnly = true)
        }
    }

    fun directionalScore(variable: VarRef): Double {
        if (!hasDirectionalScore()) return Double.NaN
        return readyDirectionalScore(variable)
    }

    fun directionalScore(varId: Int, isBool: Boolean): Double {
        if (!hasDirectionalScore()) return Double.NaN
        return readyDirectionalScore(if (isBool) VarRef.Bool(varId) else VarRef.IntVar(varId))
    }

    private fun hasDirectionalScore(): Boolean = variableAdviceReady && collect && directionalGains && objectiveRecorded &&
        history.hasReliableHistory && passivePointCurrent()

    val hasDirectionalCandidates: Boolean get() = hasDirectionalScore()

    private fun readyDirectionalScore(
        variable: VarRef,
        minimumFirstGain: Double = 0.0,
        compareFirstGain: Boolean = false,
    ): Double {
        charge(1L)
        observe("PASSIVE_VARIABLE_SCORE")
        val point = value(variable)
        if (variable is VarRef.Bool && point !in 0.0..1.0) return Double.NaN
        return proposalGain(variable, point, minimumFirstGain, compareFirstGain).also {
            if (it.isFinite()) observe("PASSIVE_VARIABLE_RELIABLE")
        }
    }

    fun selected(variable: VarRef?) {
        passiveChoice?.clear()
        directionalChoice = variable
    }

    fun beginPassiveSelection() {
        passiveChoice?.clear()
        if (!collect || !history.hasReliableHistory) return
        charge(4L)
        observe("PASSIVE_VARIABLE_CHECK")
    }

    fun pickVariable(
        baseline: VarRef?,
        minimumScore: Double,
        available: (VarRef) -> Boolean,
        cancelled: () -> Boolean,
        downFirst: ((Int, Long) -> Boolean)? = null,
    ): VarRef? {
        beginPassiveSelection()
        if (!hasDirectionalScore()) return baseline.also { selected(null) }
        if (baseline == null) return selectVariable(null, null, cancelled)
        if (automaticVariableOrder && !usesDownFirst(baseline, downFirst)) return baseline.also { selected(null) }
        val point = passivePoint
        val state = passiveState
        val stamp = solveStamp
        val current = {
            !cancelled() && passivePoint === point && passiveState === state &&
                stamp == solveStamp && passivePointCurrent()
        }
        charge(1L)
        val baselinePoint = value(baseline)
        val reference = referenceGain(baseline, baselinePoint)
        if (!current()) return baseline.also { selected(null) }
        if (!reference.isFinite()) {
            observe("PASSIVE_VARIABLE_BASELINE_UNRELIABLE")
            traceReferenceDecline(baseline, baselinePoint, available, downFirst)
            return baseline.also { selected(null) }
        }
        val minimumFirstGain = firstGainFloor(baseline, baselinePoint)
        if (!minimumFirstGain.isFinite()) return baseline.also { selected(null) }
        val compareFirstGain = comparesFirstGain(reference)
        if (compareFirstGain) observe("PASSIVE_VARIABLE_PRESERVE_DEFERRED")
        var proposal: VarRef? = null
        var bestScore = when {
            compareFirstGain -> minimumFirstGain
            automaticVariableOrder -> reference
            else -> minimumScore
        }
        history.forEachCandidate(current) { variable ->
            if (available(variable) && (!automaticVariableOrder || usesDownFirst(variable, downFirst))) {
                val score = readyDirectionalScore(variable, minimumFirstGain, compareFirstGain)
                val previous = proposal
                val precedes = previous != null && if ((variable is VarRef.Bool) == (previous is VarRef.Bool))
                    variable.varId < previous.varId else variable is VarRef.Bool
                if (score > bestScore || (score == bestScore && precedes)) {
                    bestScore = score
                    proposal = variable
                }
            }
        }
        if (!current()) return baseline.also { selected(null) }
        return if (proposal == null) baseline.also { selected(null) }
        else selectVariable(proposal, baseline, cancelled)
    }

    private fun usesDownFirst(variable: VarRef, downFirst: ((Int, Long) -> Boolean)?): Boolean {
        if (variable !is VarRef.IntVar || downFirst == null) return false
        val point = value(variable)
        if (!point.isFinite()) return false
        charge(2L)
        val supported = downFirst(variable.varId, floor(point).toLong())
        if (!supported) observe("PASSIVE_VARIABLE_SPLIT_UNAVAILABLE")
        return supported
    }

    private fun traceReferenceDecline(
        baseline: VarRef,
        point: Double,
        available: (VarRef) -> Boolean,
        downFirst: ((Int, Long) -> Boolean)?,
    ) {
        val trace = traceVariable ?: return
        if (!automaticVariableOrder || !committedLpSplit || baseline !is VarRef.IntVar || downFirst == null) return
        if (tracedReferenceDeclines >= MAX_TRACE_REFERENCE_DECLINES) return
        tracedReferenceDeclines++
        val detail = history.tracePartialReference(baseline, point, cutoff - scopeConstant.toDouble(),
            candidatePoint = ::value, eligible = { candidate, split ->
                available(candidate) && downFirst(candidate.varId, split)
            })
        trace("reference stamp=$solveStamp baseline=${baseline.varId} $detail")
    }

    private fun firstGainFloor(variable: VarRef, point: Double): Double =
        if (automaticVariableOrder) history.firstUpperEstimate(variable, point) else 0.0

    private fun comparesFirstGain(referenceDeferredGain: Double): Boolean =
        automaticVariableOrder && history.reachesCutoff(referenceDeferredGain, cutoff - scopeConstant.toDouble())

    private fun proposalGain(
        variable: VarRef,
        point: Double,
        minimumFirstGain: Double,
        compareFirstGain: Boolean,
    ): Double {
        if (!automaticVariableOrder) return history.score(variable, point)
        val scopedCutoff = cutoff - scopeConstant.toDouble()
        return if (compareFirstGain) history.firstGainWithDeferredCoverage(variable, point, scopedCutoff)
        else history.deferredGain(variable, point, scopedCutoff, upper = false, minimumFirstGain = minimumFirstGain)
    }

    private fun referenceGain(variable: VarRef, point: Double): Double =
        if (automaticVariableOrder) history.deferredGain(variable, point, cutoff - scopeConstant.toDouble(), upper = true)
        else history.estimate(variable, point)

    fun selectVariable(proposal: VarRef?, baseline: VarRef?, cancelled: () -> Boolean = { false }): VarRef? {
        val choice = passiveChoice ?: return baseline
        if (proposal == null || baseline == null) {
            charge(4L)
            observe("PASSIVE_VARIABLE_NO_BASELINE")
            selected(null)
            return baseline
        }
        val point = passivePoint
        val state = passiveState
        val stamp = solveStamp
        val current = {
            !cancelled() && passivePoint === point && passiveState === state &&
                stamp == solveStamp && passivePointCurrent()
        }
        val proposed = LpPassiveVariableChoice.Candidate(proposal, value(proposal))
        val reference = if (proposal == baseline) proposed
        else LpPassiveVariableChoice.Candidate(baseline, value(baseline))
        val selected = choice.select(proposed, reference, stamp,
            fresh = current,
            reliable = {
                charge(2L)
                val minimumFirstGain = firstGainFloor(baseline, reference.point)
                val deferred = if (automaticVariableOrder) referenceGain(baseline, reference.point) else Double.NaN
                val compareFirstGain = comparesFirstGain(deferred)
                val gain = if (minimumFirstGain.isFinite() && (!automaticVariableOrder || deferred.isFinite()))
                    proposalGain(proposal, proposed.point, minimumFirstGain, compareFirstGain)
                else Double.NaN
                val baselineGain = when {
                    proposal == baseline -> gain
                    compareFirstGain -> minimumFirstGain
                    automaticVariableOrder -> deferred
                    else -> referenceGain(baseline, reference.point)
                }
                if (!baselineGain.isFinite()) observe("PASSIVE_VARIABLE_BASELINE_UNRELIABLE")
                history.hasReliableHistory && gain.isFinite() && baselineGain.isFinite() &&
                    (proposal == baseline || gain > baselineGain &&
                        (!automaticVariableOrder || gain - baselineGain > gain * 1e-9))
            })
        if (choice.nominatedVariable != null && !current()) {
            choice.clear()
            directionalChoice = null
            observe("PASSIVE_VARIABLE_STALE")
            return baseline
        }
        directionalChoice = choice.nominatedVariable.takeIf { applyAdvice }
        return selected
    }

    private fun passivePointCurrent(): Boolean = freshRecord && objectiveRecorded && passiveState != null &&
        passivePoint?.model?.exactState === passiveState

    private fun clearPassivePoint() {
        val choice = passiveChoice ?: return
        choice.clear()
        passiveValues?.clear()
        passiveCollection?.clear()
        passivePoint = null
        passiveState = null
    }

    fun orderAlternatives(
        variable: VarRef,
        alternatives: List<SearchDecision>,
        cancelled: ExecutionControl,
    ): List<SearchDecision> {
        val collection = passiveCollection ?: return alternatives
        passiveValues?.clear()
        val values = passiveValues?.takeIf { history.hasValueHistory }
        collection.clear()
        val collectReady = cutoff.isFinite() && collection.available && history.hasCollectionHistory &&
            (!automaticVariableOrder || (passiveChoice?.nominatedVariable == null && variable is VarRef.IntVar &&
                alternatives.firstOrNull() is SearchDecision.IntAtMost))
        if (!history.hasObservations || (values == null && !collectReady) ||
            cancelled() || !passivePointCurrent()
        ) return alternatives
        val point = passivePoint
        val state = passiveState
        val stamp = solveStamp
        val current = {
            !cancelled() && passivePoint === point && passiveState === state &&
                stamp == solveStamp && passivePointCurrent()
        }
        if (values != null) {
            val advised = values.select(variable, value(variable), alternatives, history, stamp,
                cutoff = cutoff - scopeConstant.toDouble(), fresh = current)
            if (values.hasNomination) return advised
        }
        if (!collectReady || !current()) return alternatives
        return collection.select(variable, value(variable), alternatives, history, stamp, current)
    }

    private fun value(variable: VarRef): Double = if (!freshRecord) Double.NaN else when (variable) {
        is VarRef.IntVar -> if (intStamp.getOrElse(variable.varId) { -1 } == solveStamp) {
            intVal.getOrElse(variable.varId) { Double.NaN }
        } else Double.NaN
        is VarRef.Bool -> if (boolStamp.getOrElse(variable.varId) { -1 } == solveStamp) {
            boolVal.getOrElse(variable.varId) { Double.NaN }
        } else Double.NaN
    }

    private val intVal by lazy(LazyThreadSafetyMode.NONE) { DoubleArray(numIntVars) { Double.NaN } }
    private val boolVal by lazy(LazyThreadSafetyMode.NONE) { DoubleArray(numBoolVars) { Double.NaN } }

    // Hints count only when written by the latest LP solve: values are never invalidated on backtrack, so a
    // hint from an abandoned subtree would otherwise steer unrelated nodes.
    private val intStamp by lazy(LazyThreadSafetyMode.NONE) { IntArray(numIntVars) { -1 } }
    private val boolStamp by lazy(LazyThreadSafetyMode.NONE) { IntArray(numBoolVars) { -1 } }
    private var solveStamp = 0

    // Decayed average of |reduced cost| while nonbasic, a pseudo-cost; NaN until first nonbasic.
    private val intRc by lazy(LazyThreadSafetyMode.NONE) { DoubleArray(numIntVars) { Double.NaN } }
    private val boolRc by lazy(LazyThreadSafetyMode.NONE) { DoubleArray(numBoolVars) { Double.NaN } }

    private var recorded = false

    fun resetHistory() {
        clearPassivePoint()
        if (scopeModel != null) {
            charge(2L)
            history.clear()
        }
        scopeModel = null
        scopeRows = null
        scopeVariables = IntArray(0)
        scopeBooleans = BooleanArray(0)
        freshRecord = false
        objectiveRecorded = false
        directionalChoice = null
    }

    override fun clear() {
        resetHistory()
        if (!recorded) return
        intVal.fill(Double.NaN)
        boolVal.fill(Double.NaN)
        intRc.fill(Double.NaN)
        boolRc.fill(Double.NaN)
        intStamp.fill(-1)
        boolStamp.fill(-1)
        solveStamp = 0
        recorded = false
    }

    override fun record(relaxation: LpRelaxation, primal: DoubleArray, duals: DoubleArray) {
        if (passiveChoice != null) {
            charge(2L)
            observe("PASSIVE_VARIABLE_POINT")
            passiveChoice.clear()
            passiveValues?.clear()
            passiveCollection?.clear()
            passivePoint = relaxation
            passiveState = null
        }
        recorded = true
        freshRecord = true
        val model = relaxation.model
        solveStamp++
        for (col in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[col]
            if (v < 0 || col >= primal.size) continue
            if (relaxation.colIsBool[col]) {
                boolVal[v] = primal[col]
                boolStamp[v] = solveStamp
            } else {
                intVal[v] = primal[col]
                intStamp[v] = solveStamp
            }
            // dⱼ = cⱼ − yᵀAⱼ, read through the double view: the integer store holds a real row's coefficients as zeros.
            if (col >= model.n) continue
            var dot = 0.0
            model.forEachInColumnD(col) { i, a -> dot += duals[i] * a }
            val rc = abs(model.costD(col) - dot)
            if (rc <= RC_TOL) continue
            if (relaxation.colIsBool[col]) {
                boolRc[v] = if (boolRc[v].isNaN()) rc else RC_DECAY * boolRc[v] + (1.0 - RC_DECAY) * rc
            } else {
                intRc[v] = if (intRc[v].isNaN()) rc else RC_DECAY * intRc[v] + (1.0 - RC_DECAY) * rc
            }
        }
    }

    // Pseudo-cost × distance of the fresh LP value to the nearest integer; NaN without a fresh LP value.
    fun branchScore(varRef: VarRef): Double = branchScore(varRef.varId, varRef is VarRef.Bool)

    fun branchScore(id: Int, isBool: Boolean): Double {
        if (!recorded) return Double.NaN
        val vals = if (isBool) boolVal else intVal
        if (id < 0 || id >= vals.size) return Double.NaN
        if ((if (isBool) boolStamp else intStamp)[id] != solveStamp) return Double.NaN
        val lpVal = vals[id]
        if (lpVal.isNaN()) return Double.NaN
        val frac = lpVal - floor(lpVal)
        val fractionality = min(frac, 1.0 - frac)
        val rc = (if (isBool) boolRc else intRc)[id]
        val weight = if (rc.isNaN()) 1.0 else rc + RC_EPS // unseen variables get the bare fractionality
        return weight * fractionality
    }

    // A fractional integer LP value puts floor(lp) first: the int decision splits x ≤ head / x ≥ head + 1, and
    // the floor separates the LP point between the children. An integral value or a Boolean rounds toward the
    // LP. Lazy for integers, so a wide domain costs O(consumed).
    fun order(varRef: VarRef, values: Sequence<Long>): Sequence<Long> {
        if (!recorded) return values
        val id = when (varRef) {
            is VarRef.IntVar -> varRef.varId
            is VarRef.Bool -> varRef.varId
        }
        val hint: Double
        if (varRef is VarRef.IntVar) {
            hint = intVal.getOrElse(id) { Double.NaN }
            if (hint.isNaN() || intStamp.getOrElse(id) { -1 } != solveStamp) return values
            val fl = floor(hint)
            val fractional = hint - fl > INT_TOL && hint - fl < 1.0 - INT_TOL
            val target = if (fractional) fl.toLong() else hint.roundToLong()
            return sequence {
                yield(target)
                for (v in values) if (v != target) yield(v)
            }
        }
        hint = boolVal.getOrElse(id) { Double.NaN }
        if (hint.isNaN() || boolStamp.getOrElse(id) { -1 } != solveStamp) return values
        val target = hint.roundToLong()
        return values.sortedBy { abs(it - target) }.asSequence()
    }

    private companion object {
        const val MAX_TRACE_REFERENCE_DECLINES = 1024

        const val RC_TOL = 1e-7

        const val RC_DECAY = 0.9

        // Keeps fractionality ranking variables whose cost is unseen.
        const val RC_EPS = 1e-6

        const val INT_TOL = 1e-6
    }
}
