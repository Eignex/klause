package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpHintSink
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.stats.CheckedVariableCommit
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.min
import kotlin.math.roundToLong

// LP values and checked directional history from node solves, read by the descent to order variables and values.
// Advisory only: it changes search order, never feasibility or the optimum.
internal class LpHints(
    numIntVars: Int,
    numBoolVars: Int,
    observe: (String) -> Unit = {},
    charge: (Long) -> Unit = {},
    applyAdvice: Boolean = true,
    numericalCheckedHistory: Boolean = false,
    committed: (CheckedVariableCommit) -> Unit = {},
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
) : LpHintSink {
    private val integralityTolerance = lpIntegralityTolerance(feasibilityTolerance)
    private val checkedHistory = if (numericalCheckedHistory) {
        LpCheckedDirectionalHistory(applyAdvice, observe, charge, committed)
    } else null
    private var freshRecord = false

    fun beginNode(depth: Int, bound: Double) {
        checkedHistory?.beginNode(depth, bound)
        freshRecord = false
    }

    override fun recordNumericalObjectiveBound(relaxation: LpRelaxation, bound: Double) {
        checkedHistory?.record(relaxation, bound)
    }

    fun pickCheckedHistory(engine: LpEngine, session: PropagationSession, baseline: VarRef): VarRef =
        checkedHistory?.pick(engine, session, baseline, ::value) ?: baseline

    fun orderCheckedHistory(
        engine: LpEngine, variable: VarRef, alternatives: List<SearchDecision>,
    ): List<SearchDecision> = checkedHistory?.order(engine, variable, value(variable), alternatives) ?: alternatives

    fun chargedDecisionReceipt(cancelled: ExecutionControl): ((SearchDecision) -> Unit)? =
        checkedHistory?.let { history -> { decision -> history.recordChargedDecision(decision, cancelled) } }

    override fun recordObjective(relaxation: LpRelaxation, objective: Double) {
        checkedHistory?.recordOptimum(relaxation)
    }

    override fun recordInfeasible() {
        checkedHistory?.infeasible()
    }

    fun finishNode() {
        checkedHistory?.finishNode()
    }

    fun branch(variable: VarRef) {
        checkedHistory?.branch(variable, value(variable))
    }

    fun commit(decision: SearchDecision, depth: Int) {
        checkedHistory?.commit(decision, depth)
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

    private var recorded = false
    private var componentValues: ComponentValues? = null
    val hasComponentValues: Boolean get() = componentValues != null

    private class ComponentValues(val primal: DoubleArray, val integers: IntArray, val booleans: IntArray) {
        fun value(variable: VarRef): Double {
            val columns = if (variable is VarRef.Bool) booleans else integers
            val column = columns.getOrElse(variable.varId) { -1 }
            return primal.getOrElse(column) { Double.NaN }
        }
    }

    fun resetHistory() {
        checkedHistory?.clear()
        freshRecord = false
    }

    override fun clear() {
        resetScope()
        if (!recorded) return
        intVal.fill(Double.NaN)
        boolVal.fill(Double.NaN)
        intStamp.fill(-1)
        boolStamp.fill(-1)
        solveStamp = 0
        recorded = false
    }

    fun resetScope() {
        componentValues = null
        resetHistory()
    }

    override fun recordComponentValues(relaxation: LpRelaxation, primal: DoubleArray) {
        freshRecord = false
        componentValues = ComponentValues(primal, relaxation.intColOf, relaxation.boolColOf)
    }

    override fun record(relaxation: LpRelaxation, primal: DoubleArray, duals: DoubleArray) {
        componentValues = null
        recorded = true
        freshRecord = true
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
        }
    }

    // Symmetric fractionality score in [0, 0.5] used by CP selectors for LP-guided branching.
    fun branchScore(varRef: VarRef): Double = branchScore(varRef.varId, varRef is VarRef.Bool)

    fun branchScore(id: Int, isBool: Boolean): Double {
        if (!recorded || componentValues != null) return Double.NaN
        val vals = if (isBool) boolVal else intVal
        if (id < 0 || id >= vals.size) return Double.NaN
        if ((if (isBool) boolStamp else intStamp)[id] != solveStamp) return Double.NaN
        val lpVal = vals[id]
        if (lpVal.isNaN()) return Double.NaN
        val frac = lpVal - floor(lpVal)
        return min(frac, 1.0 - frac)
    }

    // A fractional integer LP value puts floor(lp) first: the int decision splits x ≤ head / x ≥ head + 1, and
    // the floor separates the LP point between the children. An integral value or a Boolean rounds toward the
    // LP. Lazy for integers, so a wide domain costs O(consumed).
    fun order(varRef: VarRef, values: Sequence<Long>): Sequence<Long> {
        val hint = componentValues?.value(varRef) ?: branchValue(varRef)
        if (hint.isNaN()) return values
        if (varRef is VarRef.IntVar) {
            val fl = floor(hint)
            val fractional = hint - fl > integralityTolerance && hint - fl < 1.0 - integralityTolerance
            val target = if (fractional) fl.toLong() else hint.roundToLong()
            return sequence {
                yield(target)
                for (v in values) if (v != target) yield(v)
            }
        }
        val target = hint.roundToLong()
        return values.sortedBy { abs(it - target) }.asSequence()
    }

    private fun branchValue(variable: VarRef): Double {
        if (!recorded) return Double.NaN
        val id = variable.varId
        val stamps = if (variable is VarRef.Bool) boolStamp else intStamp
        if (stamps.getOrElse(id) { -1 } != solveStamp) return Double.NaN
        return (if (variable is VarRef.Bool) boolVal else intVal)[id]
    }
}
