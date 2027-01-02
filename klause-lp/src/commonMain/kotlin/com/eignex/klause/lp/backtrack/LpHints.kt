package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.PseudocostStore
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpHintSink
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.min
import kotlin.math.roundToLong

// LP values and checked directional history from node solves, read by the descent to order variables and values.
// Advisory only: it changes search order, never feasibility or the optimum.
@InternalKlauseApi
class LpHints(
    numIntVars: Int,
    private val numBoolVars: Int,
    observe: (String) -> Unit = {},
    charge: (Long) -> Unit = {},
    numericalCheckedHistory: Boolean = false,
    committed: () -> Unit = {},
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) : LpHintSink {
    private val integralityTolerance = lpIntegralityTolerance(feasibilityTolerance)
    private val checkedHistory = if (numericalCheckedHistory) {
        LpCheckedDirectionalHistory(observe, charge, committed, tuning)
    } else null
    private val pseudocosts = PseudocostStore(integralityTolerance = integralityTolerance)
    private var nodeDepth = 0
    private var nodeObj = Double.NaN
    private class Pending(val key: Int, val upper: Boolean, val frac: Double, val obj: Double, val depth: Int)
    private val parents = MutableIntObjectMap<Triple<VarRef, Double, Double>>()
    private var pending: Pending? = null
    private var freshRecord = false

    private fun varKey(id: Int, isBool: Boolean): Int = if (isBool) id else numBoolVars + id
    private fun isFrac(frac: Double): Boolean = frac > integralityTolerance && frac < 1.0 - integralityTolerance
    private fun latest(v: VarRef): Double = latestValue(v.varId, v is VarRef.Bool)

    fun beginNode(depth: Int, bound: Double = Double.NaN) {
        checkedHistory?.beginNode(depth, bound)
        nodeDepth = depth
        nodeObj = Double.NaN
        if (pending?.depth != depth) pending = null
        freshRecord = false
    }

    override fun recordNumericalObjectiveBound(relaxation: LpRelaxation, bound: Double) {
        checkedHistory?.record(relaxation, bound)
    }

    fun pickCheckedHistory(engine: LpEngine, session: PropagationSession, baseline: VarRef): VarRef =
        checkedHistory?.pick(engine, session, baseline, ::value) ?: baseline

    fun orderCheckedHistory(
        engine: LpEngine, variable: VarRef, alternatives: List<SearchDecision>,
    ): List<SearchDecision> {
        val hint = if (alternatives.size == 2) componentValues?.value(variable) ?: latest(variable) else Double.NaN
        val fl = floor(hint)
        val frac = hint - fl
        val firstUp = if (hint.isFinite() && isFrac(frac)) branchSide(variable, alternatives[0], fl) else null
        val key = varKey(variable.varId, variable is VarRef.Bool)
        val preferred = if (firstUp != null && branchSide(variable, alternatives[1], fl) == !firstUp &&
            (pseudocosts.estimatedUpGain(key, frac) < pseudocosts.estimatedDownGain(key, frac)) != firstUp
        ) alternatives.asReversed() else alternatives
        return checkedHistory?.order(engine, variable, value(variable), preferred) ?: preferred
    }

    fun chargedDecisionReceipt(cancelled: ExecutionControl): ((SearchDecision) -> Unit)? =
        checkedHistory?.let { history -> { decision -> history.recordChargedDecision(decision, cancelled) } }

    override fun recordObjective(relaxation: LpRelaxation, objective: Double) {
        checkedHistory?.recordOptimum(relaxation)
        nodeObj = objective + relaxation.objectiveConstant
        pending?.takeIf { it.depth == nodeDepth && nodeObj.isFinite() }
            ?.let { pseudocosts.observe(it.key, it.upper, nodeObj - it.obj, it.frac) }
        pending = null
    }

    override fun recordInfeasible() {
        checkedHistory?.infeasible()
    }

    fun finishNode() {
        checkedHistory?.finishNode()
    }

    fun branch(variable: VarRef) {
        val v = value(variable)
        checkedHistory?.branch(variable, v)
        if (nodeObj.isFinite() && v.isFinite()) parents.put(nodeDepth, Triple(variable, v, nodeObj))
    }

    fun commit(decision: SearchDecision, depth: Int) {
        checkedHistory?.commit(decision, depth)
        pending = null
        val (variable, x, obj) = parents[depth - 1] ?: return
        val fl = floor(x)
        val up = branchSide(variable, decision, fl) ?: return
        if (isFrac(x - fl)) pending = Pending(varKey(variable.varId, variable is VarRef.Bool), !up, x - fl, obj, depth)
    }

    private fun value(variable: VarRef): Double = if (freshRecord) latest(variable) else Double.NaN

    private val intVal by lazy(LazyThreadSafetyMode.NONE) { DoubleArray(numIntVars) { Double.NaN } }
    private val boolVal by lazy(LazyThreadSafetyMode.NONE) { DoubleArray(numBoolVars) { Double.NaN } }

    // Hints count only when written by the latest LP solve: values are never invalidated on backtrack, so a
    // hint from an abandoned subtree would otherwise steer unrelated nodes.
    private val intStamp by lazy(LazyThreadSafetyMode.NONE) { IntArray(numIntVars) { -1 } }
    private val boolStamp by lazy(LazyThreadSafetyMode.NONE) { IntArray(numBoolVars) { -1 } }
    private var solveStamp = 0

    private var recorded = false
    private var componentValues: ComponentValues? = null
    val hasBranchPoint: Boolean get() = recorded && componentValues == null

    private class ComponentValues(val primal: DoubleArray, val integers: IntArray, val booleans: IntArray) {
        fun value(variable: VarRef): Double {
            val columns = if (variable is VarRef.Bool) booleans else integers
            val column = columns.getOrElse(variable.varId) { -1 }
            return primal.getOrElse(column) { Double.NaN }
        }
    }

    fun resetHistory() {
        checkedHistory?.clear()
        parents.clear()
        pending = null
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
        if (componentValues != null) return Double.NaN
        val lpVal = latestValue(id, isBool)
        val frac = lpVal - floor(lpVal)
        return min(frac, 1.0 - frac)
    }

    fun lpTreeScore(id: Int, isBool: Boolean): Double {
        val f = latestValue(id, isBool).let { it - floor(it) }
        if (componentValues != null || !f.isFinite() || min(f, 1.0 - f) <= LP_BRANCH_MIN_SCORE) return Double.NaN
        val key = varKey(id, isBool)
        return pseudocosts.score(pseudocosts.estimatedDownGain(key, f), pseudocosts.estimatedUpGain(key, f))
    }

    // A fractional integer LP value puts floor(lp) first: the int decision splits x ≤ head / x ≥ head + 1, and
    // the floor separates the LP point between the children. An integral value or a Boolean rounds toward the
    // LP. Lazy for integers, so a wide domain costs O(consumed).
    fun order(varRef: VarRef, values: Sequence<Long>): Sequence<Long> {
        val hint = componentValues?.value(varRef) ?: latestValue(varRef.varId, varRef is VarRef.Bool)
        if (hint.isNaN()) return values
        if (varRef is VarRef.IntVar) {
            val fl = floor(hint)
            val target = if (isFrac(hint - fl)) fl.toLong() else hint.roundToLong()
            return sequence {
                yield(target)
                for (v in values) if (v != target) yield(v)
            }
        }
        val target = hint.roundToLong()
        return values.sortedBy { abs(it - target) }.asSequence()
    }

    private fun latestValue(id: Int, isBool: Boolean): Double {
        if (!recorded || (if (isBool) boolStamp else intStamp).getOrElse(id) { -1 } != solveStamp) return Double.NaN
        return (if (isBool) boolVal else intVal)[id]
    }
}
