package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision

internal class LpSiblingDecisionTrace(private val emit: (String) -> Unit) {
    class Parent(
        val stamp: Int,
        val variable: Int,
        val point: Double,
        val scope: LpRelaxation,
        val state: LpExactState,
        val cutoff: Double,
        val forecast: LpDirectionalHistory.SiblingForecast,
    )

    private class Child(val parent: Parent, val depth: Int) {
        var enteredLp = false
        var cutoff = Double.NaN
        var optimum = Double.NaN
        var matchingScope = false
        var infeasible = false
    }

    private class Nomination(
        val stamp: Int,
        val depth: Int,
        val first: SearchDecision,
        val second: SearchDecision,
    )

    var started: Boolean = false
        private set
    private var child: Child? = null
    private var nomination: Nomination? = null
    private var assertions = 0

    fun nominate(parent: Parent, ordered: List<SearchDecision>, depth: Int, applied: Boolean) {
        if (nomination != null || ordered.size != 2) return
        val first = ordered[0]
        nomination = Nomination(parent.stamp, depth, first, ordered[1])
        emitSelection("nomination", parent, first, depth, applied)
    }

    fun assertion(decision: SearchDecision, status: String) {
        val tracked = nomination ?: return
        if (assertions >= 16) return
        val position = when {
            decision === tracked.first -> "first"
            decision === tracked.second -> "second"
            else -> return
        }
        assertions++
        emit("assertion stamp=${tracked.stamp} depth=${tracked.depth} position=$position status=$status " +
            "decision=$decision")
    }

    fun commit(parent: Parent, decision: SearchDecision, depth: Int, applied: Boolean) {
        if (started) return
        started = true
        child = Child(parent, depth)
        emitSelection("commit", parent, decision, depth, applied)
    }

    private fun emitSelection(kind: String, parent: Parent, decision: SearchDecision, depth: Int, applied: Boolean) {
        val projected = parent.forecast
        emit("$kind stamp=${parent.stamp} depth=$depth mode=${if (applied) "applied" else "withheld"} " +
            "variable=${parent.variable} point=${parent.point} parent=${projected.parent} " +
            "cutoff=${parent.cutoff - parent.scope.objectiveConstant.toDouble()} " +
            "recent=${projected.recentDown},${projected.recentUp},${projected.recentAge} " +
            "prior=${projected.priorDown},${projected.priorUp},${projected.priorAge} decision=$decision")
    }

    fun beforeLp(depth: Int, cutoff: Double) {
        val active = child ?: return
        if (active.depth != depth) return
        active.cutoff = cutoff
        active.enteredLp = true
    }

    fun optimum(relaxation: LpRelaxation, objective: Double) {
        val active = child?.takeIf { it.enteredLp } ?: return
        val parent = active.parent
        val state = relaxation.model.exactState
        active.optimum = objective
        active.matchingScope = state != null && state.baseModel === parent.state.baseModel &&
            state.rows === parent.state.rows && relaxation.objectiveConstant == parent.scope.objectiveConstant &&
            relaxation.colVarId.contentEquals(parent.scope.colVarId) &&
            relaxation.colIsBool.contentEquals(parent.scope.colIsBool) && active.cutoff == parent.cutoff
    }

    fun infeasible() {
        child?.takeIf { it.enteredLp }?.infeasible = true
    }

    fun replaced(depth: Int) {
        val active = child ?: return
        if (depth <= active.depth) finish(active.depth, "replaced")
    }

    fun restart() {
        child?.let { finish(it.depth, "restart") }
    }

    fun finish(depth: Int, disposition: String) {
        val active = child ?: return
        if (active.depth != depth) return
        child = null
        emit("outcome stamp=${active.parent.stamp} depth=$depth disposition=$disposition " +
            "enteredLp=${active.enteredLp} optimum=${active.optimum}" +
            " sameScope=${active.matchingScope} infeasible=${active.infeasible}")
    }
}
