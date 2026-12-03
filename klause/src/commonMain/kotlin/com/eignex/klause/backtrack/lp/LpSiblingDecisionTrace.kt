package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision

internal class LpSiblingDecisionTrace(private val emit: (String) -> Unit, tracePrefix: Boolean = false) {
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
        val index: Int,
        val stamp: Int,
        val depth: Int,
        val first: SearchDecision,
        val second: SearchDecision,
    ) {
        var assertions = 0

        fun position(decision: SearchDecision): String? = when {
            decision === first -> "first"
            decision === second -> "second"
            else -> null
        }
    }

    var started: Boolean = false
        private set
    private var child: Child? = null
    private var nomination: Nomination? = null
    private val prefix = if (tracePrefix) ArrayList<Nomination>() else null
    private var restartCount = 0
    private var truncated = false
    private var repeatedPairs = 0

    fun nominate(parent: Parent, ordered: List<SearchDecision>, depth: Int, applied: Boolean) {
        if (ordered.size != 2) return
        if (nomination != null && (prefix == null || started)) return
        if (prefix?.size == 32) {
            if (!truncated) {
                truncated = true
                emit("prefix-truncated size=${prefix.size}")
            }
            return
        }
        val first = ordered[0]
        val tracked = Nomination(prefix?.size ?: 0, parent.stamp, depth, first, ordered[1])
        if (nomination == null) {
            nomination = tracked
            emitSelection("nomination", parent, first, depth, applied)
        }
        if (prefix == null || started) return
        prefix.add(tracked)
        emitSelection("prefix-nomination index=${tracked.index} restart=$restartCount", parent, first, depth, applied)
    }

    fun assertion(decision: SearchDecision, status: String) {
        val active = if (started) null else prefix
        val tracked = active?.lastOrNull { it.position(decision) != null } ?: nomination ?: return
        if (tracked.assertions >= 16) return
        val position = tracked.position(decision) ?: return
        tracked.assertions++
        val event = "stamp=${tracked.stamp} depth=${tracked.depth} position=$position status=$status decision=$decision"
        if (tracked === nomination) emit("assertion $event")
        if (active != null) emit("prefix-assertion index=${tracked.index} $event")
    }

    fun commit(parent: Parent, decision: SearchDecision, depth: Int, applied: Boolean) {
        if (started) return
        started = true
        child = Child(parent, depth)
        emitSelection("commit", parent, decision, depth, applied)
    }

    private fun emitSelection(kind: String, parent: Parent, decision: SearchDecision, depth: Int, applied: Boolean) {
        emit("$kind stamp=${parent.stamp} depth=$depth mode=${if (applied) "applied" else "withheld"} " +
            "${geometry(parent)} decision=$decision")
    }

    fun repeatedPair(parent: Parent) {
        if (repeatedPairs < 32) emit("repeat-decline restart=$restartCount stamp=${parent.stamp} ${geometry(parent)}")
        if (repeatedPairs == 32) emit("repeat-decline-truncated")
        if (repeatedPairs <= 32) repeatedPairs++
    }

    private fun geometry(parent: Parent): String {
        val projected = parent.forecast
        return "variable=${parent.variable} point=${parent.point} parent=${projected.parent} " +
            "cutoff=${parent.cutoff - parent.scope.objectiveConstant.toDouble()} " +
            "recent=${projected.recentDown},${projected.recentUp},${projected.recentAge} " +
            "prior=${projected.priorDown},${projected.priorUp},${projected.priorAge}"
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
        restartCount++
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
