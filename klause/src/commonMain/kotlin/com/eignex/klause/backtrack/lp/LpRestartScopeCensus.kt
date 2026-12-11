package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.VarRef

internal class LpRestartScopeCensus {
    private class Boundary(val relaxation: LpRelaxation, val cutoff: Double)

    private class Sample(val parent: Any, val gain: Double, val node: Long, val checked: Long, val restart: Int)

    private val samples = HashMap<Pair<VarRef, Boolean>, Sample>()
    private var boundary: Boundary? = null
    private var node = 0L
    private var checked = 0L
    private var restart = 0
    private var chain = 0

    fun beginNode() {
        node++
    }

    fun clear(searchRestart: Boolean, scope: LpRelaxation?, cutoff: Double) {
        if (searchRestart) restart++
        if (searchRestart && scope != null && boundary == null) {
            boundary = Boundary(scope, cutoff)
            report("stage=restart samples=${samples.size}")
            return
        }
        if (boundary != null || samples.isNotEmpty()) {
            report("stage=discard reason=${if (searchRestart) "unobserved-restart" else "non-restart"}")
        }
        boundary = null
        invalidate()
    }

    fun checkedPoint(relaxation: LpRelaxation, cutoff: Double, scopeChanged: Boolean) {
        checked++
        val prior = boundary
        boundary = null
        if (prior != null) {
            val a = prior.relaxation
            val old = checkNotNull(a.model.exactState)
            val next = checkNotNull(relaxation.model.exactState)
            val baseMatch = old.baseModel === next.baseModel
            val rowsMatch = old.rows === next.rows
            val objectiveMatch = old.model.objective === next.model.objective
            val offsetMatch = a.objectiveConstant == relaxation.objectiveConstant
            val cutoffMatch = prior.cutoff == cutoff
            val columnsMatch = a.colVarId.contentEquals(relaxation.colVarId)
            val booleansMatch = a.colIsBool.contentEquals(relaxation.colIsBool)
            val match = baseMatch && rowsMatch && objectiveMatch && offsetMatch && cutoffMatch &&
                columnsMatch && booleansMatch
            report(
                "stage=boundary compatible=$match base=$baseMatch rows=$rowsMatch objective=$objectiveMatch" +
                    " offset=$offsetMatch cutoff=$cutoffMatch columns=$columnsMatch booleans=$booleansMatch" +
                    " samples=${samples.size}",
            )
            if (!match) invalidate()
        } else if (scopeChanged) {
            report("stage=discard reason=checked-scope-change samples=${samples.size}")
            invalidate()
        }
    }

    fun sample(variable: VarRef, up: Boolean, gain: Double, parent: Any?, probe: Boolean) {
        if (parent == null) return
        val last = samples.put(variable to up, Sample(parent, gain, node, checked, restart)) ?: return
        val sameParent = last.parent === parent
        val agrees = maxOf(last.gain, gain) <= 2.0 * minOf(last.gain, gain)
        report(
            "stage=repeat variable=${if (variable is VarRef.Bool) "b" else "i"}${variable.varId}" +
                " side=${if (up) "up" else "down"} sameParent=$sameParent agrees=$agrees" +
                " positive=${last.gain > 0.0 && gain > 0.0} probe=$probe restartGap=${restart - last.restart}" +
                " nodeGap=${node - last.node} checkedGap=${checked - last.checked}",
        )
    }

    private fun invalidate() {
        samples.clear()
        chain++
    }

    private fun report(event: String) {
        println("c restart-census owner=${hashCode()} node=$node checked=$checked restart=$restart chain=$chain $event")
    }
}
