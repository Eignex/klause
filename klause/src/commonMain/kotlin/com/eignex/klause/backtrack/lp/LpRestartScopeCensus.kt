package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.VarRef

internal class LpRestartScopeCensus {
    private class Boundary(val relaxation: LpRelaxation, val cutoff: Double)

    private class Bounds(model: ExactLpModel) {
        private val entries = Array(model.n) { model.column(it).bounds }

        fun matches(other: Bounds): Boolean = entries.size == other.entries.size && entries.indices.all {
            equalSide(entries[it].lower, other.entries[it].lower) &&
                equalSide(entries[it].upper, other.entries[it].upper)
        }

        private fun equalSide(a: ExactLpSide?, b: ExactLpSide?): Boolean =
            a?.number?.value == b?.number?.value && a?.strict == b?.strict
    }

    private class Sample(
        val parent: Any, val bounds: Bounds?, val gain: Double, val node: Long, val checked: Long, val restart: Int,
    )

    private val parents = LinkedHashMap<Any, Bounds>()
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
        parents.clear()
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
        val state = checkNotNull(relaxation.model.exactState)
        val anchor = state.boundSnapshotIdentity
        if (anchor !in parents) {
            if (parents.size == 128) parents.remove(parents.keys.first())
            parents[anchor] = Bounds(state.model)
        }
    }

    fun sample(variable: VarRef, up: Boolean, gain: Double, parent: Any?, probe: Boolean) {
        if (parent == null) return
        val bounds = parents[parent]
        val name = if (variable is VarRef.Bool) "b${variable.varId}" else "i${variable.varId}"
        val side = if (up) "up" else "down"
        report("stage=sample variable=$name side=$side gain=$gain probe=$probe parentKnown=${bounds != null}")
        val last = samples.put(variable to up, Sample(parent, bounds, gain, node, checked, restart)) ?: return
        val sameParent = last.parent === parent
        val sameBounds = when {
            sameParent -> true
            bounds != null && last.bounds != null -> bounds.matches(last.bounds)
            else -> null
        }
        val agrees = maxOf(last.gain, gain) <= 2.0 * minOf(last.gain, gain)
        report(
            "stage=repeat variable=$name side=$side sameParent=$sameParent sameBounds=$sameBounds agrees=$agrees" +
                " positive=${last.gain > 0.0 && gain > 0.0} probe=$probe restartGap=${restart - last.restart}" +
                " nodeGap=${node - last.node} checkedGap=${checked - last.checked}",
        )
    }

    private fun invalidate() {
        parents.clear()
        samples.clear()
        chain++
    }

    private fun report(event: String) {
        println("c restart-census owner=${hashCode()} node=$node checked=$checked restart=$restart chain=$chain $event")
    }
}
