package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision

internal class LpChildOutcomeCensus(
    private val emit: (String) -> Unit,
    private val decisionAt: (Int) -> SearchDecision?,
    private val spent: () -> Long,
) {
    class Scope(val relaxation: LpRelaxation, val state: LpExactState) {
        fun matches(other: LpRelaxation): Boolean {
            val exact = other.model.exactState ?: return false
            return state.baseModel === exact.baseModel && state.rows === exact.rows &&
                relaxation.objectiveConstant == other.objectiveConstant &&
                relaxation.colVarId.contentEquals(other.colVarId) && relaxation.colIsBool.contentEquals(other.colIsBool)
        }
    }

    private class Frame(
        val id: Int,
        val depth: Int,
        val lower: SearchDecision.IntAtMost,
        val upper: SearchDecision.IntAtLeast,
        val scope: Scope,
    ) {
        var child: Child? = null
    }

    private class Child(val side: String, val trailDecision: SearchDecision, val start: Long) {
        var cutoff = Double.NaN
        var point = "unobserved"
        var firstWork = -1L
        var firstObjective = Double.NaN
        var publication = -1
    }

    private val frames = ArrayList<Frame>()
    private var frameId = 0
    private var publications = 0
    private var lpFrame: Frame? = null

    fun nominate(
        stamp: Int,
        depth: Int,
        point: Double,
        cutoff: Double,
        lower: SearchDecision.IntAtMost,
        upper: SearchDecision.IntAtLeast,
        scope: Scope,
    ) {
        if (frames.lastOrNull()?.depth?.let { it >= depth } == true) return
        val frame = Frame(frameId++, depth, lower, upper, scope)
        frames.add(frame)
        emit("outcome-census frame id=${frame.id} stamp=$stamp depth=$depth variable=${lower.variable} " +
            "lower=${lower.upper} point=$point cutoff=$cutoff")
    }

    fun commit(decision: SearchDecision, depth: Int) {
        val frame = frames.lastOrNull()?.takeIf { it.depth == depth && it.child == null } ?: return
        val side = when {
            frame.lower === decision -> "lower"
            frame.upper === decision -> "upper"
            else -> return
        }
        val active = decisionAt(depth) ?: return
        val start = spent()
        frame.child = Child(side, active, start)
        emit("outcome-census start id=${frame.id} side=$side work=$start")
    }

    fun beginNode(depth: Int, cutoff: Double) {
        lpFrame = frames.lastOrNull()?.takeIf { it.depth == depth && inChild(it) }
        lpFrame?.child?.let { if (it.cutoff.isNaN()) it.cutoff = cutoff }
    }

    fun optimum(relaxation: LpRelaxation) {
        val frame = lpFrame ?: return
        val child = frame.child ?: return
        if (child.point == "unobserved") {
            child.point = if (frame.scope.matches(relaxation)) "matched" else "different"
        }
    }

    fun incumbent(objective: Double) {
        if (frames.isEmpty()) return
        val publication = publications++
        val work = spent()
        for (frame in frames) {
            val child = frame.child ?: continue
            if (child.publication >= 0 || !inChild(frame)) continue
            child.firstWork = work - child.start
            child.firstObjective = objective
            child.publication = publication
        }
    }

    fun retract(level: Int, reason: String) {
        lpFrame = null
        while (frames.lastOrNull()?.depth?.let { it > level } == true) {
            val frame = frames.last()
            val child = frame.child
            if (child != null) {
                val exit = if (inChild(frame)) reason else "trail-changed"
                emit("outcome-census end id=${frame.id} side=${child.side} work=${spent()} exit=$exit " +
                    "cutoff=${child.cutoff} scope=${child.point} firstWork=${child.firstWork} " +
                    "objective=${child.firstObjective} publication=${child.publication}")
                frame.child = null
            }
            if (reason == "chronological" && frame.depth == level + 1 && child?.side == "lower") return
            frames.removeAt(frames.lastIndex)
        }
    }

    private fun inChild(frame: Frame): Boolean = frame.child?.let { decisionAt(frame.depth) === it.trailDecision } == true
}
