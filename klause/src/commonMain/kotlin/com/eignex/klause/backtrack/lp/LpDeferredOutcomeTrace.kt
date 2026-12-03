package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision

internal class LpDeferredOutcomeTrace(private val emit: (String) -> Unit) {
    class Parent(
        val stamp: Int,
        val state: LpExactState,
        val cutoff: Double,
        val relaxation: LpRelaxation,
        val reference: LpPassiveVariableChoice.Candidate,
        val proposed: LpPassiveVariableChoice.Candidate,
        val chosen: LpPassiveVariableChoice.Candidate,
        val referenceProjection: String,
        val proposedProjection: String,
    )

    private class Frame(val id: Int, val depth: Int, val parent: Parent, val decisions: List<SearchDecision>)

    private val frames = ArrayList<Frame>()
    private var sequence = 0
    private var remaining = 128
    private var active: Pair<Frame, Int>? = null
    private var lpNode = false
    var parent: Parent? = null

    fun frame(alternatives: List<SearchDecision>, depth: Int) {
        val scope = parent ?: return
        parent = null
        if (sequence >= 8) return
        val down = alternatives.getOrNull(0) as? SearchDecision.IntAtMost ?: return
        val up = alternatives.getOrNull(1) as? SearchDecision.IntAtLeast ?: return
        val variable = scope.chosen.variable.varId
        val split = kotlin.math.floor(scope.chosen.point).toLong()
        if (alternatives.size != 2 || down.variable != variable || up.variable != variable ||
            down.upper != split || up.lower != split + 1
        ) return
        val entry = Frame(++sequence, depth, scope, alternatives)
        frames.add(entry)
        row(entry, -1, "frame",
            "stamp=${scope.stamp} depth=$depth cutoff=${scope.cutoff - scope.relaxation.objectiveConstant.toDouble()} " +
                "reference=${scope.reference.variable.varId} referencePoint=${scope.reference.point} " +
                "proposal=${scope.proposed.variable.varId} proposalPoint=${scope.proposed.point} " +
                "chosen=$variable split=$split referenceProjection=${scope.referenceProjection} " +
                "proposalProjection=${scope.proposedProjection}")
    }

    private fun find(decision: SearchDecision): Pair<Frame, Int>? {
        for (frame in frames) {
            for (index in frame.decisions.indices) {
                if (frame.decisions[index] === decision) return frame to index
            }
        }
        return null
    }

    fun decision(decision: SearchDecision, event: String) {
        if (event == "attempt") {
            active?.let { row(it.first, it.second, "retracted-before-node") }
            active = null
            lpNode = false
        }
        val (frame, index) = find(decision) ?: return
        row(frame, index, event)
        if (event == "committed" || event == "changed-commit") active = frame to index
    }

    fun discard(alternatives: List<SearchDecision>, cause: String) {
        val index = frames.indexOfFirst { it.decisions === alternatives }
        if (index < 0) return
        val frame = frames.removeAt(index)
        row(frame, -1, "discarded", "cause=$cause")
        if (active?.first === frame) {
            active = null
            lpNode = false
        }
    }

    fun beforeLp(depth: Int, cutoff: Double) {
        val (frame, index) = active ?: return
        if (frame.depth + 1 != depth) return
        lpNode = true
        row(frame, index, "lp-node",
            "cutoff=${cutoff - frame.parent.relaxation.objectiveConstant.toDouble()} sameCutoff=${frame.parent.cutoff == cutoff}")
    }

    fun nodeStopped(depth: Int, event: String, terminal: Boolean = true, detail: String = "") {
        val (frame, index) = active ?: return
        if (frame.depth + 1 != depth) return
        row(frame, index, event, detail)
        lpNode = false
        if (terminal) active = null
    }

    fun optimum(relaxation: LpRelaxation, objective: Double) {
        if (!lpNode) return
        val (frame, index) = active ?: return
        val parent = frame.parent
        val state = relaxation.model.exactState
        val sameScope = state != null && state.baseModel === parent.state.baseModel &&
            state.rows === parent.state.rows &&
            relaxation.objectiveConstant == parent.relaxation.objectiveConstant &&
            relaxation.colVarId.contentEquals(parent.relaxation.colVarId) &&
            relaxation.colIsBool.contentEquals(parent.relaxation.colIsBool)
        row(frame, index, "lp-optimum", "objective=$objective sameScope=$sameScope")
    }

    fun lpObservation(event: String, detail: String = "") {
        if (lpNode) active?.let { row(it.first, it.second, event, detail) }
    }

    private fun row(frame: Frame, child: Int, event: String, detail: String = "") {
        if (remaining <= 0) return
        remaining--
        emit("id=${frame.id} child=$child event=$event" + if (detail.isEmpty()) "" else " $detail")
        if (remaining == 0) emit("truncated=true")
    }
}
