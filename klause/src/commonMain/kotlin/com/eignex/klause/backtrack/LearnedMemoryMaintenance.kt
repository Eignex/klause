package com.eignex.klause.backtrack

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.result.SearchStatsSink

internal class LearnedMemoryMaintenance {
    private data class Position(
        val owner: Any,
        val limitBytes: Long,
        val workGrant: Long,
        val scratchGrant: Long,
        val count: Int,
        val revision: Long,
        val level: Int,
        val undo: Int,
        val atoms: Int,
        val ownershipWork: Long,
        val sharingBytes: Long,
        val sharedLearning: Any?,
        val inprocessingWork: Long,
        val publication: Boolean,
    )

    private var observed: Position? = null
    private val schedule = LearnedStoreSchedule()
    fun reset() {
        observed = null
        schedule.reset()
    }

    fun run(
        session: PropagationSession,
        params: BacktrackParams,
        inprocessing: Inprocessing?,
        stats: SearchStatsSink?,
        conflicts: Long,
    ) {
        schedule.run(session, params, inprocessing?.retainsPublication == true, conflicts)
        val limit = params.learnedMemoryBytes ?: return
        fun position() = Position(session.sharingIdentity, limit, params.learnedMemoryWork,
            params.learnedMemoryScratchBytes, session.learnedClauseCount, session.learnedClauseRevision,
            session.decisionLevel, session.explanationState.undoTop, session.explanationState.atoms.intVar.size,
            session.ownershipWork, session.retainedSharingSize?.invoke() ?: 0L,
            session.sharedLearningPosition?.invoke(),
            inprocessing?.retainedRevision ?: 0L, inprocessing?.retainsPublication == true)
        if (observed == position()) return
        val result = session.reclaimLearnedMemory(limit, params.learnedMemoryWork, params.learnedMemoryScratchBytes,
            { inprocessing?.releaseRetainedBuffers() ?: false }, inprocessing?.retainsPublication == true)
        // Cancelled observation yields to search; funded physical cleanup retains its next opportunity.
        observed = if (result.continuationPending) null else position()
        stats?.noteInprocessing("learnedMemory${result.status.name}", 1L)
        stats?.noteInprocessing("learnedMemoryWork", result.work)
        if (result.protectedLimitExceeded) stats?.noteInprocessing("learnedMemoryProtectedLimit", 1L)
    }
}
