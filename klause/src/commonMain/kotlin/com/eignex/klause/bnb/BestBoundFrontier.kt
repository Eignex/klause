package com.eignex.klause.bnb

import com.eignex.klause.result.TerminationReason
import com.eignex.util.numbers.BigFraction

// A worker can keep one preferred child for a warm plunge. Its active bound and unstarted
// child both participate in the shared bound until ownership is released or stolen.
internal class BestBoundFrontier(
    private val shared: BnbSharedTree,
    private val config: BnbConfig,
    private val stats: BnbStats,
    private val retainPausedNode: Boolean = false,
) : AutoCloseable {
    private val slot = shared.registerWorker()
    private var plungeDepth = 0
    private var closed = false
    private var paused: BnbNode? = null
    val hasPausedNode: Boolean get() = paused != null

    val workerId: Int get() = slot.id

    fun claim(): BnbClaimResult {
        paused?.let {
            paused = null
            return BnbClaimResult.Node(it, stolen = false)
        }
        val claim = shared.claimNext(slot)
        if (claim is BnbClaimResult.Node) {
            if (!claim.fromPlunge) plungeDepth = 0
            if (claim.stolen) {
                stats.nodesStolen++
            } else if (claim.node.depth == 0) {
                stats.peakOpenNodes = maxOf(stats.peakOpenNodes, 1L)
            }
        }
        return claim
    }

    inline fun split(
        branch: BnbBranch,
        child: (BnbBranchChild) -> BnbNode,
        register: (List<BnbNode>) -> Unit,
    ) {
        val nodes = ArrayList<BnbNode>(branch.children.size)
        var preferredChild: BnbNode? = null
        for (spec in branch.children) {
            val node = child(spec)
            nodes.add(node)
            if (spec.preferred && preferredChild == null) preferredChild = node
        }
        register(nodes)

        val effectivePlungeLimit = if (!shared.incumbentObjective.isFinite()) {
            maxOf(config.plungeLimit, config.preIncumbentPlungeLimit)
        } else {
            config.plungeLimit
        }
        val plungeCandidate = if (plungeDepth < effectivePlungeLimit || shared.openCount >= config.maxOpenNodes) {
            preferredChild ?: nodes.first()
        } else null
        if (plungeCandidate != null) plungeDepth++

        val liveOpen = shared.enqueueChildren(slot, nodes, plungeCandidate)
        if (liveOpen > stats.peakOpenNodes) stats.peakOpenNodes = liveOpen
    }

    fun tighten(child: BnbNode) = shared.setPlungeNode(slot, child)

    fun updateBound(bound: Double, exact: BigFraction?) = shared.updateActiveBound(slot, bound, exact)

    fun raiseBounds(bound: Double, exact: BigFraction?): Boolean = shared.raiseOpenDualBounds(bound, exact, slot)

    fun release(requeue: BnbNode? = null) {
        // A live theory query captures its owner's arithmetic and caches. Keep both its
        // active bound and its claim until that worker resumes the query.
        if (retainPausedNode && requeue != null) paused = requeue else shared.releaseActive(slot, requeue)
    }

    fun pause() {
        // A joined wave keeps its owners. Other lanes can still steal an unstarted child.
        if (shared.concurrent && !config.preserveInitialPlunge) shared.releasePlunge(slot)
    }

    fun restart() {
        shared.releasePlunge(slot)
        plungeDepth = 0
    }

    override fun close() {
        if (closed) return
        closed = true
        if (paused != null) shared.finishStopped(TerminationReason.Cancelled)
        paused = null
        shared.unregisterWorker(slot)
    }
}
