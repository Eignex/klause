package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.TestTimeSource

class PortfolioSchedulerTest {
    private val complete = SchedulingArm(ArmFamily.Backtrack, emptySet())
    private val workers = listOf(complete, complete)
    private val snapshots = Array(2) { ArmSnapshot(hasResumableSearch = true) }
    private val busy = BooleanArray(2)
    private val retired = BooleanArray(2)
    private val roster = SchedulingRoster(workers, snapshots, busy, retired)
    private val limits = SliceLimits(1, 10, 10, 100, 1.5)
    private val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true)

    @Test
    fun `pending preparation should resume after the last sibling probe`() {
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 0))
        repeat(2) {
            val claim = checkNotNull(scheduler.claim(0))
            scheduler.settle(claim, null, newSearch = true, work = 10L, failed = false, initializationCancelled = false)
            if (claim.arm == 1) scheduler.paused(claim, openingConsumedSlice = false, noMoves = false)
            scheduler.finish(claim, 0)
        }

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(1, next.arm)
        assertTrue(next.preparationRevisit)
    }

    @Test
    fun `retained proof coverage should precede productive preparation continuation`() {
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 1))
        val proof = checkNotNull(scheduler.claim(0))
        scheduler.settle(proof, null, newSearch = true, work = 10L, failed = false, initializationCancelled = false)
        scheduler.finish(proof, 0)
        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved()
        scheduler.startImprovementPhase()
        val peer = checkNotNull(scheduler.claim(0))
        peer.improved = true
        snapshots[peer.arm] = ArmSnapshot(canContinuePreparation = true)
        scheduler.settle(peer, null, newSearch = true, work = 10L, failed = false, initializationCancelled = false)
        scheduler.paused(peer, openingConsumedSlice = false, noMoves = false)
        scheduler.finish(peer, 0)

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(proof.arm, next.arm)
    }

    @Test
    fun `a failed and retired arm should leave the surviving worker eligible`() {
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 0))
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        val peer = checkNotNull(scheduler.claim(0) { it == 1 })
        scheduler.settle(peer, null, newSearch = true, work = 10L, failed = false, initializationCancelled = false)
        scheduler.finish(peer, 0)
        val failed = checkNotNull(scheduler.claim(0))
        scheduler.settle(failed, null, newSearch = true, work = 0L, failed = true, initializationCancelled = false)
        retired[failed.arm] = true
        scheduler.finish(failed, 0)

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(1, next.arm)
    }

    @Test
    fun `a decision reservation should follow only the original retained handle`() {
        for (closed in listOf(false, true)) {
            val budget = NodeBudget(10)
            val bounded = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true,
                nodeBudget = budget)
            val scheduler = PortfolioScheduler(roster, bounded, fixedBandit(2, 1))
            scheduler.endFeasibilityCoverage()
            scheduler.startImprovementPhase()
            val productive = checkNotNull(scheduler.claim(0))
            snapshots[0] = ArmSnapshot(hasResumableSearch = true, canResumeDecisions = true)
            repeat(2) { budget.spend() }
            scheduler.recordAcceptedImprovement(productive)
            scheduler.settle(productive, null, newSearch = true, work = 2L, failed = false,
                initializationCancelled = false)
            if (closed) scheduler.handleClosed(productive.arm)
            scheduler.finish(productive, 0)
            val peer = checkNotNull(scheduler.claim(0))
            repeat(5) { budget.spend() }
            scheduler.settle(peer, null, newSearch = true, work = 5L, failed = false, initializationCancelled = false)
            scheduler.finish(peer, 0)

            val next = checkNotNull(scheduler.claim(0))

            assertEquals(if (closed) peer.arm else productive.arm, next.arm)
        }
    }

    @Test
    fun `an unproductive auxiliary trial should request retirement without removing the worker`() {
        val trial = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true,
            incumbentProbeArms = setOf(0))
        val scheduler = PortfolioScheduler(roster, trial, fixedBandit(2, 0))
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        val claim = checkNotNull(scheduler.claim(0))
        claim.hadIncumbent = true

        val settlement = scheduler.settle(claim, null, newSearch = true, work = Long.MAX_VALUE,
            failed = false, initializationCancelled = false)

        assertEquals(claim.arm, settlement.retirement?.arm)
        assertTrue(roster.free(claim.arm))
    }

    @Test
    fun `an initial probe interrupted by a turn cap should resume before probing siblings`() {
        val probeLimits = SliceLimits(100, 1000, 100, 1000, 1.5)
        val probeSettings = SchedulerSettings(probeLimits, TestTimeSource(), lanes = 1, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, probeSettings, fixedBandit(2, 1))
        val cap = TurnCap(workLeft = 20L, decisionLeft = 20L, millisLeft = Long.MAX_VALUE)

        val first = checkNotNull(scheduler.claim(0, cap))
        assertEquals(0, first.arm)
        assertEquals(100L, first.sliceWork)
        scheduler.settle(first, null, newSearch = true, work = 20L, failed = false,
            initializationCancelled = false, turnInterrupted = true)
        scheduler.finish(first, 0)

        val resumed = checkNotNull(scheduler.claim(0, cap))
        assertEquals(0, resumed.arm)
        assertEquals(80L, resumed.sliceWork)
        scheduler.settle(resumed, null, newSearch = false, work = 80L, failed = false,
            initializationCancelled = false, turnInterrupted = true)
        scheduler.finish(resumed, 0)

        val sibling = checkNotNull(scheduler.claim(0, cap))
        assertEquals(1, sibling.arm)
    }
}
