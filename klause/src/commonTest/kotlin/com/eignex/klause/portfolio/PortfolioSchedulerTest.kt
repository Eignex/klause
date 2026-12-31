package com.eignex.klause.portfolio

import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.SolveStats
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioSchedulerTest {
    private val complete = SchedulingArm(ArmFamily.Backtrack, emptySet())
    private val twoComplete = listOf(complete, complete)

    private fun leadingTurns(
        advance: SearchAdvance?,
        count: Int,
        improvedBy: Int? = null,
        retirePeer: Boolean = false,
    ): List<PortfolioClaim> {
        val arm = SchedulingArm(ArmFamily.Backtrack, emptySet(), leads = true, advance = advance)
        val scheduler = testScheduler(
            listOf(complete, arm),
            retired = booleanArrayOf(retirePeer, false),
            pickArm = 1,
        )
        if (improvedBy != null) {
            scheduler.endFeasibilityCoverage()
            scheduler.incumbentImproved(improvedBy)
        }
        return List(count) {
            checkNotNull(scheduler.claim(0)).also { c ->
                scheduler.settle(c, null, c.initialProbe, c.sliceWork, false, false)
                scheduler.finish(c, 0L)
            }
        }
    }

    @Test
    fun `a leading arm should exceed its share only while holding the best solution`() {
        for (improvedBy in listOf(1, 0)) {
            val turns = leadingTurns(advance = null, count = 40, improvedBy = improvedBy)
            val own = turns.filter { it.arm == 1 }
            val share = CONTINUED_SEARCH_SHARE * turns.sumOf { it.sliceWork }
            val exceeded = own.sumOf { it.sliceWork } > share + own.maxOf { it.sliceWork }
            assertEquals(improvedBy == 1, exceeded, "improvedBy=$improvedBy")
        }
    }

    @Test
    fun `what a leading arm spent beforehand should count against its share until peers retire`() {
        val advance = SearchAdvance(nanos = 0L, work = 1_000L, TestTimeSource().markNow())
        assertTrue(leadingTurns(advance, count = 5, retirePeer = false).all { it.arm == 0 })
        assertEquals(1, leadingTurns(advance, count = 1, retirePeer = true).single().arm)
    }

    @Test
    fun `pending preparation should resume after the last sibling probe`() {
        val scheduler = testScheduler(twoComplete, preparing = true)
        repeat(3) {
            val c = checkNotNull(scheduler.claim(0))
            scheduler.settle(
                c,
                null,
                newSearch = c.initialProbe,
                work = 10L,
                failed = false,
                initializationCancelled = false,
            )
            if (c.arm == 1) scheduler.paused(c, openingConsumedSlice = false, noMoves = false)
            scheduler.finish(c, 0L)
        }
        val next = checkNotNull(scheduler.claim(0))
        assertEquals(1, next.arm)
        assertTrue(next.preparationRevisit)
    }

    @Test
    fun `retained proof coverage should precede productive preparation continuation`() {
        val snapshots = Array(2) { ArmSnapshot(hasResumableSearch = true) }
        val roster = SchedulingRoster(twoComplete, snapshots, BooleanArray(2), BooleanArray(2))
        val settings = SchedulerSettings(testSliceLimits, TestTimeSource(), lanes = 1, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 1))
        val proof = checkNotNull(scheduler.claim(0))
        scheduler.settle(proof, null, true, 10L, false, false)
        scheduler.finish(proof, 0L)
        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved()
        scheduler.startImprovementPhase()
        val peer = checkNotNull(scheduler.claim(0))
        peer.improved = true
        snapshots[peer.arm] = ArmSnapshot(canContinuePreparation = true)
        scheduler.settle(peer, null, true, 10L, false, false)
        scheduler.paused(peer, openingConsumedSlice = false, noMoves = false)
        scheduler.finish(peer, 0L)

        assertEquals(proof.arm, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `a failed and retired arm should leave the surviving worker eligible`() {
        val retired = BooleanArray(2)
        val scheduler = testScheduler(twoComplete, retired = retired)
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        scheduler.runTurn(1, newSearch = true, work = 10L)
        val failed = checkNotNull(scheduler.claim(0) { it == 0 })
        scheduler.settle(failed, null, true, 0L, failed = true, initializationCancelled = false)
        retired[failed.arm] = true
        scheduler.finish(failed, 0L)

        assertEquals(1, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `a decision reservation should follow only the original retained handle`() {
        for (closed in listOf(false, true)) {
            val budget = NodeBudget(10)
            val snapshots = Array(2) { ArmSnapshot(hasResumableSearch = true) }
            val roster = SchedulingRoster(twoComplete, snapshots, BooleanArray(2), BooleanArray(2))
            val bounded = SchedulerSettings(testSliceLimits, TestTimeSource(), 1, true, nodeBudget = budget)
            val scheduler = PortfolioScheduler(roster, bounded, fixedBandit(2, 1))
            scheduler.endFeasibilityCoverage()
            scheduler.startImprovementPhase()
            val productive = checkNotNull(scheduler.claim(0))
            snapshots[0] = ArmSnapshot(hasResumableSearch = true, canResumeDecisions = true)
            repeat(2) { budget.spend() }
            scheduler.recordAcceptedImprovement(productive)
            scheduler.settle(productive, null, true, 2L, false, false)
            if (closed) scheduler.handleClosed(productive.arm)
            scheduler.finish(productive, 0L)
            val peer = checkNotNull(scheduler.claim(0))
            repeat(5) { budget.spend() }
            scheduler.settle(peer, null, true, 5L, false, false)
            scheduler.finish(peer, 0L)

            assertEquals(if (closed) peer.arm else productive.arm, checkNotNull(scheduler.claim(0)).arm)
        }
    }

    @Test
    fun `an unproductive auxiliary trial should request retirement without removing the worker`() {
        val roster = SchedulingRoster(
            twoComplete, Array(2) { ArmSnapshot(hasResumableSearch = true) }, BooleanArray(2), BooleanArray(2),
        )
        val trial = SchedulerSettings(testSliceLimits, TestTimeSource(), 1, true, incumbentProbeArms = setOf(0))
        val scheduler = PortfolioScheduler(roster, trial, fixedBandit(2, 0))
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        val claim = checkNotNull(scheduler.claim(0))
        claim.hadIncumbent = true
        val settlement = scheduler.settle(claim, null, true, Long.MAX_VALUE, false, false)

        assertEquals(claim.arm, settlement.retirement?.arm)
        assertTrue(roster.free(claim.arm))
    }

    @Test
    fun `an initial probe interrupted by a turn cap should resume before probing siblings`() {
        val scheduler = testScheduler(twoComplete, pickArm = 1, limits = SliceLimits(100, 1000, 100, 1000, 1.5))
        val cap = TurnCap(workLeft = 20L, decisionLeft = 20L, millisLeft = Long.MAX_VALUE)

        fun step(expectedArm: Int, expectedSlice: Long, work: Long, newSearch: Boolean, interrupted: Boolean) {
            val c = checkNotNull(scheduler.claim(0, cap))
            assertEquals(expectedArm, c.arm)
            assertEquals(expectedSlice, c.sliceWork)
            scheduler.settle(c, null, newSearch, work, false, false, turnInterrupted = interrupted)
            scheduler.finish(c, 0L)
        }
        step(0, 100L, 20L, newSearch = true, interrupted = true)
        step(0, 80L, 80L, newSearch = false, interrupted = true)
        step(0, 100L, 100L, newSearch = false, interrupted = false)
        assertEquals(1, checkNotNull(scheduler.claim(0, cap)).arm)
    }

    @Test
    fun `whole run shares should survive improvement while pre incumbent shares stop at first incumbent`() {
        val arms = List(3) { SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true) }
        val scheduler = testScheduler(
            arms,
            minShares = doubleArrayOf(0.5, 0.0, 0.0),
            preIncumbentShares = doubleArrayOf(0.0, 0.4, 0.0),
            pickArm = 2,
        )
        repeat(5) { scheduler.runTurn(newSearch = it < 3, work = 10L) }
        fun stepExpect(expected: Int, work: Long) {
            val c = checkNotNull(scheduler.claim(0))
            assertEquals(expected, c.arm)
            scheduler.settle(c, null, false, work, false, false)
            scheduler.finish(c, 0L)
        }
        stepExpect(0, 20L)
        stepExpect(1, 10L)
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        stepExpect(2, 40L)
        stepExpect(0, 40L)
        assertEquals(2, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `parallel numerical branch choice should queue continuation for the LP arm`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            complete,
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
        )
        val scheduler = testScheduler(arms, lanes = 2, workScheduled = false, pickArm = 1)
        val lpCommitted = LpStatsSink().also { it.observeCheckedVariableCommit() }.snapshot()
        repeat(3) {
            val c = checkNotNull(scheduler.claim(0))
            scheduler.settle(c, if (c.arm == 0) SolveStats(lp = lpCommitted) else null, true, 10L, false, false)
            scheduler.finish(c, 1L)
        }
        assertEquals(0, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `parallel funded core continuation should prioritize core coverage workers`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), improvementOnly = true, restartingSearch = true),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), auxiliaryProof = true),
        )
        val snap = Array(3) { ArmSnapshot(hasResumableSearch = true, coreContinuationGrants = if (it == 2) 1L else 0L) }
        val roster = SchedulingRoster(arms, snap, BooleanArray(3), BooleanArray(3))
        val settings = SchedulerSettings(testSliceLimits, TestTimeSource(), lanes = 2, workScheduled = false)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(3, 1))
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        repeat(3) {
            val c = checkNotNull(scheduler.claim(0))
            scheduler.settle(c, null, true, 10L, false, false)
            scheduler.finish(c, 1L)
        }
        assertEquals(0, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `parallel slice ladder should grow at the same per-round pace as a single lane`() {
        val growthLimits = SliceLimits(10, 1_000, 10, 1_000, 2.0)
        val arms = List(6) { complete }
        val single = testScheduler(arms, lanes = 1, limits = growthLimits)
        val parallel = testScheduler(arms, lanes = 4, limits = growthLimits)
        repeat(3) { single.runTurn() }
        repeat(6) { parallel.runTurn() }

        val initialParallel = checkNotNull(parallel.claim(0))
        parallel.settle(initialParallel, null, false, initialParallel.sliceWork, false, false)
        parallel.finish(initialParallel, 0L)
        val midRound = checkNotNull(parallel.claim(0))
        assertEquals(initialParallel.sliceWork, midRound.sliceWork)
        parallel.settle(midRound, null, false, midRound.sliceWork, false, false)
        parallel.finish(midRound, 0L)
        repeat(2) { parallel.runTurn() }
        repeat(2) { single.runTurn() }

        val parallelNext = checkNotNull(parallel.claim(0))
        val singleNext = checkNotNull(single.claim(0))
        assertTrue(parallelNext.sliceWork > initialParallel.sliceWork)
        assertEquals(singleNext.sliceWork, parallelNext.sliceWork)
    }

    @Test
    fun `early core trial should enter after complete arms finish compact probe coverage`() {
        val arms = listOf(
            complete,
            SchedulingArm(ArmFamily.LocalSearch, emptySet(), acceptsInstructionBudget = true),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), auxiliaryProof = true, earlyCoreTrial = true),
        )
        val compact = SliceLimits(2_000, 60_000, 5_000, 150_000, 1.5, probeMillis = 300, probeWork = 1_250)
        val scheduler = testScheduler(arms, limits = compact)
        val first = checkNotNull(scheduler.claim(0))
        assertEquals(0, first.arm)
        scheduler.settle(first, null, true, first.sliceWork, false, false)
        scheduler.finish(first, 0L)

        assertEquals(2, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `declined lp default arm with zero solves and blocks should retire after probing`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val scheduler = testScheduler(arms, hasResumableSearch = false)
        val declinedLp = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeNodePass()
        }.snapshot()
        val settlement = scheduler.runTurn(stats = SolveStats(lp = declinedLp), newSearch = true, work = 10L)
        assertEquals(0, settlement.retirement?.arm)
    }

    @Test
    fun `auxiliary core guided arm should wake ahead of improvement only heuristics once primary probes finish`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            SchedulingArm(ArmFamily.Lns, COUNTED_SIGNALS, improvementOnly = true),
            SchedulingArm(
                ArmFamily.Backtrack, emptySet(),
                auxiliaryProof = true, retainInitialProofCoverage = true, improvementOnly = true,
            ),
        )
        val scheduler = testScheduler(arms)
        repeat(FAST_START_COMPLETE_PROBES) { turn -> scheduler.runTurn(0, newSearch = turn == 0) }
        scheduler.runTurn(1, newSearch = true)
        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved(1)
        scheduler.startImprovementPhase()

        assertEquals(3, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `wall clock completed initial probe should unlock auxiliary proof arms without reaching probe work`() {
        val limits = SliceLimits(2_000, 60_000, 5_000, 150_000, 1.5, probeMillis = 300, probeWork = 5_000)
        for (earlyCoreTrial in listOf(false, true)) {
            val clock = TestTimeSource()
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.DomWdeg),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
                SchedulingArm(ArmFamily.Lns, COUNTED_SIGNALS, improvementOnly = true),
                SchedulingArm(
                    ArmFamily.Backtrack,
                    emptySet(),
                    auxiliaryProof = true,
                    earlyCoreTrial = earlyCoreTrial,
                    retainInitialProofCoverage = true,
                    improvementOnly = !earlyCoreTrial,
                ),
            )
            val roster = SchedulingRoster(
                arms,
                Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(arms.size),
                BooleanArray(arms.size),
            )
            val scheduler = PortfolioScheduler(
                roster,
                SchedulerSettings(limits, clock, lanes = 1, workScheduled = false),
                fixedBandit(arms.size, 0),
            )
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                val claim = checkNotNull(scheduler.claim(0))
                assertEquals(0, claim.arm)
                clock += 300.milliseconds
                scheduler.settle(claim, null, newSearch = turn == 0, work = 5_000L, false, false)
                scheduler.finish(claim, 300_000_000L)
            }
            val slowProbe = checkNotNull(scheduler.claim(0))
            assertEquals(1, slowProbe.arm)
            assertTrue(slowProbe.initialProbe)
            clock += 300.milliseconds
            scheduler.settle(slowProbe, null, newSearch = true, work = 500L, false, false)
            scheduler.finish(slowProbe, 300_000_000L)
            if (!earlyCoreTrial) {
                val ls = checkNotNull(scheduler.claim(0) { it == 2 })
                clock += 300.milliseconds
                scheduler.settle(ls, null, newSearch = true, work = 5_000L, false, false)
                scheduler.finish(ls, 300_000_000L)
                scheduler.endFeasibilityCoverage()
                scheduler.incumbentImproved(2)
                scheduler.startImprovementPhase()
            }

            assertEquals(4, checkNotNull(scheduler.claim(0)).arm, "earlyCoreTrial=$earlyCoreTrial")
        }
    }

    @Test
    fun `partial initial probe below wall clock cap should wait until probe time or work completes`() {
        val limits = SliceLimits(2_000, 60_000, 5_000, 150_000, 1.5, probeMillis = 300, probeWork = 5_000)
        for (workScheduled in listOf(false, true)) {
            val clock = TestTimeSource()
            val arms = listOf(
                complete,
                SchedulingArm(
                    ArmFamily.Backtrack,
                    emptySet(),
                    auxiliaryProof = true,
                    earlyCoreTrial = true,
                    retainInitialProofCoverage = true,
                ),
            )
            val roster = SchedulingRoster(
                arms,
                Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(arms.size),
                BooleanArray(arms.size),
            )
            val scheduler = PortfolioScheduler(
                roster,
                SchedulerSettings(limits, clock, lanes = 1, workScheduled = workScheduled),
                fixedBandit(arms.size, 0),
            )
            val first = checkNotNull(scheduler.claim(0))
            assertEquals(0, first.arm)
            clock += (if (workScheduled) 300L else 100L).milliseconds
            scheduler.settle(first, null, newSearch = true, work = 500L, false, false)
            scheduler.finish(first, 0L)

            val second = checkNotNull(scheduler.claim(0))
            assertEquals(0, second.arm, "workScheduled=$workScheduled")
            clock += 200.milliseconds
            scheduler.settle(second, null, newSearch = false, work = 500L, false, false)
            scheduler.finish(second, 0L)

            if (workScheduled) {
                val third = checkNotNull(scheduler.claim(0))
                assertEquals(0, third.arm)
                scheduler.settle(third, null, newSearch = false, work = 4_000L, false, false)
                scheduler.finish(third, 0L)
            }
            assertEquals(1, checkNotNull(scheduler.claim(0)).arm, "workScheduled=$workScheduled")
        }
    }

    @Test
    fun `fast start preparation time should not satisfy wall clock probe coverage before leader searches`() {
        val limits = SliceLimits(2_000, 60_000, 5_000, 150_000, 1.5, probeMillis = 300, probeWork = 5_000)
        val clock = TestTimeSource()
        val arms = listOf(
            complete,
            SchedulingArm(
                ArmFamily.Backtrack,
                emptySet(),
                auxiliaryProof = true,
                earlyCoreTrial = true,
                retainInitialProofCoverage = true,
            ),
        )
        val snapshots = Array(arms.size) { ArmSnapshot(preparationPending = it == 0, hasResumableSearch = true) }
        val roster = SchedulingRoster(arms, snapshots, BooleanArray(arms.size), BooleanArray(arms.size))
        val scheduler = PortfolioScheduler(
            roster,
            SchedulerSettings(limits, clock, lanes = 1, workScheduled = false),
            fixedBandit(arms.size, 0),
        )
        val prep = checkNotNull(scheduler.claim(0))
        assertEquals(0, prep.arm)
        prep.preparing = true
        prep.preparationPendingAfter = false
        snapshots[0] = ArmSnapshot(preparationPending = false, hasResumableSearch = true)
        clock += 300.milliseconds
        scheduler.settle(prep, null, newSearch = true, work = 0L, false, false)
        scheduler.finish(prep, 300_000_000L)

        val search = checkNotNull(scheduler.claim(0))
        assertEquals(0, search.arm)
        clock += 300.milliseconds
        scheduler.settle(search, null, newSearch = false, work = 500L, false, false)
        scheduler.finish(search, 300_000_000L)

        assertEquals(1, checkNotNull(scheduler.claim(0)).arm)
    }
}
