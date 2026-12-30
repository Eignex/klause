package com.eignex.klause.portfolio

import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.SolveStats
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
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
    fun `an expensive LP without deductions should yield its first solution reservation to a complete peer`() {
        for (pruned in listOf(false, true)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            )
            val localRoster = SchedulingRoster(arms, Array(arms.size) { ArmSnapshot() },
                BooleanArray(arms.size), BooleanArray(arms.size))
            val reserved = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true,
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0, 0.0))
            val scheduler = PortfolioScheduler(localRoster, reserved, fixedBandit(arms.size, 0))
            val lp = LpStatsSink().also {
                it.observeSolve()
                it.observeWork(100_000L)
                if (pruned) it.observePrune()
            }.snapshot()
            repeat(arms.size + 1) {
                val claim = checkNotNull(scheduler.claim(0))
                val stats = if (claim.arm == 0) SolveStats(lp = lp) else null
                scheduler.settle(claim, stats, newSearch = claim.initialProbe, work = claim.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(claim, 0L)
            }

            val next = checkNotNull(scheduler.claim(0))

            assertEquals(if (pruned) 0 else 1, next.arm)
        }
    }

    @Test
    fun `a leading arm should take the first turn`() {
        val arms = listOf(complete, SchedulingArm(ArmFamily.Backtrack, emptySet(), leads = true))
        val leading = SchedulingRoster(arms, snapshots, busy, retired)
        val scheduler = PortfolioScheduler(leading, settings, fixedBandit(2, 0))

        assertEquals(1, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `a leading arm should wait while it is ahead of its share`() {
        val turns = turnsOf(leading(advance = null), count = 40)

        val own = turns.filter { it.arm == 1 }
        val share = CONTINUED_SEARCH_SHARE * turns.sumOf { it.sliceWork }
        assertTrue(own.isNotEmpty())
        assertTrue(own.sumOf { it.sliceWork } <= share + own.maxOf { it.sliceWork })
    }

    @Test
    fun `a leading arm should run past its share while the best solution is its own`() {
        val turns = turnsOf(leading(advance = null), count = 40, improvedBy = 1)

        val own = turns.filter { it.arm == 1 }
        val share = CONTINUED_SEARCH_SHARE * turns.sumOf { it.sliceWork }
        assertTrue(own.sumOf { it.sliceWork } > share + own.maxOf { it.sliceWork })
    }

    @Test
    fun `a leading arm should be held to its share while the best solution is from a peer`() {
        val turns = turnsOf(leading(advance = null), count = 40, improvedBy = 0)

        val own = turns.filter { it.arm == 1 }
        val share = CONTINUED_SEARCH_SHARE * turns.sumOf { it.sliceWork }
        assertTrue(own.sumOf { it.sliceWork } <= share + own.maxOf { it.sliceWork })
    }

    @Test
    fun `what a leading arm spent beforehand should count against its share`() {
        val advance = SearchAdvance(nanos = 0L, work = 1_000L, TestTimeSource().markNow())

        assertTrue(turnsOf(leading(advance), count = 5).all { it.arm == 0 })
    }

    @Test
    fun `a leading arm ahead of its share should run once its peers are over`() {
        val advance = SearchAdvance(nanos = 0L, work = 1_000L, TestTimeSource().markNow())
        retired[0] = true

        assertEquals(1, turnsOf(leading(advance), count = 1).single().arm)
    }

    private fun leading(advance: SearchAdvance?): SchedulingRoster {
        val arm = SchedulingArm(ArmFamily.Backtrack, emptySet(), leads = true, advance = advance)
        return SchedulingRoster(listOf(complete, arm), snapshots, busy, retired)
    }

    // The turns of a scheduler that prefers the second arm, each of which spends its whole slice.
    private fun turnsOf(roster: SchedulingRoster, count: Int, improvedBy: Int? = null): List<PortfolioClaim> {
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 1))
        if (improvedBy != null) {
            scheduler.endFeasibilityCoverage()
            scheduler.incumbentImproved(improvedBy)
        }
        return List(count) {
            checkNotNull(scheduler.claim(0)).also { claim ->
                scheduler.settle(claim, null, newSearch = claim.initialProbe, work = claim.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(claim, 0L)
            }
        }
    }

    @Test
    fun `pending preparation should resume after the last sibling probe`() {
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 0))
        repeat(3) {
            val claim = checkNotNull(scheduler.claim(0))
            scheduler.settle(claim, null, newSearch = claim.initialProbe, work = 10L, failed = false,
                initializationCancelled = false)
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
        val failed = checkNotNull(scheduler.claim(0) { it == 0 })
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

        val fastStart = checkNotNull(scheduler.claim(0, cap))
        assertEquals(0, fastStart.arm)
        assertEquals(100L, fastStart.sliceWork)
        scheduler.settle(fastStart, null, newSearch = false, work = 100L, failed = false,
            initializationCancelled = false)
        scheduler.finish(fastStart, 0)

        val sibling = checkNotNull(scheduler.claim(0, cap))
        assertEquals(1, sibling.arm)
    }

    @Test
    fun `whole run shares should survive improvement while pre incumbent shares stop at first incumbent`() {
        val arms = List(3) { SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true) }
        val localRoster = SchedulingRoster(
            arms,
            Array(3) { ArmSnapshot(hasResumableSearch = true) },
            BooleanArray(3),
            BooleanArray(3),
        )
        val sharedSettings = SchedulerSettings(
            limits,
            TestTimeSource(),
            lanes = 1,
            workScheduled = true,
            minShares = doubleArrayOf(0.5, 0.0, 0.0),
            preIncumbentShares = doubleArrayOf(0.0, 0.4, 0.0),
        )
        val scheduler = PortfolioScheduler(localRoster, sharedSettings, fixedBandit(3, 2))
        repeat(5) {
            val probe = checkNotNull(scheduler.claim(0))
            scheduler.settle(probe, null, newSearch = probe.initialProbe, work = 10L, failed = false,
                initializationCancelled = false)
            scheduler.finish(probe, 0)
        }

        val wholeRunBefore = checkNotNull(scheduler.claim(0))
        assertEquals(0, wholeRunBefore.arm)
        scheduler.settle(wholeRunBefore, null, newSearch = false, work = 20L, failed = false,
            initializationCancelled = false)
        scheduler.finish(wholeRunBefore, 0)
        val preOwed = checkNotNull(scheduler.claim(0))
        assertEquals(1, preOwed.arm)
        scheduler.settle(preOwed, null, newSearch = false, work = 10L, failed = false,
            initializationCancelled = false)
        scheduler.finish(preOwed, 0)

        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        val banditFirst = checkNotNull(scheduler.claim(0))
        assertEquals(2, banditFirst.arm)
        scheduler.settle(banditFirst, null, newSearch = false, work = 40L, failed = false,
            initializationCancelled = false)
        scheduler.finish(banditFirst, 0)
        val wholeRunAfter = checkNotNull(scheduler.claim(0))
        assertEquals(0, wholeRunAfter.arm)
        scheduler.settle(wholeRunAfter, null, newSearch = false, work = 40L, failed = false,
            initializationCancelled = false)
        scheduler.finish(wholeRunAfter, 0)
        val preDropped = checkNotNull(scheduler.claim(0))
        assertEquals(2, preDropped.arm)
    }

    @Test
    fun `parallel numerical branch choice should queue continuation for the LP arm`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet()),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
        )
        val snap = Array(3) { ArmSnapshot(hasResumableSearch = true) }
        val localRoster = SchedulingRoster(arms, snap, BooleanArray(3), BooleanArray(3))
        val parallel = SchedulerSettings(limits, TestTimeSource(), lanes = 2, workScheduled = false)
        val scheduler = PortfolioScheduler(localRoster, parallel, fixedBandit(3, 1))
        val lpCommitted = LpStatsSink().also { it.observeCheckedVariableCommit() }.snapshot()
        repeat(3) {
            val claim = checkNotNull(scheduler.claim(0))
            val stats = if (claim.arm == 0) SolveStats(lp = lpCommitted) else null
            scheduler.settle(claim, stats, newSearch = true, work = 10L, failed = false,
                initializationCancelled = false)
            scheduler.finish(claim, 1L)
        }

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(0, next.arm)
    }

    @Test
    fun `parallel funded core continuation should prioritize core coverage workers`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), improvementOnly = true, restartingSearch = true),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), auxiliaryProof = true),
        )
        val snap = Array(3) {
            ArmSnapshot(hasResumableSearch = true, coreContinuationGrants = if (it == 2) 1L else 0L)
        }
        val localRoster = SchedulingRoster(arms, snap, BooleanArray(3), BooleanArray(3))
        val parallel = SchedulerSettings(limits, TestTimeSource(), lanes = 2, workScheduled = false)
        val scheduler = PortfolioScheduler(localRoster, parallel, fixedBandit(3, 1))
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()
        repeat(3) {
            val claim = checkNotNull(scheduler.claim(0))
            scheduler.settle(claim, null, newSearch = true, work = 10L, failed = false,
                initializationCancelled = false)
            scheduler.finish(claim, 1L)
        }

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(0, next.arm)
    }

    @Test
    fun `parallel slice ladder should grow at the same per-round pace as a single lane`() {
        val growthLimits = SliceLimits(10, 1_000, 10, 1_000, 2.0)
        fun createScheduler(lanes: Int): PortfolioScheduler {
            val arms = List(6) { SchedulingArm(ArmFamily.Backtrack, emptySet()) }
            val snap = Array(6) { ArmSnapshot(hasResumableSearch = true) }
            val localRoster = SchedulingRoster(arms, snap, BooleanArray(6), BooleanArray(6))
            val config = SchedulerSettings(growthLimits, TestTimeSource(), lanes = lanes, workScheduled = true)
            return PortfolioScheduler(localRoster, config, fixedBandit(6, 0))
        }
        fun runSegments(scheduler: PortfolioScheduler, count: Int) {
            repeat(count) {
                val claim = checkNotNull(scheduler.claim(0))
                scheduler.settle(claim, null, newSearch = false, work = claim.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(claim, 0)
            }
        }
        val single = createScheduler(lanes = 1)
        val parallel = createScheduler(lanes = 4)
        // Complete initial probes on parallel (6 arms) and fast start + first cold wakeup on single (3 probes).
        runSegments(single, 3)
        runSegments(parallel, 6)

        val initialParallel = checkNotNull(parallel.claim(0))
        parallel.settle(initialParallel, null, newSearch = false, work = initialParallel.sliceWork, failed = false,
            initializationCancelled = false)
        parallel.finish(initialParallel, 0)
        // Before a full 4-lane round completes, the slice allowance stays un-grown.
        val midRound = checkNotNull(parallel.claim(0))
        assertEquals(initialParallel.sliceWork, midRound.sliceWork)
        parallel.settle(midRound, null, newSearch = false, work = midRound.sliceWork, failed = false,
            initializationCancelled = false)
        parallel.finish(midRound, 0)
        // Finish the remaining two segments of the first 4-lane round, and one single-lane ordinary round plus
        // the next staggered cold probe.
        runSegments(parallel, 2)
        runSegments(single, 2)

        val parallelNextRound = checkNotNull(parallel.claim(0))
        val singleNextRound = checkNotNull(single.claim(0))
        assertTrue(parallelNextRound.sliceWork > initialParallel.sliceWork)
        assertEquals(singleNextRound.sliceWork, parallelNextRound.sliceWork)
    }

    @Test
    fun `initial probes should use shorter limits than post probe turns`() {
        val compact = SliceLimits(
            baseMillis = 2_000,
            maxMillis = 60_000,
            baseWork = 5_000,
            maxWork = 150_000,
            growth = 1.5,
            probeMillis = 300,
            probeWork = 1_250,
        )
        val compactSettings = SchedulerSettings(compact, TestTimeSource(), lanes = 1, workScheduled = false)
        val scheduler = PortfolioScheduler(roster, compactSettings, fixedBandit(2, 0))

        val probes = listOf(0, 0, 1).map { seat ->
            val probe = checkNotNull(scheduler.claim(0))
            assertEquals(seat, probe.arm)
            assertTrue(probe.probing)
            scheduler.settle(probe, null, newSearch = probe.initialProbe, work = probe.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(probe, 1L)
            probe
        }

        val postProbe = checkNotNull(scheduler.claim(0))
        assertFalse(postProbe.probing)
        assertTrue(probes.all { it.sliceWork < postProbe.sliceWork })
        assertTrue(probes.all { it.sliceMillis < postProbe.sliceMillis })
    }

    @Test
    fun `early core trial should enter after complete arms finish compact probe coverage`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet()),
            SchedulingArm(ArmFamily.LocalSearch, emptySet(), acceptsInstructionBudget = true),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), auxiliaryProof = true, earlyCoreTrial = true),
        )
        val snap = Array(3) { ArmSnapshot(hasResumableSearch = true) }
        val localRoster = SchedulingRoster(arms, snap, BooleanArray(3), BooleanArray(3))
        val compact = SliceLimits(2_000, 60_000, 5_000, 150_000, 1.5, probeMillis = 300, probeWork = 1_250)
        val config = SchedulerSettings(compact, TestTimeSource(), lanes = 1, workScheduled = true)
        val scheduler = PortfolioScheduler(localRoster, config, fixedBandit(3, 0))

        val first = checkNotNull(scheduler.claim(0))
        assertEquals(0, first.arm)
        scheduler.settle(first, null, newSearch = true, work = first.sliceWork, failed = false,
            initializationCancelled = false)
        scheduler.finish(first, 0L)

        val next = checkNotNull(scheduler.claim(0))
        assertEquals(2, next.arm)
    }

    @Test
    fun `declined lp default arm with zero solves and blocks should retire after probing`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val snap = Array(2) { ArmSnapshot(hasResumableSearch = false) }
        val localRoster = SchedulingRoster(arms, snap, BooleanArray(2), BooleanArray(2))
        val scheduler = PortfolioScheduler(localRoster, settings, fixedBandit(2, 0))
        val declinedLp = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeNodePass()
        }.snapshot()

        val claim = checkNotNull(scheduler.claim(0))
        assertEquals(0, claim.arm)
        val settlement = scheduler.settle(
            claim,
            SolveStats(lp = declinedLp),
            newSearch = true,
            work = 10L,
            failed = false,
            initializationCancelled = false,
        )

        assertEquals(0, settlement.retirement?.arm)
    }

    @Test
    fun `lp default arm should stay active when LPs solve or blocks admit or no complete peer exists`() {
        val solvedLp = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeNodePass()
            it.observeSolve()
        }.snapshot()
        val admittedBlocksLp = LpStatsSink().also {
            it.observeComponentAdmission("ADMITTED", 2, 1024L)
            it.observeNodePass()
        }.snapshot()
        val declinedLp = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeNodePass()
        }.snapshot()
        val cases = listOf(
            Triple(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                ),
                doubleArrayOf(),
                solvedLp,
            ),
            Triple(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                ),
                doubleArrayOf(),
                admittedBlocksLp,
            ),
            Triple(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                ),
                doubleArrayOf(),
                declinedLp,
            ),
            Triple(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                ),
                doubleArrayOf(0.5, 0.0),
                declinedLp,
            ),
        )
        for ((arms, shares, lpStats) in cases) {
            val snap = Array(arms.size) { ArmSnapshot(hasResumableSearch = false) }
            val localRoster = SchedulingRoster(arms, snap, BooleanArray(arms.size), BooleanArray(arms.size))
            val localSettings = SchedulerSettings(
                limits, TestTimeSource(), lanes = 1, workScheduled = true, minShares = shares,
            )
            val scheduler = PortfolioScheduler(localRoster, localSettings, fixedBandit(arms.size, 0))

            val claim = checkNotNull(scheduler.claim(0))
            val settlement = scheduler.settle(
                claim,
                SolveStats(lp = lpStats),
                newSearch = true,
                work = 10L,
                failed = false,
                initializationCancelled = false,
            )

            assertNull(settlement.retirement)
        }
    }

    @Test
    fun `lp default arm with root bound should wait for post root declined segments before retiring`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val snap = Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val localRoster = SchedulingRoster(arms, snap, BooleanArray(2), BooleanArray(2))
        val scheduler = PortfolioScheduler(localRoster, settings, fixedBandit(2, 0))
        val postRootDeclined = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeRootBound(0, 10.0)
            it.observeNodePass()
        }.snapshot()

        repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { turn ->
            val claim = checkNotNull(scheduler.claim(0) { it == 0 })
            val settlement = scheduler.settle(
                claim,
                SolveStats(lp = postRootDeclined),
                newSearch = turn == 0,
                work = 10L,
                failed = false,
                initializationCancelled = false,
            )
            scheduler.finish(claim, 0L)
            assertNull(settlement.retirement)
        }

        val finalClaim = checkNotNull(scheduler.claim(0) { it == 0 })
        val finalSettlement = scheduler.settle(
            finalClaim,
            SolveStats(lp = postRootDeclined),
            newSearch = false,
            work = 10L,
            failed = false,
            initializationCancelled = false,
        )

        assertEquals(0, finalSettlement.retirement?.arm)
    }

    @Test
    fun `auxiliary core guided arm should wake ahead of improvement only heuristics once primary probes finish`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            SchedulingArm(ArmFamily.Lns, COUNTED_SIGNALS, improvementOnly = true),
            SchedulingArm(
                ArmFamily.Backtrack,
                emptySet(),
                auxiliaryProof = true,
                retainInitialProofCoverage = true,
                improvementOnly = true,
            ),
        )
        val snap = Array(4) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val localRoster = SchedulingRoster(arms, snap, BooleanArray(4), BooleanArray(4))
        val scheduler = PortfolioScheduler(localRoster, settings, fixedBandit(4, 0))
        repeat(FAST_START_COMPLETE_PROBES) { turn ->
            val bt = checkNotNull(scheduler.claim(0) { it == 0 })
            scheduler.settle(bt, null, newSearch = turn == 0, work = bt.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(bt, 0L)
        }
        val ls = checkNotNull(scheduler.claim(0) { it == 1 })
        scheduler.settle(ls, null, newSearch = true, work = ls.sliceWork, failed = false,
            initializationCancelled = false)
        scheduler.finish(ls, 0L)
        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved(1)
        scheduler.startImprovementPhase()

        // Immediately after primary arms finish probing and an incumbent arrives, bt/core-guided (arm 3) should
        // wake without waiting behind alns (arm 2) or staggered warm cooldown turns.
        val next = checkNotNull(scheduler.claim(0))

        assertEquals(3, next.arm)
    }
}
