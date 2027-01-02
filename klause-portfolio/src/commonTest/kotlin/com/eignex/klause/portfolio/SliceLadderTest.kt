package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioProgress
import com.eignex.klause.stats.PortfolioPhase
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class SliceLadderTest {
    private val defaultLimits = SliceLimits(
        baseMillis = 2_000, maxMillis = 60_000, baseWork = 5_000, maxWork = DEFAULT_MAX_SLICE_WORK,
        growth = 1.5, probeMillis = 300, probeWork = 5_000,
    )

    private fun allowanceFor(
        backtrackArm: BacktrackArm? = BacktrackArm.SatOptimized,
        backend: String? = null,
        lpProductive: Boolean = false,
        advances: Int = 10,
        timeMillis: Long = 6_000L,
    ): Long {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = backtrackArm),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val roster = SchedulingRoster(
            arms, Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(2), BooleanArray(2),
        )
        val ladder = SliceLadder(roster, SchedulerSettings(defaultLimits, TestTimeSource(), 1, false))
        val progress = PortfolioProgress(
            arm = 0, phase = PortfolioPhase.FEASIBILITY, work = 5_000L,
            nanos = 5.milliseconds.inWholeNanoseconds, checks = 0L,
            acceptedIncumbent = false, failed = false, credit = emptyMap(), ordinaryReward = 0.0,
        )
        repeat(TIMED_BACKTRACK_SCALE_MIN_SEGMENTS) {
            ladder.observe(progress, violation = null, backend = backend, lpProductive = lpProductive)
        }
        repeat(advances) { ladder.advance() }
        return ladder.workAllowance(0, base = false, continuingCore = false, funded = false, timeMillis = timeMillis)
    }

    @Test
    fun `unproved lp arm should stay capped at max slice work while proved lp can scale`() {
        assertEquals(DEFAULT_MAX_SLICE_WORK, allowanceFor(BacktrackArm.LpDefault, "backtrack", lpProductive = false))
        assertTrue(allowanceFor(BacktrackArm.LpDefault, "backtrack", lpProductive = true) > DEFAULT_MAX_SLICE_WORK)
    }

    @Test
    fun `spatial bnb arm should stay capped at max slice work even after maturing`() {
        for (backend in listOf("bt/spatial-bnb", "spatial-bnb")) {
            assertEquals(DEFAULT_MAX_SLICE_WORK, allowanceFor(null, backend, lpProductive = true), "backend=$backend")
        }
    }

    @Test
    fun `complete arm should follow ordinary ladder early and cap at max timed backtrack work when mature`() {
        assertTrue(allowanceFor(advances = 2) < DEFAULT_MAX_SLICE_WORK)
        assertEquals(MAX_TIMED_BACKTRACK_WORK, allowanceFor(advances = 10, timeMillis = 60_000L))
    }

    private fun backtrackArm(kind: BacktrackArm) =
        SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = kind)

    private fun peerAllowance(
        arms: List<SchedulingArm>,
        arm: Int = 0,
        retired: BooleanArray = BooleanArray(arms.size),
        standby: BooleanArray = BooleanArray(arms.size),
    ): Long {
        val roster = SchedulingRoster(
            arms, Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(arms.size), retired,
        )
        val ladder = SliceLadder(roster, SchedulerSettings(defaultLimits, TestTimeSource(), 1, false)) { standby[it] }
        return ladder.workAllowance(arm, base = true, continuingCore = false, funded = false, timeMillis = 2_000L)
    }

    @Test
    fun `active clausal learning peers should receive shorter slices than a lone arm`() {
        val pairs = listOf(
            BacktrackArm.SatOptimized to BacktrackArm.ClausalBalanced,
            BacktrackArm.ClausalBalanced to BacktrackArm.SatOptimized,
        )
        for ((subject, peer) in pairs) {
            val lone = peerAllowance(listOf(backtrackArm(subject)))
            val paired = peerAllowance(listOf(backtrackArm(subject), backtrackArm(peer)))
            assertTrue(paired < lone, "subject=$subject peer=$peer")
        }
    }

    @Test
    fun `non clausal peers should keep full slices alongside active clausal peers`() {
        for (other in listOf(BacktrackArm.LpDefault, BacktrackArm.ConflictDriven)) {
            val lone = peerAllowance(listOf(backtrackArm(other)))
            val alongside = peerAllowance(
                listOf(
                    backtrackArm(BacktrackArm.SatOptimized),
                    backtrackArm(BacktrackArm.ClausalBalanced),
                    backtrackArm(other),
                ),
                arm = 2,
            )
            assertEquals(lone, alongside, "other=$other")
        }
    }

    @Test
    fun `inactive standby and retired clausal peers should not shorten slices`() {
        val arms = listOf(backtrackArm(BacktrackArm.SatOptimized), backtrackArm(BacktrackArm.ClausalBalanced))
        val lone = peerAllowance(arms.take(1))
        val cases = listOf(
            "standby" to (booleanArrayOf(false, false) to booleanArrayOf(false, true)),
            "retired" to (booleanArrayOf(false, true) to booleanArrayOf(false, false)),
        )
        for ((label, state) in cases) {
            val (retired, standby) = state
            assertEquals(lone, peerAllowance(arms, retired = retired, standby = standby), "state=$label")
        }
    }
}
