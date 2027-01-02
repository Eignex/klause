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

    @Test
    fun `clausal learning peers should take shorter ladder slices while other peers keep full slices`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.ClausalBalanced),
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.ConflictDriven),
        )
        val retired = BooleanArray(arms.size)
        val standby = booleanArrayOf(false, true, false, false)
        val roster = SchedulingRoster(
            arms, Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(arms.size), retired,
        )
        val ladder = SliceLadder(roster, SchedulerSettings(defaultLimits, TestTimeSource(), 1, false)) { standby[it] }
        assertEquals(defaultLimits.baseWork, ladder.workAllowance(0, base = true, false, false, 2_000L))
        assertEquals(defaultLimits.baseWork, ladder.workAllowance(3, base = true, false, false, 2_000L))

        standby[1] = false
        val expectedPeerBase = (defaultLimits.baseWork * CLAUSAL_PEER_SLICE_WORK_SHARE).toLong()
        assertEquals(expectedPeerBase, ladder.workAllowance(0, base = true, false, false, 2_000L))
        assertEquals(expectedPeerBase, ladder.workAllowance(1, base = true, false, false, 2_000L))
        assertEquals(defaultLimits.baseWork, ladder.workAllowance(2, base = true, false, false, 2_000L))
        assertEquals(defaultLimits.baseWork, ladder.workAllowance(3, base = true, false, false, 2_000L))

        retired[1] = true
        assertEquals(defaultLimits.baseWork, ladder.workAllowance(0, base = true, false, false, 2_000L))
    }
}
