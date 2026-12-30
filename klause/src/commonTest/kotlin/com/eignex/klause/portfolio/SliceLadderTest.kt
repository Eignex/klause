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
        baseMillis = 2_000,
        maxMillis = 60_000,
        baseWork = 5_000,
        maxWork = DEFAULT_MAX_SLICE_WORK,
        growth = 1.5,
        probeMillis = 300,
        probeWork = 5_000,
    )

    private fun matureLadder(
        arms: List<SchedulingArm>,
        observeArm: Int,
        backend: String? = null,
        lpProductive: Boolean = false,
        segments: Int = TIMED_BACKTRACK_SCALE_MIN_SEGMENTS,
        advances: Int = 10,
    ): SliceLadder {
        val roster = SchedulingRoster(
            arms,
            Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(arms.size),
            BooleanArray(arms.size),
        )
        val settings = SchedulerSettings(defaultLimits, TestTimeSource(), lanes = 1, workScheduled = false)
        val ladder = SliceLadder(roster, settings)
        repeat(segments) {
            ladder.observe(
                PortfolioProgress(
                    arm = observeArm,
                    phase = PortfolioPhase.FEASIBILITY,
                    work = 5_000L,
                    nanos = 5.milliseconds.inWholeNanoseconds,
                    verificationWork = 0L,
                    improved = false,
                    failed = false,
                    credit = emptyMap(),
                    ordinaryReward = 0.0,
                ),
                violation = null,
                backend = backend,
                lpProductive = lpProductive,
            )
        }
        repeat(advances) { ladder.advance() }
        return ladder
    }

    @Test
    fun `unproved lp and spatial bnb arms should stay capped at max slice work while proved lp can scale`() {
        val lpArm = SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.LpDefault)
        val spatialArm = SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS)
        val lsArm = SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS)

        val unprovedLp = matureLadder(listOf(lpArm, lsArm), observeArm = 0, backend = "backtrack", lpProductive = false)
        val provedLp = matureLadder(listOf(lpArm, lsArm), observeArm = 0, backend = "backtrack", lpProductive = true)
        val spatial = matureLadder(listOf(spatialArm, lsArm), observeArm = 0, backend = "bt/spatial-bnb",
            lpProductive = true)
        val spatialShort = matureLadder(listOf(spatialArm, lsArm), observeArm = 0, backend = "spatial-bnb",
            lpProductive = true)

        assertEquals(DEFAULT_MAX_SLICE_WORK, unprovedLp.workAllowance(0, base = false, continuingCore = false,
            funded = false, timeMillis = 6_000L))
        assertEquals(DEFAULT_MAX_SLICE_WORK, spatial.workAllowance(0, base = false, continuingCore = false,
            funded = false, timeMillis = 6_000L))
        assertEquals(DEFAULT_MAX_SLICE_WORK, spatialShort.workAllowance(0, base = false, continuingCore = false,
            funded = false, timeMillis = 6_000L))
        assertTrue(provedLp.workAllowance(0, base = false, continuingCore = false, funded = false,
            timeMillis = 6_000L) > DEFAULT_MAX_SLICE_WORK)
    }

    @Test
    fun `early phase complete arms should follow ordinary ladder before maturing to bounded scaled ceiling`() {
        val cpArm = SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized)
        val lsArm = SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS)

        val earlyLadder = matureLadder(listOf(cpArm, lsArm), observeArm = 0, segments = 1, advances = 10)
        val lowWorkLadder = matureLadder(listOf(cpArm, lsArm), observeArm = 0,
            segments = TIMED_BACKTRACK_SCALE_MIN_SEGMENTS, advances = 2)
        val mature = matureLadder(listOf(cpArm, lsArm), observeArm = 0,
            segments = TIMED_BACKTRACK_SCALE_MIN_SEGMENTS, advances = 10)

        assertEquals(DEFAULT_MAX_SLICE_WORK, earlyLadder.workAllowance(0, base = false, continuingCore = false,
            funded = false, timeMillis = 6_000L))
        assertTrue(lowWorkLadder.workAllowance(0, base = false, continuingCore = false, funded = false,
            timeMillis = 6_000L) < DEFAULT_MAX_SLICE_WORK)
        assertEquals(MAX_TIMED_BACKTRACK_WORK, mature.workAllowance(0, base = false, continuingCore = false,
            funded = false, timeMillis = 60_000L))
    }
}
