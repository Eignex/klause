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

    @Test
    fun `unproved lp arm should stay capped at max slice work while proved lp can scale`() {
        for (lpProductive in listOf(false, true)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.LpDefault),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            )
            val roster = SchedulingRoster(
                arms,
                Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(arms.size),
                BooleanArray(arms.size),
            )
            val ladder = SliceLadder(
                roster,
                SchedulerSettings(defaultLimits, TestTimeSource(), lanes = 1, workScheduled = false),
            )
            repeat(TIMED_BACKTRACK_SCALE_MIN_SEGMENTS) {
                ladder.observe(
                    PortfolioProgress(
                        arm = 0,
                        phase = PortfolioPhase.FEASIBILITY,
                        work = 5_000L,
                        nanos = 5.milliseconds.inWholeNanoseconds,
                        checks = 0L,
                        acceptedIncumbent = false,
                        failed = false,
                        credit = emptyMap(),
                        ordinaryReward = 0.0,
                    ),
                    violation = null,
                    backend = "backtrack",
                    lpProductive = lpProductive,
                )
            }
            repeat(10) { ladder.advance() }

            val allowance = ladder.workAllowance(
                0,
                base = false,
                continuingCore = false,
                funded = false,
                timeMillis = 6_000L,
            )

            if (lpProductive) {
                assertTrue(allowance > DEFAULT_MAX_SLICE_WORK, "proved LP allowance=$allowance")
            } else {
                assertEquals(DEFAULT_MAX_SLICE_WORK, allowance)
            }
        }
    }

    @Test
    fun `spatial bnb arm should stay capped at max slice work even after maturing`() {
        for (backend in listOf("bt/spatial-bnb", "spatial-bnb")) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            )
            val roster = SchedulingRoster(
                arms,
                Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(arms.size),
                BooleanArray(arms.size),
            )
            val ladder = SliceLadder(
                roster,
                SchedulerSettings(defaultLimits, TestTimeSource(), lanes = 1, workScheduled = false),
            )
            repeat(TIMED_BACKTRACK_SCALE_MIN_SEGMENTS) {
                ladder.observe(
                    PortfolioProgress(
                        arm = 0,
                        phase = PortfolioPhase.FEASIBILITY,
                        work = 5_000L,
                        nanos = 5.milliseconds.inWholeNanoseconds,
                        checks = 0L,
                        acceptedIncumbent = false,
                        failed = false,
                        credit = emptyMap(),
                        ordinaryReward = 0.0,
                    ),
                    violation = null,
                    backend = backend,
                    lpProductive = true,
                )
            }
            repeat(10) { ladder.advance() }

            val allowance = ladder.workAllowance(
                0,
                base = false,
                continuingCore = false,
                funded = false,
                timeMillis = 6_000L,
            )

            assertEquals(DEFAULT_MAX_SLICE_WORK, allowance, "backend=$backend")
        }
    }

    @Test
    fun `complete arm below minimum observed segments should not scale past max slice work`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val roster = SchedulingRoster(
            arms,
            Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(arms.size),
            BooleanArray(arms.size),
        )
        val ladder = SliceLadder(
            roster,
            SchedulerSettings(defaultLimits, TestTimeSource(), lanes = 1, workScheduled = false),
        )
        ladder.observe(
            PortfolioProgress(
                arm = 0,
                phase = PortfolioPhase.FEASIBILITY,
                work = 5_000L,
                nanos = 5.milliseconds.inWholeNanoseconds,
                checks = 0L,
                acceptedIncumbent = false,
                failed = false,
                credit = emptyMap(),
                ordinaryReward = 0.0,
            ),
            violation = null,
        )
        repeat(10) { ladder.advance() }

        val allowance = ladder.workAllowance(
            0,
            base = false,
            continuingCore = false,
            funded = false,
            timeMillis = 6_000L,
        )

        assertEquals(DEFAULT_MAX_SLICE_WORK, allowance)
    }

    @Test
    fun `complete arm before ladder reaches max slice work should follow ordinary ladder`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val roster = SchedulingRoster(
            arms,
            Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(arms.size),
            BooleanArray(arms.size),
        )
        val ladder = SliceLadder(
            roster,
            SchedulerSettings(defaultLimits, TestTimeSource(), lanes = 1, workScheduled = false),
        )
        repeat(TIMED_BACKTRACK_SCALE_MIN_SEGMENTS) {
            ladder.observe(
                PortfolioProgress(
                    arm = 0,
                    phase = PortfolioPhase.FEASIBILITY,
                    work = 5_000L,
                    nanos = 5.milliseconds.inWholeNanoseconds,
                    checks = 0L,
                    acceptedIncumbent = false,
                    failed = false,
                    credit = emptyMap(),
                    ordinaryReward = 0.0,
                ),
                violation = null,
            )
        }
        repeat(2) { ladder.advance() }

        val allowance = ladder.workAllowance(
            0,
            base = false,
            continuingCore = false,
            funded = false,
            timeMillis = 6_000L,
        )

        assertTrue(allowance < DEFAULT_MAX_SLICE_WORK, "early ladder allowance=$allowance")
    }

    @Test
    fun `mature complete arm scaling should cap at max timed backtrack work`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val roster = SchedulingRoster(
            arms,
            Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(arms.size),
            BooleanArray(arms.size),
        )
        val ladder = SliceLadder(
            roster,
            SchedulerSettings(defaultLimits, TestTimeSource(), lanes = 1, workScheduled = false),
        )
        repeat(TIMED_BACKTRACK_SCALE_MIN_SEGMENTS) {
            ladder.observe(
                PortfolioProgress(
                    arm = 0,
                    phase = PortfolioPhase.FEASIBILITY,
                    work = 5_000L,
                    nanos = 5.milliseconds.inWholeNanoseconds,
                    checks = 0L,
                    acceptedIncumbent = false,
                    failed = false,
                    credit = emptyMap(),
                    ordinaryReward = 0.0,
                ),
                violation = null,
            )
        }
        repeat(10) { ladder.advance() }

        val allowance = ladder.workAllowance(
            0,
            base = false,
            continuingCore = false,
            funded = false,
            timeMillis = 60_000L,
        )

        assertEquals(MAX_TIMED_BACKTRACK_WORK, allowance)
    }
}
