package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolveQuality
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RefactorPolicyTest {
    @Test
    fun `cumulative solve work should request a rebuild after the adaptive minimum`() {
        val policy = RefactorPolicy(RefactorPolicyConfig(syntheticWorkEnabled = true))
        policy.recordFactorization(factorNnz = 100, buildWork = 100L, pivotSpread = 0.5)
        repeat(8) {
            policy.recordBasisSolve(20L)
            policy.recordAcceptedUpdate(1L)
        }

        assertEquals(EngineRefactorTrigger.SYNTHETIC_WORK, policy.chooseAtSafePoint(8, 100))
    }

    @Test
    fun `unchanged solve costs should not request a rebuild by default`() {
        val policy = RefactorPolicy()
        policy.recordFactorization(factorNnz = 100, buildWork = 100L, pivotSpread = 0.5)
        repeat(8) {
            policy.recordBasisSolve(20L)
            policy.recordAcceptedUpdate(1L)
        }

        assertNull(policy.chooseAtSafePoint(8, 100))
    }

    @Test
    fun `sampled residual should trigger once until the basis generation advances`() {
        val policy = RefactorPolicy()
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        repeat(8) { policy.recordBasisSolve(10L) }
        val bad = BasisSolveQuality(1e-4, 1e-4)

        assertFalse(policy.shouldSample(cancelled = false, updateCount = 0))
        assertNull(policy.chooseAtSafePoint(0, 20, quality = bad))

        policy.recordAcceptedUpdate(10L)
        assertTrue(policy.shouldSample(cancelled = false, updateCount = 1))
        assertFalse(policy.shouldSample(cancelled = true, updateCount = 1))
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = bad))
        assertNull(policy.chooseAtSafePoint(1, 20, quality = bad))

        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(2, 20, quality = bad))
    }

    @Test
    fun `adaptive triggers should require eight updates and use fresh factor fill`() {
        val policy = RefactorPolicy()
        policy.recordFactorization(factorNnz = 100, buildWork = 10_000L, pivotSpread = 0.25)
        repeat(7) { policy.recordAcceptedUpdate(1L) }

        assertNull(policy.chooseAtSafePoint(7, factorNnz = 1_000))
        policy.recordAcceptedUpdate(1L)

        assertEquals(EngineRefactorTrigger.FILL_GROWTH, policy.chooseAtSafePoint(8, factorNnz = 501))
    }

    @Test
    fun `unknown and saturated work should not create a synthetic trigger`() {
        val unknown = RefactorPolicy(RefactorPolicyConfig(syntheticWorkEnabled = true))
        unknown.recordFactorization(factorNnz = 10, buildWork = null, pivotSpread = Double.NaN)
        repeat(8) {
            unknown.recordBasisSolve(null, boundUpdateFtran = true)
            unknown.recordAcceptedUpdate(null)
        }

        assertNull(unknown.chooseAtSafePoint(8, 10))

        val saturated = RefactorPolicy(RefactorPolicyConfig(syntheticWorkEnabled = true))
        saturated.recordFactorization(factorNnz = 10, buildWork = 100L, pivotSpread = 1.0)
        repeat(8) { saturated.recordAcceptedUpdate(0L) }
        saturated.recordBasisSolve(Long.MAX_VALUE)

        assertNull(saturated.chooseAtSafePoint(8, 10))
    }

    @Test
    fun `aggregate overflow should disable adaptive work triggers`() {
        val policy = RefactorPolicy(RefactorPolicyConfig(syntheticWorkEnabled = true))
        policy.recordFactorization(factorNnz = 10, buildWork = 100L, pivotSpread = 1.0)
        repeat(8) { policy.recordAcceptedUpdate(0L) }
        policy.recordBasisSolve(Long.MAX_VALUE - 10L)
        policy.recordBasisSolve(20L)

        assertNull(policy.chooseAtSafePoint(8, 10))
    }

    @Test
    fun `backend advice should precede hard cap and numerical policy triggers`() {
        val cap = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit
        val policy = RefactorPolicy()
        policy.recordFactorization(factorNnz = 1, buildWork = 1L, pivotSpread = 1.0)
        repeat(cap) { policy.recordAcceptedUpdate(1L) }

        assertEquals(
            EngineRefactorTrigger.BACKEND_SINGULAR,
            policy.chooseAtSafePoint(cap, 10, backendRequested = true, backendSingular = true),
        )
        assertEquals(
            EngineRefactorTrigger.BACKEND_SINGULAR,
            policy.chooseAtSafePoint(cap, 10, backendRequested = true, backendSingular = true),
        )
    }

    @Test
    fun `a continuous chain of updates should rebuild within a single wide solve`() {
        val policy = RefactorPolicy()
        policy.startSolve(rows = 300, columns = 812)
        val limit = SINGLE_SOLVE_REFACTOR_UPDATES
        policy.recordFactorization(factorNnz = 200, buildWork = 10_000L, pivotSpread = 0.5)
        repeat(limit - 1) { policy.recordAcceptedUpdate(10L) }

        assertNull(policy.chooseAtSafePoint(limit - 1, factorNnz = 400))
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.HARD_UPDATE_CAP, policy.chooseAtSafePoint(limit, factorNnz = 400))
    }

    @Test
    fun `a tall solve should count only its own pivots toward a basis worth of updates`() {
        val policy = RefactorPolicy()
        policy.startSolve(rows = 96, columns = 48)
        policy.recordFactorization(factorNnz = 100, buildWork = 500L, pivotSpread = 0.5)
        repeat(32) { policy.recordAcceptedUpdate(10L) }
        policy.startSolve(rows = 96, columns = 48)
        repeat(95) { policy.recordAcceptedUpdate(10L) }

        assertNull(policy.chooseAtSafePoint(127, factorNnz = 180))
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.SYNTHETIC_WORK, policy.chooseAtSafePoint(128, factorNnz = 180))
    }

    @Test
    fun `a sustained tall solve should wait until measured work covers the latest rebuild`() {
        val policy = RefactorPolicy()
        policy.startSolve(rows = 96, columns = 40)
        policy.recordFactorization(factorNnz = 100, buildWork = 500L, pivotSpread = 0.5)
        repeat(100) { policy.recordAcceptedUpdate(10L) }
        policy.recordFactorization(factorNnz = 120, buildWork = 800L, pivotSpread = 0.5)
        repeat(79) { policy.recordAcceptedUpdate(10L) }

        assertNull(policy.chooseAtSafePoint(79, factorNnz = 180))
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.SYNTHETIC_WORK, policy.chooseAtSafePoint(80, factorNnz = 180))
    }

    @Test
    fun `a high column ratio with few nonbasic columns should keep the full interval`() {
        val policy = RefactorPolicy()
        policy.startSolve(rows = 100, columns = 611)
        policy.recordFactorization(factorNnz = 200, buildWork = 10_000L, pivotSpread = 0.5)
        repeat(SINGLE_SOLVE_REFACTOR_UPDATES) { policy.recordAcceptedUpdate(10L) }

        assertNull(policy.chooseAtSafePoint(SINGLE_SOLVE_REFACTOR_UPDATES, factorNnz = 400))
    }

    @Test
    fun `a carried basis should keep the hard update cap across solves`() {
        val cap = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit
        val policy = RefactorPolicy()
        policy.startSolve(rows = 300, columns = 812)
        policy.recordFactorization(factorNnz = 200, buildWork = 10_000L, pivotSpread = 0.5)
        repeat(cap / 2) { policy.recordAcceptedUpdate(10L) }
        policy.startSolve(rows = 300, columns = 812)
        repeat(cap - cap / 2 - 1) { policy.recordAcceptedUpdate(10L) }

        assertNull(policy.chooseAtSafePoint(cap - 1, factorNnz = 400))
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.HARD_UPDATE_CAP, policy.chooseAtSafePoint(cap, factorNnz = 400))
    }

    @Test
    fun `fresh factorization near residual threshold should back off tolerance and sample interval`() {
        val policy = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        repeat(8) { policy.recordBasisSolve(10L) }
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = near))

        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordBasisSolve(10L)
        assertTrue(policy.shouldSample(cancelled = false, updateCount = 0))
        policy.recordFreshResidual(near)

        assertFalse(policy.shouldSample(cancelled = false, updateCount = 0))
        assertEquals(16, policy.effectiveResidualSampleInterval)
        assertTrue(policy.effectiveResidualTolerance >= 1.2e-7)
        policy.recordAcceptedUpdate(10L)
        repeat(7) { policy.recordBasisSolve(10L) }
        assertFalse(policy.shouldSample(cancelled = false, updateCount = 1))
        repeat(8) { policy.recordBasisSolve(10L) }
        assertTrue(policy.shouldSample(cancelled = false, updateCount = 1))
        assertNull(policy.chooseAtSafePoint(1, 20, quality = near))
    }

    @Test
    fun `consecutive early residual triggers should back off after a clean fresh probe`() {
        val policy = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        repeat(8) { policy.recordBasisSolve(10L) }
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = near))

        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordBasisSolve(10L)
        policy.recordFreshResidual(BasisSolveQuality(1e-12, 1e-12))
        assertEquals(8, policy.effectiveResidualSampleInterval)

        repeat(4) { policy.recordAcceptedUpdate(10L) }
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(4, 20, quality = near))
        assertEquals(16, policy.effectiveResidualSampleInterval)
        assertTrue(policy.effectiveResidualTolerance >= 1.2e-7)

        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertNull(policy.chooseAtSafePoint(1, 20, quality = near))
    }

    @Test
    fun `residual backoff should hold while residuals stay elevated and decay after a clean cap cycle`() {
        val policy = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = near))
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordFreshResidual(near)
        assertEquals(16, policy.effectiveResidualSampleInterval)

        // Elevated samples during a routine cap cycle keep the backed-off level without oscillating.
        val cap = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit
        repeat(cap) { policy.recordAcceptedUpdate(10L) }
        assertEquals(EngineRefactorTrigger.HARD_UPDATE_CAP, policy.chooseAtSafePoint(cap, 20, quality = near))
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        assertEquals(16, policy.effectiveResidualSampleInterval)

        // A clean routine cap cycle restores base sensitivity.
        repeat(cap) { policy.recordAcceptedUpdate(10L) }
        assertEquals(
            EngineRefactorTrigger.HARD_UPDATE_CAP,
            policy.chooseAtSafePoint(cap, 20, quality = BasisSolveQuality(1e-13, 1e-13)),
        )
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        assertEquals(8, policy.effectiveResidualSampleInterval)
        assertEquals(DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE, policy.effectiveResidualTolerance)
    }

    @Test
    fun `severe and nonfinite residuals should still trigger recovery without backing off`() {
        val policy = RefactorPolicy()
        val severe = BasisSolveQuality(1e-4, 1e-4)
        val nonFinite = BasisSolveQuality(Double.NaN, Double.NaN)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = severe))

        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordFreshResidual(severe)
        assertEquals(8, policy.effectiveResidualSampleInterval)
        assertEquals(DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE, policy.effectiveResidualTolerance)

        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = nonFinite))
        assertEquals(8, policy.effectiveResidualSampleInterval)
        assertEquals(DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE, policy.effectiveResidualTolerance)
    }

    @Test
    fun `pivotal row residual check should honor backed off tolerance across warm starts`() {
        val policy = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertFalse(policy.checkPivotalRowResidual(near, updateCount = 1))

        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordFreshResidual(near)
        // Warm-start factorization without a policy trigger retains learned conditioning backoff.
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)

        assertTrue(policy.checkPivotalRowResidual(near, updateCount = 1))
        assertFalse(policy.checkPivotalRowResidual(BasisSolveQuality(1e-4, 1e-4), updateCount = 1))
    }

    @Test
    fun `fresh factorization below threshold should not back off and singular rebuild should reset backoff`() {
        val policy = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = near))

        // Fresh LU within base tolerance (e.g. 5e-9 <= 1e-8) proves refactoring succeeded: no backoff.
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordFreshResidual(BasisSolveQuality(5e-9, 5e-9))
        assertEquals(8, policy.effectiveResidualSampleInterval)
        assertEquals(DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE, policy.effectiveResidualTolerance)

        // After backing off on an ill-conditioned basis, a singular rebuild resets to strict sensitivity.
        repeat(4) { policy.recordAcceptedUpdate(10L) }
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(4, 20, quality = near))
        assertEquals(16, policy.effectiveResidualSampleInterval)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5, basisChanged = true)
        assertEquals(8, policy.effectiveResidualSampleInterval)
        assertEquals(DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE, policy.effectiveResidualTolerance)
    }

    @Test
    fun `exported residual backoff should persist across warm started policies and arm fresh probe`() {
        val parent = RefactorPolicy()
        assertNull(parent.exportResidualBackoff())
        val near = BasisSolveQuality(3e-8, 3e-8)
        parent.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        parent.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, parent.chooseAtSafePoint(1, 20, quality = near))
        parent.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        parent.recordFreshResidual(near)

        val snapshot = parent.exportResidualBackoff()
        assertTrue(snapshot != null && snapshot.level == 1 && snapshot.freshResidualFloor >= 1.2e-7)

        val child = RefactorPolicy()
        child.importResidualBackoff(snapshot)
        child.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        child.recordBasisSolve(10L)

        assertEquals(16, child.effectiveResidualSampleInterval)
        assertTrue(child.effectiveResidualTolerance >= 1.2e-7)
        assertTrue(child.shouldSample(cancelled = false, updateCount = 0))

        // Importing an unbacked-off snapshot does not clear already-learned backoff.
        child.importResidualBackoff(null)
        assertEquals(16, child.effectiveResidualSampleInterval)
        assertTrue(child.effectiveResidualTolerance >= 1.2e-7)
    }

    @Test
    fun `fresh transpose probe should back off even after a clean primal fresh probe`() {
        val policy = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = near))

        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordBasisSolve(10L)
        assertTrue(policy.shouldSample(cancelled = false, updateCount = 0, transpose = false))
        policy.recordFreshResidual(BasisSolveQuality(1e-12, 1e-12), transpose = false)
        assertFalse(policy.shouldSample(cancelled = false, updateCount = 0, transpose = false))
        assertTrue(policy.shouldSample(cancelled = false, updateCount = 0, transpose = true))

        policy.recordBasisSolve(10L)
        policy.recordFreshResidual(near, transpose = true)
        assertFalse(policy.shouldSample(cancelled = false, updateCount = 0, transpose = true))
        assertEquals(16, policy.effectiveResidualSampleInterval)
        assertTrue(policy.effectiveResidualTolerance >= 1.2e-7)
    }

    @Test
    fun `consecutive early residual trigger should back off across warm started policies`() {
        val parent = RefactorPolicy()
        val near = BasisSolveQuality(3e-8, 3e-8)
        parent.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        parent.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, parent.chooseAtSafePoint(1, 20, quality = near))
        parent.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        parent.recordFreshResidual(BasisSolveQuality(1e-12, 1e-12), transpose = false)
        parent.recordFreshResidual(BasisSolveQuality(1e-12, 1e-12), transpose = true)
        repeat(3) { parent.recordAcceptedUpdate(10L) }

        val child = RefactorPolicy()
        child.importResidualBackoff(parent.exportResidualBackoff())
        child.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        repeat(4) { child.recordAcceptedUpdate(10L) }

        assertEquals(EngineRefactorTrigger.RESIDUAL, child.chooseAtSafePoint(4, 20, quality = near))
        assertEquals(16, child.effectiveResidualSampleInterval)
        assertTrue(child.effectiveResidualTolerance >= 1.2e-7)
    }

    @Test
    fun `consecutive first sample residual triggers at level two should advance to level three`() {
        val policy = RefactorPolicy()
        val levelZero = BasisSolveQuality(3e-8, 3e-8)
        val levelOne = BasisSolveQuality(5e-7, 5e-7)
        val levelTwo = BasisSolveQuality(5e-6, 5e-6)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordAcceptedUpdate(10L)
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(1, 20, quality = levelZero))
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)
        policy.recordFreshResidual(levelZero)
        assertEquals(16, policy.effectiveResidualSampleInterval)

        repeat(8) { policy.recordAcceptedUpdate(10L) }
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(8, 20, quality = levelOne))
        assertEquals(32, policy.effectiveResidualSampleInterval)
        policy.recordFactorization(factorNnz = 20, buildWork = 1_000L, pivotSpread = 0.5)

        repeat(16) { policy.recordAcceptedUpdate(10L) }
        assertEquals(EngineRefactorTrigger.RESIDUAL, policy.chooseAtSafePoint(16, 20, quality = levelTwo))
        assertEquals(64, policy.effectiveResidualSampleInterval)
        assertTrue(policy.effectiveResidualTolerance >= 2e-5)
    }
}
