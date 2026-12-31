package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpScopedSolverCertificationBackoffTest {
    @Test
    fun `retained feasibility should back off sustained declines and resume after acceptance`() {
        val tuning = LpEngineTuning(
            retainedFeasibilityBackoffThreshold = 2,
            retainedFeasibilityBackoffInitial = 2,
            retainedFeasibilityBackoffMax = 4,
        )
        var exportBasis = true
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation)
            object : PersistentLpSolver by delegate {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null

                override fun continuationBasis(model: LpModel): Basis? =
                    if (exportBasis) Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC)) else null
            }
        }
        val noRefinement = LpRefinementLimits(maxRounds = 0, maxAuxiliaries = 0)
        LpScopedSolver(
            LpExactState(scopedLowerBoundModel()),
            context = LpSolveContext(engineFactory = factory, tuning = tuning),
            componentSplit = false,
        ).use { owner ->
            // Seed the retained continuation tableau at x = 1.
            val seeded = assertNotNull(
                owner.solve(claim = LpClaim.FEASIBLE_COMPLETION, refinementLimits = noRefinement),
            )
            assertEquals(BigFraction.ONE, assertNotNull(seeded.exactPrimal).single())
            exportBasis = false
            val zeroPivotLimits = ExactContinuationLimits(maxPivots = 0)

            // Two consecutive declines from maxPivots = 0 activate a 2-call skip window.
            for (step in 1..2) {
                assertTrue(owner.push())
                assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(1L + step)), step.toLong()))
                val declined = assertNotNull(
                    owner.solve(
                        claim = LpClaim.FEASIBLE_COMPLETION,
                        continuationLimits = zeroPivotLimits,
                        refinementLimits = noRefinement,
                    ),
                )
                assertEquals(LpVerdict.INDETERMINATE, declined.verdict)
                assertNull(declined.witness)
            }

            // Calls 3 and 4 skip retained feasibility even with default pivot limits; with float and fallback basis
            // disabled, skipping leaves the solve indeterminate instead of returning a retained witness.
            for (step in 3..4) {
                assertTrue(owner.push())
                assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(1L + step)), step.toLong()))
                val skipped = assertNotNull(
                    owner.solve(claim = LpClaim.FEASIBLE_COMPLETION, refinementLimits = noRefinement),
                )
                assertEquals(LpVerdict.INDETERMINATE, skipped.verdict)
                assertNull(skipped.witness)
            }

            // Call 5 re-probes after 2 skips and recovers a verified witness, resetting backoff.
            assertTrue(owner.push())
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(6L)), 99L))
            val probed = assertNotNull(
                owner.solve(claim = LpClaim.FEASIBLE_COMPLETION, refinementLimits = noRefinement),
            )
            assertEquals(BigFraction.ofLong(6L), assertNotNull(probed.exactPrimal).single())

            // Call 6 immediately produces a retained witness because acceptance reset backoff.
            assertTrue(owner.push())
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(7L)), 100L))
            val afterReset = assertNotNull(
                owner.solve(claim = LpClaim.FEASIBLE_COMPLETION, refinementLimits = noRefinement),
            )
            assertEquals(BigFraction.ofLong(7L), assertNotNull(afterReset.exactPrimal).single())
        }
    }

    @Test
    fun `strict endpoint primal basis checks should back off repeated strict rejections`() {
        val one = ExactLpNumber.of(1L)
        // Strict x < 1 with x + e <= 1, -x + y <= 0, and independent z in [0, 10].
        // With x and s0 basic, exact basis yields x = lower(y): y >= 1 fails at STRICT_COLUMN_ENDPOINT while
        // y >= 1 - 2^-60 rounds to x = 1.0 in float yet is strictly feasible only through exact basis solving.
        val source = exactModel(
            listOf(
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(one, strict = true)), integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                exactEntries(1L, -1L),
                exactEntries(0L, 1L),
                exactEntries(1L, 0L),
                emptyList(),
            ),
            rhs = longArrayOf(1L, 0L),
            costs = longArrayOf(0L, 0L, -1L, 0L, 0L, 0L),
        )
        val basis = Basis(
            intArrayOf(0, 4),
            arrayOf(
                VarStatus.BASIC,
                VarStatus.AT_LOWER,
                VarStatus.AT_LOWER,
                VarStatus.AT_LOWER,
                VarStatus.BASIC,
                VarStatus.AT_LOWER,
            ),
        )
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? =
                    delegate.resolveBounds(allowance)?.let {
                        FloatLpResult(
                            basis, 0.0, doubleArrayOf(0.0, 0.0), doubleArrayOf(1.0, 1.0, 0.0, 0.0),
                            optimal = true, exactState = it.exactState,
                        )
                    }
            }
        }
        val tuning = LpEngineTuning(
            strictEndpointBasisBackoffThreshold = 2,
            strictEndpointBasisBackoffInitial = 2,
            strictEndpointBasisBackoffMax = 4,
        )
        val noRefinement = LpRefinementLimits(maxRounds = 0, maxAuxiliaries = 0)
        val noContinuation = ExactContinuationLimits(maxRows = 0)
        val strictInterior = BigFraction.ONE - BigFraction.of(BIG_ONE, BIG_ONE shl 60)
        LpScopedSolver(
            LpExactState(source),
            context = LpSolveContext(engineFactory = factory, tuning = tuning),
            componentSplit = false,
        ).use { owner ->
            // Calls 1 and 2 hit STRICT_COLUMN_ENDPOINT in both reconstruction and exact basis, activating backoff.
            for (step in 1..2) {
                assertTrue(owner.push())
                assertTrue(owner.assertBound(1, false, ExactLpSide(one), step.toLong()))
                assertTrue(owner.assertBound(3, true, ExactLpSide(ExactLpNumber.of(10L - step)), 10L + step))
                val declined = assertNotNull(
                    owner.solve(
                        claim = LpClaim.FEASIBLE_COMPLETION,
                        refinementLimits = noRefinement,
                        continuationLimits = noContinuation,
                    ),
                )
                assertEquals(LpVerdict.INDETERMINATE, declined.verdict)
                assertNull(declined.witness)
                assertTrue(owner.pop(0))
            }

            // Calls 3 and 4 sit inside the 2-call skip window: even though y >= 1 - 2^-60 admits an exact basis
            // witness, skipping verifyExactBasis leaves the solve indeterminate.
            for (step in 3..4) {
                assertTrue(owner.push())
                assertTrue(owner.assertBound(1, false, ExactLpSide(ExactLpNumber.of(strictInterior)), step.toLong()))
                assertTrue(owner.assertBound(3, true, ExactLpSide(ExactLpNumber.of(10L - step)), 10L + step))
                val skipped = assertNotNull(
                    owner.solve(
                        claim = LpClaim.FEASIBLE_COMPLETION,
                        refinementLimits = noRefinement,
                        continuationLimits = noContinuation,
                    ),
                )
                assertEquals(LpVerdict.INDETERMINATE, skipped.verdict)
                assertNull(skipped.witness)
                assertTrue(owner.pop(0))
            }

            // Call 5 re-probes after 2 skips, recovers the strict interior witness, and resets backoff.
            assertTrue(owner.push())
            assertTrue(owner.assertBound(1, false, ExactLpSide(ExactLpNumber.of(strictInterior)), 5L))
            assertTrue(owner.assertBound(3, true, ExactLpSide(ExactLpNumber.of(5L)), 15L))
            val probed = assertNotNull(
                owner.solve(
                    claim = LpClaim.FEASIBLE_COMPLETION,
                    refinementLimits = noRefinement,
                    continuationLimits = noContinuation,
                ),
            )
            assertEquals(strictInterior, assertNotNull(probed.exactPrimal)[0])
            assertTrue(owner.pop(0))

            // Call 6 immediately recovers the witness because acceptance reset backoff.
            assertTrue(owner.push())
            assertTrue(owner.assertBound(1, false, ExactLpSide(ExactLpNumber.of(strictInterior)), 6L))
            assertTrue(owner.assertBound(3, true, ExactLpSide(ExactLpNumber.of(4L)), 16L))
            val afterReset = assertNotNull(
                owner.solve(
                    claim = LpClaim.FEASIBLE_COMPLETION,
                    refinementLimits = noRefinement,
                    continuationLimits = noContinuation,
                ),
            )
            assertEquals(strictInterior, assertNotNull(afterReset.exactPrimal)[0])
            assertTrue(owner.pop(0))
        }
    }

    @Test
    fun `strict endpoint feasibility should skip point recovery and reuse retained continuation`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(
            listOf(
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(one, strict = true)),
                    integral = false,
                ),
                exactColumn(0L, integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                exactEntries(1L, -1L),
                exactEntries(0L, 1L),
                exactEntries(1L, 0L),
                emptyList(),
            ),
            rhs = longArrayOf(1L, 0L),
            costs = longArrayOf(-1L, 0L, 0L, 0L, 0L, 0L),
        )
        var exactPointCalls = 0
        val observer = object : SilentCertificationObserver() {
            override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                if (certifier == LpCertifier.EXACT_POINT) exactPointCalls++
            }
        }
        val tuning = LpEngineTuning(sparsePointRecoveryMinRows = 0)
        LpScopedSolver(LpExactState(source), context = LpSolveContext(tuning = tuning)).use { owner ->
            val first = assertNotNull(
                owner.solve(
                    claim = LpClaim.FEASIBLE_COMPLETION,
                    sparsePointRecovery = true,
                    observer = observer,
                ),
            )
            assertEquals(LpVerdict.FEASIBLE, first.verdict)
            assertTrue(assertNotNull(first.exactPrimal)[0] < BigFraction.ONE)
            assertEquals(0, exactPointCalls)
            assertNotNull(first.continuation)

            assertTrue(owner.push())
            assertTrue(owner.assertBound(1, false, ExactLpSide(one), 10L))
            val second = assertNotNull(
                owner.solve(
                    claim = LpClaim.FEASIBLE_COMPLETION,
                    sparsePointRecovery = true,
                    observer = observer,
                ),
            )
            assertEquals(LpVerdict.INFEASIBLE, second.verdict)
            assertNull(second.float)
            assertEquals(0, exactPointCalls)
            assertNotNull(second.conflictSupport)
        }
    }

    @Test
    fun `partial bound checks should skip repeated doomed target dual solves across pops`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(
            listOf(
                exactColumn(integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                exactEntries(1L),
                exactEntries(1L),
                emptyList(),
            ),
            rhs = longArrayOf(0L),
            costs = longArrayOf(0L, -1L, 0L, 0L),
        )
        // Return a float optimum with zero margin and non-cancelling duals on open column 0 so both direct
        // and target-support bound checks mathematically decline until column 0 gains its missing side.
        val basis = Basis(
            intArrayOf(1),
            arrayOf(VarStatus.FREE, VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.AT_LOWER),
        )
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult = FloatLpResult(
                    basis, 0.0, doubleArrayOf(-1.0), doubleArrayOf(0.0, 0.0, 0.0),
                    optimal = true, exactState = request.model.exactState,
                )
            }
        }
        var integerCalls = 0
        var rationalCalls = 0
        val observer = object : SilentCertificationObserver() {
            override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                if (certifier == LpCertifier.INTEGER) integerCalls++
                if (certifier == LpCertifier.RATIONAL) rationalCalls++
            }
        }
        LpScopedSolver(
            LpExactState(source),
            context = LpSolveContext(engineFactory = factory),
            componentSplit = false,
        ).use { owner ->
            val first = assertNotNull(
                owner.solvePartialConflict(
                    strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                ),
            )
            assertNull(first.bound)
            val afterFirstInt = integerCalls
            val afterFirstRat = rationalCalls
            assertTrue(afterFirstInt > 0 && afterFirstRat > 0)

            assertTrue(owner.push())
            assertTrue(owner.assertBound(2, true, ExactLpSide(ExactLpNumber.of(5L)), 1L))
            assertNull(
                assertNotNull(
                    owner.solvePartialConflict(
                        strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                    ),
                ).bound,
            )
            assertEquals(afterFirstInt, integerCalls)
            assertEquals(afterFirstRat, rationalCalls)

            assertTrue(owner.pop(0))
            assertNull(
                assertNotNull(
                    owner.solvePartialConflict(
                        strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                    ),
                ).bound,
            )
            assertEquals(afterFirstInt, integerCalls)
            assertEquals(afterFirstRat, rationalCalls)

            // Adding the missing lower bound on column 0 invalidates the cached decline and proves e <= 0.
            assertTrue(owner.assertBound(0, false, ExactLpSide(zero), 2L))
            val proved = assertNotNull(
                owner.solvePartialConflict(
                    strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                ),
            )
            assertEquals(BigFraction.ZERO, assertNotNull(proved.bound).value)
            assertTrue(integerCalls > afterFirstInt)
            assertEquals(one.value, BigFraction.ONE)
        }
    }

    @Test
    fun `partial bound checks should cache clamped slack declines and ignore unrelated columns`() {
        val zero = ExactLpNumber.of(0L)
        // Columns: 0 = open x, 1 = margin e in [0, 1], 2 = open z (row 1), 3 = unrelated w.
        // Rows: 0 = x + e <= 0 (slack 4 >= 0), 1 = z (slack 5 FREE so dual -0.5 gets clamped by objectiveMultipliers).
        val source = exactModel(
            listOf(
                exactColumn(integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(integral = false),
                exactColumn(integral = false),
                exactColumn(0L, integral = false),
                exactColumn(integral = false),
            ),
            matrix = listOf(
                exactEntries(1L, 0L),
                exactEntries(1L, 0L),
                exactEntries(0L, 1L),
                emptyList(),
            ),
            rhs = longArrayOf(0L, 0L),
            costs = longArrayOf(0L, -1L, 0L, 0L, 0L, 0L),
        )
        val basis = Basis(
            intArrayOf(1, 5),
            arrayOf(
                VarStatus.FREE,
                VarStatus.BASIC,
                VarStatus.FREE,
                VarStatus.FREE,
                VarStatus.AT_LOWER,
                VarStatus.BASIC,
            ),
        )
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult = FloatLpResult(
                    basis, 0.0, doubleArrayOf(-1.0, -0.5), doubleArrayOf(0.0, 0.0, 0.0, 0.0),
                    optimal = true, exactState = request.model.exactState,
                )
            }
        }
        var integerCalls = 0
        var rationalCalls = 0
        val observer = object : SilentCertificationObserver() {
            override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                if (certifier == LpCertifier.INTEGER) integerCalls++
                if (certifier == LpCertifier.RATIONAL) rationalCalls++
            }
        }
        LpScopedSolver(
            LpExactState(source),
            context = LpSolveContext(engineFactory = factory),
            componentSplit = false,
        ).use { owner ->
            val first = assertNotNull(
                owner.solvePartialConflict(
                    strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                ),
            )
            assertNull(first.bound)
            val afterFirstInt = integerCalls
            val afterFirstRat = rationalCalls
            assertTrue(afterFirstInt > 0 && afterFirstRat > 0)

            // Tightening an unrelated column and the non-clamping upper side of slack 5 keeps both caches valid.
            assertTrue(owner.push())
            assertTrue(owner.assertBound(3, true, ExactLpSide(ExactLpNumber.of(5L)), 1L))
            assertTrue(owner.assertBound(5, true, ExactLpSide(ExactLpNumber.of(5L)), 2L))
            assertNull(
                assertNotNull(
                    owner.solvePartialConflict(
                        strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                    ),
                ).bound,
            )
            assertEquals(afterFirstInt, integerCalls)
            assertEquals(afterFirstRat, rationalCalls)

            // Adding the missing lower bound on column 0 invalidates the cached decline and proves e <= 0.
            assertTrue(owner.assertBound(0, false, ExactLpSide(zero), 3L))
            val proved = assertNotNull(
                owner.solvePartialConflict(
                    strictMarginColumn = 1, observer = observer, allowBoundReconstruction = false,
                ),
            )
            assertEquals(BigFraction.ZERO, assertNotNull(proved.bound).value)
            assertTrue(integerCalls > afterFirstInt)
        }
    }
}
