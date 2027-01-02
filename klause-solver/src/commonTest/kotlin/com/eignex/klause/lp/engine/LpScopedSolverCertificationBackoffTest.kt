package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.util.numbers.BigFraction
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
