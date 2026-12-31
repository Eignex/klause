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

class LpScopedSolverCertificationTest {
    @Test
    fun `exact source validation should use shifted coordinates logical costs and minimized scale`() {
        val zero = ExactLpNumber.of(0L)
        val model = exactModel(
            listOf(
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(10L))), origin = ExactLpNumber.of(1L),
                ),
                exactColumn(0L),
            ),
            matrix = listOf(exactEntries(-1L)),
            rhs = longArrayOf(-1L),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(2L), ExactLpNumber.of(3L)),
                constant = ExactLpNumber.of(4L),
                scale = ExactLpNumber.of(2L),
                externalConstant = ExactLpNumber.of(5L),
            ),
        )
        LpScopedSolver(LpExactState(model)).use { solver ->
            val result = assertNotNull(solver.solve())

            IndependentExactSourceValidator.validate(solver.state, result)

            assertEquals(listOf(BigFraction.ofLong(2L)), result.exactPrimal)
            assertEquals(BigFraction.ofLong(8L), assertNotNull(result.witness).objective)
        }
    }

    @Test
    fun `partial strict margin checks should reuse unchanged LP scopes`() {
        val source = exactModel(
            listOf(
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(1L), exactEntries(1L)),
            rhs = longArrayOf(1L),
            costs = longArrayOf(0L, -1L, 0L),
        )
        var unavailable = false
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
            object : PersistentLpSolver by delegate {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                    check(!unavailable) { "numerical resolve should not run on an unchanged scope" }
                    return delegate.resolveBounds(allowance)
                }
            }
        }
        LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { owner ->
            val first = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))
            assertEquals(LpVerdict.INDETERMINATE, first.verdict)
            assertTrue(owner.push())
            unavailable = true

            val reused = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))

            assertEquals(LpVerdict.INDETERMINATE, reused.verdict)
            assertEquals(true, reused.float?.optimal)
            unavailable = false
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2L)), 1L))
            val conflict = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))
            assertEquals(LpVerdict.INFEASIBLE, conflict.verdict)
            assertNotNull(conflict.conflictSupport)
        }
    }

    @Test
    fun `partial strict margin checks should refute a zero margin with non dyadic duals`() {
        val context = LpSolveContext(reconstructionLimits = ReconstructionLimits(maxCoordinates = 1))
        LpScopedSolver(LpExactState(zeroMarginSource()), context = context).use { owner ->
            val result = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))

            assertEquals(BigFraction.ZERO, assertNotNull(result.bound).value)
        }
    }

    @Test
    fun `a requested bound should strengthen a weaker one certified for the same rows`() {
        val box = ExactLpBounds(ExactLpSide(ExactLpNumber.of(-10L)), ExactLpSide(ExactLpNumber.of(10L)))
        LpScopedSolver(LpExactState(zeroMarginSource(box))).use { owner ->
            val rounded = assertNotNull(owner.solve(claim = LpClaim.BOUND)?.bound)
            assertTrue(rounded.value < BigFraction.ZERO)

            val requested = owner.solve(claim = LpClaim.BOUND, boundTarget = BigFraction.ZERO)

            assertEquals(BigFraction.ZERO, assertNotNull(requested?.bound).value)
        }
    }

    @Test
    fun `partial strict margin checks should defer repeated dimension declines while preserving conflicts`() {
        val source = zeroMarginSource()
        val limits = ReconstructionLimits(maxCoordinates = 1, maxAllocation = 0L)
        val context = LpSolveContext(reconstructionLimits = limits)
        LpScopedSolver(LpExactState(source), context = context).use { owner ->
            assertTrue(owner.push())
            assertTrue(owner.assertBound(2, true, ExactLpSide(ExactLpNumber.of(10L)), 1L))
            val first = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))
            assertNull(first.bound)
            assertEquals(ReconstructionDecline.DIMENSION, first.reconstruction?.decline)

            assertTrue(owner.push())
            assertTrue(owner.assertBound(2, true, ExactLpSide(ExactLpNumber.of(9L)), 2L))
            val second = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))
            assertNull(second.bound)
            assertNull(second.reconstruction)

            assertTrue(owner.push())
            assertTrue(owner.assertBound(2, true, ExactLpSide(ExactLpNumber.of(8L)), 3L))
            val third = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))
            assertNull(third.bound)
            assertNull(third.reconstruction)

            assertTrue(owner.push())
            assertTrue(owner.assertBound(2, false, ExactLpSide(ExactLpNumber.of(8L)), 4L))
            assertTrue(owner.assertBound(3, false, ExactLpSide(ExactLpNumber.of(8L)), 5L))
            val conflict = assertNotNull(owner.solvePartialConflict(strictMarginColumn = 1))
            assertEquals(LpVerdict.INFEASIBLE, conflict.verdict)
            assertNotNull(conflict.conflictSupport)
        }
    }

    @Test
    fun `partial conflict check should defer exact continuation until a complete solve`() {
        val source = exactModel(
            listOf(
                exactColumn(integral = false),
                exactColumn(integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(1L, -1L), exactEntries(1L, -1L)),
            rhs = longArrayOf(1L, -2L),
        )
        for (injectZeroRay in listOf(false, true)) {
            val factory = persistentEngineFactory { request ->
                val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
                object : PersistentLpSolver by delegate {
                    override val solvedExactState: LpExactState?
                        get() = if (injectZeroRay) request.model.exactState else null
                    override val infeasibleRay: DoubleArray?
                        get() = if (injectZeroRay) DoubleArray(request.model.m) else null
                    override val infeasibleBasis: Basis? get() = null
                    override fun solve(warm: Basis?): FloatLpResult? = null
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                    override fun continuationBasis(model: LpModel): Basis? =
                        if (model.m == 2 && model.n == 2) {
                            Basis(
                                intArrayOf(2, 3),
                                arrayOf(VarStatus.FREE, VarStatus.FREE, VarStatus.BASIC, VarStatus.BASIC),
                            )
                        } else {
                            delegate.continuationBasis(model)
                        }
                }
            }
            LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { owner ->
                val partial = assertNotNull(owner.solvePartialConflict())
                assertEquals(LpVerdict.INDETERMINATE, partial.verdict)
                assertNull(partial.continuation)
                assertNull(partial.refinement)

                val complete = assertNotNull(owner.solve(claim = LpClaim.FEASIBLE_COMPLETION))
                assertEquals(LpVerdict.INFEASIBLE, complete.verdict)
                assertNotNull(complete.conflictSupport)
            }
        }
    }

    @Test
    fun `scoped solve should certify a model above 4096 coordinates without declining on dimension`() {
        val columns = 4097
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(
            listOf(exactColumn(integral = false)) + List(columns) { exactColumn(0L, integral = false) },
            matrix = listOf(exactEntries(-3L)) + List(columns - 1) { emptyList() },
            rhs = longArrayOf(-1L),
            objective = ExactLpObjective(listOf(one) + List(columns) { zero }),
        )

        LpScopedSolver(LpExactState(source)).use { owner ->
            val result = assertNotNull(owner.solve(claim = LpClaim.BOUND))
            assertEquals(LpVerdict.CERTIFIED_BOUND, result.verdict)
            assertEquals(BigFraction.of(1L, 3L), assertNotNull(result.bound).value)
        }
    }

    @Test
    fun `scoped solve should fund bound certification from the remaining solve work budget`() {
        val source = zeroMarginSource()
        val full = LpScopedSolver(LpExactState(source)).use { owner ->
            assertNotNull(owner.solve(claim = LpClaim.BOUND))
        }
        val optimal = assertNotNull(full.float)
        val spent = 10_000L
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            val solved = FloatLpResult(
                optimal.basis, optimal.objective, optimal.duals, optimal.primal,
                optimal = true, exactState = request.model.exactState,
            )
            object : PersistentLpSolver by delegate {
                override val solvedExactState: LpExactState? get() = request.model.exactState
                override val lastTermination: LpFloatTermination get() = LpFloatTermination.OPTIMAL_CANDIDATE
                override val lastMetrics: LpSolveMetrics get() = LpSolveMetrics(workOps = spent)
                override fun solve(warm: Basis?): FloatLpResult = solved
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult = solved
            }
        }

        LpScopedSolver(LpExactState(source), context = LpSolveContext(factory), workLimit = spent).use { starved ->
            val limited = assertNotNull(starved.solve(claim = LpClaim.BOUND))
            assertEquals(LpVerdict.INDETERMINATE, limited.verdict)
            assertNull(limited.bound)
        }
        val generous = LpScopedSolver(
            LpExactState(source),
            context = LpSolveContext(factory),
            workLimit = spent + 50_000L,
        ).use { funded ->
            assertNotNull(funded.solve(claim = LpClaim.BOUND))
        }
        assertEquals(LpVerdict.CERTIFIED_BOUND, generous.verdict)
        assertEquals(BigFraction.ZERO, assertNotNull(generous.bound).value)
    }

    @Test
    fun `feasibility solve with nonzero margin objective should refute strict contradiction via exact continuation`() {
        val one = ExactLpNumber.of(1L)
        // Multi-row strict contradiction with nonzero margin objective (-e): x < 1, y >= 1, x + e <= 1, -x + y <= 0.
        // Float optimum sits at (x = 1, y = 1, e = 0) on the strict endpoint; exact continuation must refute it.
        val coupled = exactModel(
            listOf(
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(one, strict = true)), integral = false),
                exactColumn(1L, integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                exactEntries(1L, -1L),
                exactEntries(0L, 1L),
                exactEntries(1L, 0L),
            ),
            rhs = longArrayOf(1L, 0L),
            costs = longArrayOf(0L, 0L, -1L, 0L, 0L),
        )
        LpScopedSolver(LpExactState(coupled)).use { owner ->
            val result = assertNotNull(
                owner.solve(
                    claim = LpClaim.FEASIBLE_COMPLETION,
                    refinementLimits = LpRefinementLimits(maxAuxiliaries = 0),
                ),
            )

            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            val support = assertNotNull(result.conflictSupport)
            assertTrue(support.sides.any { it.side.strict })
        }
    }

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

    private fun zeroMarginSource(slope: ExactLpBounds = ExactLpBounds()): ExactLpModel {
        val one = ExactLpNumber.of(1L)
        // 3x + 3e <= 3, -x + 3e <= -1 forces e <= 0 with non-dyadic duals (-1/12, -1/4) on free x;
        // z + w <= 15 stays independent so tightening z changes the model without refuting until z + w > 15.
        return exactModel(
            listOf(
                ExactLpColumn(slope, integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                exactEntries(3L, -1L), exactEntries(3L, 3L), listOf(ExactLpEntry(2, one)), listOf(ExactLpEntry(2, one)),
            ),
            rhs = longArrayOf(3L, -1L, 15L),
            costs = longArrayOf(0L, -1L, 0L, 0L, 0L, 0L, 0L),
        )
    }
}

private object IndependentExactSourceValidator {
    fun validate(state: LpExactState, result: CertifiedLpResult) {
        val primal = assertNotNull(result.exactPrimal)
        assertEquals(state.model.n, primal.size)
        val shifted = List(state.model.n) { column ->
            primal[column] - state.model.column(column).origin.value
        }
        for (column in shifted.indices) validateBounds(shifted[column], state.model.column(column).bounds)
        val logicals = MutableList(state.model.m) { BigFraction.ZERO }
        for (row in 0 until state.model.m) {
            var logical = state.model.rhs(row).value
            for (column in 0 until state.model.n) {
                val coefficient = state.model.entries(column).firstOrNull { it.row == row }?.number?.value
                    ?: BigFraction.ZERO
                logical -= coefficient * shifted[column]
            }
            validateBounds(logical, state.model.column(state.model.n + row).bounds)
            logicals[row] = logical
        }
        val coordinates = shifted + logicals
        var objective = state.model.objective.constant.value
        for (column in coordinates.indices) {
            objective += state.model.objective.cost(column).value * coordinates[column]
        }
        objective = objective * state.model.objective.scale.value.reciprocal() +
            state.model.objective.externalConstant.value
        assertEquals(objective, assertNotNull(result.witness).objective)
    }

    private fun validateBounds(value: BigFraction, bounds: ExactLpBounds) {
        bounds.lower?.let { side ->
            if (side.strict) assertTrue(value > side.number.value) else assertTrue(value >= side.number.value)
        }
        bounds.upper?.let { side ->
            if (side.strict) assertTrue(value < side.number.value) else assertTrue(value <= side.number.value)
        }
    }
}
