package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpScopedSolverTest {
    @Test
    fun `a bound query along an open direction should end without a point and leave the owner usable`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val nonnegative = exactColumn(0L)
        val source = exactModel(
            listOf(nonnegative, nonnegative),
            matrix = listOf(exactEntries(-1L)),
            rhs = longArrayOf(-1L),
            costs = longArrayOf(-1L, 0L),
        )

        LpScopedSolver(LpExactState(source)).use { owner ->
            val open = owner.solve(claim = LpClaim.BOUND, completeUnbounded = false)
            assertTrue(owner.replaceObjective(ExactLpObjective(listOf(one, zero))))
            val closed = assertNotNull(owner.solve(claim = LpClaim.BOUND, completeUnbounded = false))

            assertNull(open)
            assertEquals(BigFraction.ONE, closed.lowerBound)
        }
    }

    @Test
    fun `coarsened owners should reuse an unchanged group after a bound edit`() {
        val state = separateCovers(12, coefficient = 2L).authorityState()
        val factory = RecordingLpEngineFactory()
        LpScopedSolver(state, context = LpSolveContext(factory), componentSplit = true,
            componentAdmission = mergingAdmission(13L)).use { owner ->
            assertEquals(3, assertNotNull(assertNotNull(owner.solve()).float).blocks)
            val before = factory.floatAllowances.size

            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 0L))
            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(19L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
            assertEquals(1, factory.floatAllowances.size - before)
        }
    }

    @Test
    fun `a joining row should preserve a separate coarsened owner`() {
        val state = separateCovers(12, coefficient = 2L).authorityState()
        val factory = RecordingLpEngineFactory()
        LpScopedSolver(state, context = LpSolveContext(factory), componentSplit = true,
            componentAdmission = mergingAdmission(13L)).use { owner ->
            assertEquals(3, assertNotNull(assertNotNull(owner.solve()).float).blocks)
            val before = factory.floatAllowances.size

            assertTrue(owner.append(scopedRow(12L, 0 to -1L, 4 to -1L, rhs = -3L), false))
            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(8L), result.lowerBound)
            assertEquals(2, assertNotNull(result.float).blocks)
            assertEquals(1, factory.floatAllowances.size - before)
        }
    }

    @Test
    fun `coarsened owners should preserve exact aggregation with interleaved coordinates`() {
        val builder = LpBuilder()
        repeat(16) { builder.addVar(0L, 5L, cost = 1L) }
        builder.addVar(0L, 4L, cost = -3L)
        repeat(8) { builder.addRow(intArrayOf(it, it + 8), longArrayOf(1L, 1L), Relation.GE, 1L) }
        builder.addRow(intArrayOf(), longArrayOf(), Relation.GE, 0L)
        val state = builder.build(Sense.MINIMIZE).authorityState()

        LpScopedSolver(state, componentSplit = true, componentAdmission = mergingAdmission(19L)).use { owner ->
            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(-4L), result.lowerBound)
            assertEquals(3, assertNotNull(result.float).blocks)
        }
    }

    @Test
    fun `child preparation should preserve its primary when reporting also fails`() {
        val primary = IllegalArgumentException("preparation failed")
        val report = IllegalStateException("report failed")
        val factory = persistentEngineFactory { request ->
            val child = request.production()
            object : PersistentLpSolver by child {
                override fun prepareLogicals(token: ExecutionControl): Basis? = throw primary
                override val lastMetrics: LpSolveMetrics get() = throw report
            }
        }
        val state = separateCovers(2, coefficient = 2L).authorityState()
        LpScopedSolver(state, context = LpSolveContext(factory), componentSplit = true).use { owner ->
            val failure = assertFailsWith<IllegalArgumentException> { owner.prepare() }

            assertSame(primary, failure)
            assertTrue(failure.suppressedExceptions.contains(report))
        }
    }

    @Test
    fun `cancellation after exact conflict certification should withhold the result`() {
        var cancelled = false
        val observer = object : SilentCertificationObserver() {
            override fun observePhase(metrics: LpPhaseMetrics) {
                cancelled = true
            }
        }
        val huge = ExactLpNumber.of(BigFraction.ofInteger(BIG_ONE shl 2048))
        LpScopedSolver(LpExactState(scopedLowerBoundModel()), ExecutionControl { cancelled }).use { owner ->
            assertTrue(owner.assertBound(0, false, ExactLpSide(huge), 17L))

            val result = owner.solve(observer = observer)

            assertNull(result)
            assertNull(owner.lastResult)
        }
    }

    @Test
    fun `cancellation during retained proof reporting should withhold the result`() {
        var cancelled = false
        val observer = object : SilentCertificationObserver() {
            private var retained = false

            override fun observePhase(metrics: LpPhaseMetrics) {
                if (metrics.outcome == "PREFLOAT_EXACT_RETAINED_ACCEPTED") retained = true
                if (retained && metrics.phase == LpSolvePhase.CLAIM_FEASIBLE_COMPLETION) cancelled = true
            }
        }
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation)
            object : PersistentLpSolver by delegate {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                override fun continuationBasis(model: LpModel): Basis =
                    Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC))
            }
        }
        LpScopedSolver(LpExactState(scopedLowerBoundModel()), ExecutionControl { cancelled },
            context = LpSolveContext(engineFactory = factory), componentSplit = false).use { owner ->
            assertNotNull(owner.solve(claim = LpClaim.FEASIBLE_COMPLETION)?.witness)
            assertTrue(owner.push())
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2L)), 17L))

            val result = owner.solve(observer = observer, claim = LpClaim.FEASIBLE_COMPLETION)

            assertNull(result)
            assertNull(owner.lastResult)
        }
    }

    @Test
    fun `unprojectable bound conflicts should retain their witnesses and retract`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 1) }.build(Sense.MINIMIZE).authoritativeModel())
        val huge = ExactLpNumber.of(BigFraction.ofInteger(BIG_ONE shl 2048))
        LpScopedSolver(LpExactState(source)).use { owner ->
            assertNotNull(owner.solve())
            assertTrue(owner.push())

            assertTrue(owner.assertBound(0, false, ExactLpSide(huge), 17L))
            val result = assertNotNull(owner.solve())

            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            val support = assertNotNull(result.conflictSupport)
            assertSame(owner.state, support.state)
            assertEquals(listOf(17L, -2L), support.sides.map { it.witness })
            assertNull(owner.state.toWorkingModel())
            assertTrue(owner.pop(0))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, assertNotNull(owner.solve()).verdict)
        }
    }

    @Test
    fun `unprojectable assertions should remain available for a later contradictory batch`() {
        val zero = ExactLpNumber.of(0L)
        val source = exactModel(listOf(exactColumn()))
        val huge = ExactLpNumber.of(BigFraction.ofInteger(BIG_ONE shl 2048))
        LpScopedSolver(LpExactState(source)).use { owner ->
            assertNotNull(owner.solve())
            assertTrue(owner.push())
            assertTrue(owner.assertBound(0, false, ExactLpSide(huge), 17L))
            assertNull(owner.state.conflict)

            val applied = owner.assertBounds(listOf(
                LpBoundAssertion(0, true, ExactLpSide(zero), 18L, 1),
            ))

            assertEquals(1, applied.count)
            val result = assertNotNull(owner.solve())
            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            assertEquals(listOf(17L, 18L), assertNotNull(result.conflictSupport).sides.map { it.witness })
            assertTrue(owner.pop(0))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, assertNotNull(owner.solve()).verdict)
        }
    }

    @Test
    fun `retained queries can finish after an earlier invocation token expires`() {
        val source = assertNotNull(separateCovers(2, coefficient = 2L).authoritativeModel())
        for (components in listOf(false, true)) {
            var expired = false
            val firstToken = ExecutionControl { expired }
            LpScopedSolver(LpExactState(source), componentSplit = components).use { owner ->
                val first = owner.solveFloat(token = firstToken, allowance = LpFloatAllowance(1L, 0))
                assertFalse(first?.second?.optimal == true)
                expired = true

                val completed = assertNotNull(owner.solveFloat(token = ExecutionControl.Never))

                val point = assertNotNull(completed.second)
                assertTrue(point.optimal)
                assertEquals(1.0, point.objective)
            }
        }
    }

    @Test
    fun `initial prepared row revisions should preserve separable component admission`() {
        val source = assertNotNull(separateCovers(2).authoritativeModel())
        val trail = LpBoundTrail(source)
        assertTrue(trail.append(scopedRow(2L, 0 to -1L, rhs = -2L), false))
        LpScopedSolver(trail.state, componentSplit = true).use { owner ->
            val result = assertNotNull(owner.solve())

            assertEquals(2, assertNotNull(result.float).blocks)
            assertEquals(BigFraction.ofLong(3L), result.lowerBound)
        }
    }

    @Test
    fun `component owners should share the containing basis storage limit`() {
        for (admission in listOf(null, object : LpComponentAdmission {
            override fun accepts(shape: LpComponentShape): Boolean = true
            override val basisEntryLimit = 32L
        })) {
            for (rowOnly in listOf(false, true)) {
                val limits = ArrayList<Long>()
                val factory = persistentEngineFactory { request ->
                    limits += request.pricing.basisEntryLimit
                    request.production()
                }
                val source = assertNotNull(separateCovers(2) {
                    if (rowOnly) addRow(intArrayOf(), longArrayOf(), Relation.LE, 0L)
                }.authoritativeModel())
                LpScopedSolver(LpExactState(source), context = LpSolveContext(factory),
                    pricing = LpPricingOptions(basisEntryLimit = 64L), componentSplit = true,
                    componentAdmission = admission).use { owner ->
                    assertTrue(owner.prepare())
                }

                assertEquals(if (rowOnly) 3 else 2, limits.size)
                assertTrue(limits.all { it > 0L })
                assertTrue(limits.sum() <= (admission?.basisEntryLimit ?: 64L))
            }
        }
    }

    @Test
    fun `a local cut should replace only its component and retract with its scope`() {
        val source = assertNotNull(separateCovers(2, coefficient = 2L).authoritativeModel())
        val factory = RecordingLpEngineFactory()
        LpScopedSolver(LpExactState(source), context = LpSolveContext(factory), componentSplit = true).use { owner ->
            assertNotNull(owner.solve())
            val solved = factory.floatAllowances.size
            val built = factory.calls.count { it.kind == EngineConstruction.PERSISTENT }
            assertTrue(owner.push())
            assertTrue(owner.append(scopedRow(2L, 0 to -1L, rhs = -3L), true))

            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(7L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
            assertEquals(2, assertNotNull(result.float).blocks)
            assertEquals(1, factory.floatAllowances.size - solved)
            assertEquals(1, factory.calls.count { it.kind == EngineConstruction.PERSISTENT } - built)
            assertTrue(owner.pop(0))
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
        }
    }

    @Test
    fun `new structural columns should allow later reuse of unchanged components`() {
        val source = assertNotNull(separateCovers(3, coefficient = 2L).authoritativeModel())
        val factory = RecordingLpEngineFactory()
        LpScopedSolver(LpExactState(source), context = LpSolveContext(factory), componentSplit = true).use { owner ->
            assertNotNull(owner.solve())
            val one = ExactLpNumber.of(1L)
            val column = exactColumn(0L, 5L)
            assertTrue(owner.append(listOf(LpStructuralColumn(column, one)), listOf(
                scopedRow(3L, 0 to -1L, 3 to -1L, rhs = -3L),
            ), false))
            val changed = assertNotNull(owner.solve())
            assertEquals(3, assertNotNull(changed.float).blocks)
            val before = factory.floatAllowances.size
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))

            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(5L), result.lowerBound)
            assertEquals(1, factory.floatAllowances.size - before)
        }
    }

    @Test
    fun `a component conflict should retain its guarded row and active bound premise`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 5L)
        val y = builder.addVar(0L, 5L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(y), longArrayOf(1L), Relation.GE, 3L, global = false,
            premises = LpRowPremises(intArrayOf(), booleanArrayOf(), longArrayOf(), intArrayOf(7)))
        val source = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        LpScopedSolver(LpExactState(source), componentSplit = true).use { owner ->
            assertTrue(owner.assertBound(y, true, ExactLpSide(ExactLpNumber.of(2L)), 8L))

            val result = assertNotNull(owner.solve())

            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            val support = assertNotNull(result.conflictSupport)
            assertSame(owner.state, support.state)
            val premises = assertNotNull(support.rows.single { it.first == 1 }.second.premises)
            assertEquals(listOf(7), premises.literalEntries())
            assertEquals(8L, support.sides.single { it.column == y && it.upper }.witness)
        }
    }

    @Test
    fun `working scopes and bound pops should restore the source objective`() {
        val x = 0
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val state = LpExactState(
            exactModel(
                listOf(exactColumn(0L, 3L), exactColumn(0L)),
                matrix = listOf(exactEntries(1L)),
                rhs = longArrayOf(2L),
                costs = longArrayOf(1L, 0L),
            ),
        )
        LpScopedSolver(state).use { owner ->
            assertTrue(owner.push())
            assertTrue(owner.assertBound(x, false, ExactLpSide(one), 42L))
            val temporary = LpWorkingModel.overrides(
                owner.state,
                ExactLpObjective(listOf(ExactLpNumber.of(-1L), zero)),
            )
            owner.withWorkingModel(temporary) { scope ->
                assertEquals(BigFraction.ofLong(-2L), assertNotNull(scope.solve()).lowerBound)
            }
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.pop(0))

            assertEquals(BigFraction.ZERO, assertNotNull(owner.solve()).lowerBound)
        }
    }

    @Test
    fun `scoped numerical solve with primal residual drift on updated basis should refactor and recover`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 10L, cost = 1L)
            val y = addVar(0L, 10L, cost = 2L)
            addRow(intArrayOf(x, y), longArrayOf(2L, 1L), Relation.GE, 3L)
            addRow(intArrayOf(x, y), longArrayOf(1L, 3L), Relation.GE, 4L)
        }.build(Sense.MINIMIZE)
        val factory = persistentEngineFactory { request ->
            RevisedSimplex(
                request.model,
                request.cancellation,
                refactorUpdateLimit = request.refactorUpdateLimit,
                iterationLimit = request.iterationLimit,
                workLimit = request.workLimit,
                trackDegeneracy = request.trackDegeneracy,
                basisSolverFactory = { matrix ->
                    val delegate = KotlinBasisSolver(matrix)
                    object : BasisSolver by delegate {
                        override fun solveQuality(
                            rhs: DoubleArray,
                            solution: IndexedVector,
                            transpose: Boolean,
                        ): BasisSolveQuality = BasisSolveQuality(0.0, 0.0)

                        override fun ftran(rhs: IndexedVector, density: Double) {
                            delegate.ftran(rhs, density)
                            if (delegate.updateCount > 0 && !rhs.retainForUpdate && rhs.count > 0) {
                                val drifted = rhs.toDoubleArray()
                                drifted[0] += 1e-5
                                rhs.scatter(drifted)
                            }
                        }
                    }
                },
                pricing = request.pricing,
                scalingOptions = LpScalingOptions(enabled = false),
                feasibilityTolerance = request.feasibilityTolerance,
            )
        }
        val context = LpSolveContext.finite(numerical = true).copy(engineFactory = factory)
        LpScopedSolver(model.authorityState(), context = context, componentSplit = false).use { owner ->
            val point = assertNotNull(assertNotNull(owner.solveFloat()).second)

            assertTrue(point.optimal)
            assertEquals(1.0, point.primal[0], 1e-9)
            assertEquals(1.0, point.primal[1], 1e-9)
            assertEquals(3.0, point.objective, 1e-9)
        }
    }

    private fun mergingAdmission(work: Long): LpComponentAdmission = object : LpComponentAdmission {
        override val ownerMergeWork = work
        override fun accepts(shape: LpComponentShape): Boolean = true
    }
}
