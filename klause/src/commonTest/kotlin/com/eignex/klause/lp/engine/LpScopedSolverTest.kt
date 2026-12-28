package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ArithmeticBudget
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
    fun `empty scope advancement stops charging when admission is exhausted`() {
        val source = LpExactState(scopedLowerBoundModel())
        val budget = ArithmeticBudget(ExecutionControl.Never, 3L)
        val token = ExecutionControl.Never.withAccounting(budget)
        LpScopedSolver(source).use { solver ->
            val advanced = solver.pushToDepth(8, token) { token.charge(1L) }

            assertFalse(advanced)
            assertEquals(3L, budget.spent)
            assertEquals(3L, solver.metrics.editAttempts)
            assertSame(source, solver.state)
        }
    }

    @Test
    fun `zero preparation funding should preserve the source scope during an append`() {
        val source = LpExactState(scopedLowerBoundModel())
        val huge = ExactLpNumber.of(BigFraction.of(BIG_ONE shl 2048, BIG_ONE))
        val row = LpScopedRow(source.rows.lastId + 1L, listOf(0 to huge), huge, exactColumn())

        LpScopedSolver(source).use { owner ->
            assertTrue(owner.prepare())
            owner.restrictPreparation(LpCertificationGrant(0, Long.MAX_VALUE))

            assertFalse(owner.append(row, scoped = false))
            assertSame(source, owner.state)
        }
    }

    @Test
    fun `coarsened owners should reuse an unchanged group after a bound edit`() {
        val state = separateCovers(12, coefficient = 2L).authorityState()
        LpScopedSolver(state, componentSplit = true, componentAdmission = mergingAdmission(13L)).use { owner ->
            assertEquals(3, assertNotNull(assertNotNull(owner.solve()).float).blocks)

            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 0L))
            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(19L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
            assertEquals(2, owner.lastMetrics.componentReuses)
            assertEquals(1, owner.lastMetrics.componentSolves)
        }
    }

    @Test
    fun `a joining row should preserve a separate coarsened owner`() {
        val state = separateCovers(12, coefficient = 2L).authorityState()
        LpScopedSolver(state, componentSplit = true, componentAdmission = mergingAdmission(13L)).use { owner ->
            assertEquals(3, assertNotNull(assertNotNull(owner.solve()).float).blocks)

            assertTrue(owner.append(scopedRow(12L, 0 to -1L, 4 to -1L, rhs = -3L), false))
            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(8L), result.lowerBound)
            assertEquals(2, assertNotNull(result.float).blocks)
            assertEquals(1, owner.lastMetrics.componentReuses)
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
    fun `mixed scalar and local row replacements should retain the live scalar basis`() {
        val state = separateCovers(3, coefficient = 2L).authorityState()
        LpScopedSolver(state, componentSplit = true).use { owner ->
            assertNotNull(owner.solve())
            val before = owner.metrics.preparationRefactorizations

            assertTrue(owner.replaceRows(emptySet(), emptyList(), listOf(
                scopedRow(3L, 0 to -1L, rhs = -3L),
            ), false, assertions = listOf(
                LpBoundAssertion(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L, 0),
            )))
            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(15L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
            assertEquals(1L, owner.metrics.preparationRefactorizations - before)
            assertEquals(0L, owner.metrics.componentScalarCopies)
            assertEquals(1L, owner.metrics.componentScalarAdoptions)
            assertEquals(1, owner.lastMetrics.componentReuses)
        }
    }

    @Test
    fun `a partially reported initial collection should retain its full construction charge`() {
        var children = 0
        val factory = persistentEngineFactory { request ->
            val child = request.production()
            if (++children == 1) return@persistentEngineFactory child
            object : PersistentLpSolver by child {
                override fun prepareLogicals(token: ExecutionControl): Basis? = error("preparation failed")
            }
        }
        val state = separateCovers(2, coefficient = 2L).authorityState()
        LpScopedSolver(state, context = LpSolveContext(factory), componentSplit = true).use { owner ->
            assertFailsWith<IllegalStateException> { owner.prepare() }

            assertEquals(2, children)
            assertEquals(0L, owner.metrics.reservedConstructionWork)
            assertEquals(0L, owner.metrics.constructionWork)
            assertTrue(owner.metrics.measuredPreparationWork > 0L)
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
        val huge = ExactLpNumber.of(BigFraction.of(BIG_ONE shl 2048, BIG_ONE))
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
        val huge = ExactLpNumber.of(BigFraction.of(BIG_ONE shl 2048, BIG_ONE))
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
        val huge = ExactLpNumber.of(BigFraction.of(BIG_ONE shl 2048, BIG_ONE))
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
            assertTrue(owner.push())
            assertTrue(owner.append(scopedRow(2L, 0 to -1L, rhs = -3L), true))

            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(7L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
            assertEquals(2, assertNotNull(result.float).blocks)
            assertEquals(1, owner.lastMetrics.componentSolves)
            assertEquals(1, owner.lastMetrics.componentReuses)
            assertEquals(3, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
            assertTrue(owner.pop(0))
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
        }
    }

    @Test
    fun `new structural columns should allow later reuse of unchanged components`() {
        val source = assertNotNull(separateCovers(3, coefficient = 2L).authoritativeModel())
        LpScopedSolver(LpExactState(source), componentSplit = true).use { owner ->
            assertNotNull(owner.solve())
            val one = ExactLpNumber.of(1L)
            val column = exactColumn(0L, 5L)
            assertTrue(owner.append(listOf(LpStructuralColumn(column, one)), listOf(
                scopedRow(3L, 0 to -1L, 3 to -1L, rhs = -3L),
            ), false))
            val changed = assertNotNull(owner.solve())
            assertEquals(3, assertNotNull(changed.float).blocks)
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))

            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(5L), result.lowerBound)
            assertEquals(2, owner.lastMetrics.componentReuses)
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
    fun `new columns rows and bound assertions should publish in one preparation`() {
        val one = ExactLpNumber.of(1L)
        val column = exactColumn(0L, 5L)
        val row = scopedRow(0L, 0 to -1L, rhs = -1L)
        val empty = exactModel(emptyList(), matrix = emptyList())
        LpScopedSolver(LpExactState(empty)).use { owner ->
            assertTrue(owner.push())

            assertTrue(
                owner.replaceRows(
                    emptySet(),
                    listOf(LpStructuralColumn(column, one)),
                    listOf(row),
                    true,
                    assertions = listOf(LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(3L)), 0L, 1)),
                ),
            )

            assertEquals(BigFraction.ofLong(3L), assertNotNull(owner.solve()).lowerBound)
            assertEquals(1L, owner.metrics.preparationAttempts)
            assertTrue(owner.pop(0))
            assertEquals(BigFraction.ZERO, assertNotNull(owner.solve()).lowerBound)
            assertEquals(1L, owner.metrics.createdOwners)
        }
    }

    @Test
    fun `an invalid bound in a structural batch should preserve the original authority`() {
        val source = singleRowLp(longArrayOf(1L), Relation.GE, 1L) { addVar(0L, 3L, cost = 1L) }
        val row = scopedRow(1L, 0 to -1L, rhs = -2L)
        LpScopedSolver(source.authorityState()).use { owner ->
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.push())
            val before = owner.state
            val preparations = owner.metrics.preparationAttempts

            assertFalse(
                owner.replaceRows(
                    setOf(0L),
                    emptyList(),
                    listOf(row),
                    true,
                    assertions = listOf(LpBoundAssertion(2, false, ExactLpSide(ExactLpNumber.of(2L)), 0L, 0)),
                ),
            )

            assertSame(before, owner.state)
            assertEquals(preparations, owner.metrics.preparationAttempts)
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
        }
    }

    @Test
    fun `mixed row lifetimes should prepare once and keep a permanent definition through pop`() {
        val source = LpBuilder().apply { addVar(0L, 3L, cost = 1L) }.build(Sense.MINIMIZE)
        val rows = listOf(scopedRow(0L, 0 to -1L, rhs = -1L), scopedRow(1L, 0 to -1L, rhs = -2L))
        LpScopedSolver(source.authorityState()).use { owner ->
            assertEquals(BigFraction.ZERO, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.push())

            assertTrue(owner.replaceRows(emptySet(), emptyList(), rows, true, permanentRows = setOf(0L)))

            assertEquals(BigFraction.ofLong(2L), assertNotNull(owner.solve()).lowerBound)
            assertEquals(2L, owner.metrics.createdOwners)
            assertTrue(owner.pop(0))
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.state.rows.row(0).active)
            assertFalse(owner.state.rows.row(1).active)
            assertTrue(owner.compact())
            assertEquals(1, owner.state.model.m)
        }
    }

    @Test
    fun `failed adoption should not reuse a prior work stop`() {
        val state = LpExactState(scopedLowerBoundModel())
        var reject = false
        val factory = rejectingEngineFactory { reject }
        LpScopedSolver(state, context = LpSolveContext(engineFactory = factory)).use { owner ->
            owner.withWorkingModel(LpWorkingModel.overrides(state)) { scope ->
                val first = assertNotNull(scope.solveFloat(allowance = LpFloatAllowance(1L, 100)))
                assertNull(first.second)
                assertEquals(LpFloatTermination.WORK, scope.lastFloatTermination)
                val spent = scope.metrics.solves
                reject = true

                assertNull(scope.solveFloat())

                assertNull(scope.lastFloatTermination)
                assertEquals(spent, scope.metrics.solves)
            }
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
    fun `a published replacement should stay accepted and clear solve metrics when old owner cleanup throws`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(
            listOf(exactColumn(0L, 2L), exactColumn(0L)),
            matrix = listOf(exactEntries(-1L)),
            rhs = longArrayOf(-1L),
            costs = longArrayOf(1L, 0L),
        )
        val cleanup = IllegalStateException("old owner cleanup failure")
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
            object : PersistentLpSolver by delegate {
                override fun close() {
                    delegate.close()
                    if (request.model.m == 1) throw cleanup
                }
            }
        }
        LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { solver ->
            assertNotNull(solver.solve())
            assertTrue(solver.lastMetrics.workOps > 0L)
            val row = LpScopedRow(2, listOf(0 to one), one, exactColumn())

            val failure = assertFailsWith<IllegalStateException> { solver.append(row, false) }

            assertSame(cleanup, failure)
            assertEquals(listOf(0L, 2L), solver.state.rows.entries().map { it.id })
            assertNull(solver.lastResult)
            assertEquals(LpSolveMetrics(), solver.lastMetrics)
            assertEquals(1L, solver.metrics.editSuccesses)
            assertEquals(BigFraction.ONE, assertNotNull(solver.solve()).lowerBound)
        }
    }

    @Test
    fun `an appended row conflict should cancel structural coefficients and preserve guarded proof after pop`() {
        val source = exactModel(listOf(exactColumn()))
        LpScopedSolver(LpExactState(source)).use { solver ->
            assertTrue(solver.append(scopedRow(2, 0 to 1L, rhs = 0L, metadata = guardedRow(41)), false))
            assertTrue(solver.push())
            assertTrue(solver.append(scopedRow(3, 0 to -1L, rhs = -1L, metadata = guardedRow(42)), true))

            val result = assertNotNull(solver.solve())

            assertTrue(solver.pop(0))
            assertTrue(solver.compact())

            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            val proof = assertNotNull(result.rationalConflict)
            val support = assertNotNull(result.conflictSupport)
            assertEquals(setOf(0, 1), proof.rows.toSet())
            assertEquals(
                setOf(41, 42),
                support.rows.map { assertNotNull(it.second.premises).literalEntries().single() }.toSet(),
            )
            assertEquals(listOf(2L, 3L), support.state.rows.entries().map { it.id })
            assertTrue(checkedLpConflict(assertNotNull(support.state.toWorkingModel()), proof))
        }
    }

    @Test
    fun `explicit deactivation of strict sides should permit the exact boundary witness`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        LpScopedSolver(LpExactState(source)).use { solver ->
            assertTrue(
                solver.append(
                    LpScopedRow(
                        4,
                        listOf(0 to one),
                        one,
                        ExactLpColumn(ExactLpBounds(upper = ExactLpSide(one, strict = true))),
                    ),
                    scoped = false,
                ),
            )
            assertEquals(LpVerdict.FEASIBLE, assertNotNull(solver.solve()).verdict)

            assertTrue(solver.deactivate(4))
            val result = assertNotNull(solver.solve())

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            assertEquals(listOf(BigFraction.ZERO), result.exactPrimal)
            assertTrue(assertNotNull(result.bound?.support).rows.isEmpty())
        }
    }

    @Test
    fun `a logical objective should be explicitly removed before row lifetime ends`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val bounds = ExactLpBounds(ExactLpSide(zero), ExactLpSide(one))
        val source = exactModel(listOf(ExactLpColumn(bounds)))
        LpScopedSolver(LpExactState(source)).use { solver ->
            assertTrue(solver.push())
            assertTrue(solver.append(LpScopedRow(1, listOf(0 to one), one, ExactLpColumn(bounds), cost = one), true))
            val priced = assertNotNull(solver.solve())
            assertEquals(listOf(BigFraction.ONE), priced.exactPrimal)
            assertEquals(BigFraction.ZERO, priced.lowerBound)
            val before = solver.state
            assertFalse(solver.pop(0))
            assertSame(before, solver.state)
            assertSame(priced, solver.lastResult)

            assertTrue(solver.replaceObjective(ExactLpObjective(listOf(one, zero))))
            assertTrue(solver.pop(0))
            assertTrue(solver.compact())

            val result = assertNotNull(solver.solve())
            assertEquals(listOf(BigFraction.ZERO), result.exactPrimal)
            assertEquals(BigFraction.ZERO, result.lowerBound)
            assertEquals(1L, solver.metrics.editDeclines)
        }
    }

    @Test
    fun `failed append preparation should close staged owners and preserve the current solve`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        for (failure in listOf("singular", "arithmetic", "unexpected")) {
            var fail = false
            var closes = 0
            val factory = persistentEngineFactory { request ->
                val delegate = RevisedSimplex(
                    request.model,
                    request.cancellation,
                    pricing = request.pricing,
                    basisSolverFactory = { matrix ->
                        val factors = KotlinBasisSolver(matrix)
                        object : BasisSolver by factors {
                            private fun singular(): Boolean {
                                if (!fail) return false
                                when (failure) {
                                    "arithmetic" -> throw BasisArithmeticException("injected preparation")
                                    "unexpected" -> error("injected preparation")
                                }
                                return true
                            }

                            override fun refactorize(basicIndex: IntArray): Boolean =
                                !singular() && factors.refactorize(basicIndex)

                            override fun refactorizeRepairing(
                                basicIndex: IntArray,
                                control: BasisRepairControl,
                            ): BasisRepair? =
                                if (singular()) null else factors.refactorizeRepairing(basicIndex, control)
                        }
                    },
                )
                object : PersistentLpSolver by delegate {
                    override fun close() {
                        closes++
                        delegate.close()
                    }
                }
            }
            LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { solver ->
                val original = assertNotNull(solver.solve())
                val before = solver.state
                fail = true
                val row = LpScopedRow(1, listOf(0 to one), zero, exactColumn())
                if (failure == "unexpected") {
                    assertFailsWith<IllegalStateException> { solver.append(row, true) }
                } else {
                    assertFalse(solver.append(row, true))
                }
                assertSame(before, solver.state)
                assertSame(original, solver.lastResult)
                assertEquals(1L, solver.metrics.preparationDeclines)
                assertEquals(1, closes)
            }
        }
    }

    @Test
    fun `failed compaction staging or reduced build should preserve tombstones and the live owner`() {
        val source = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn()),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
            costs = longArrayOf(1L, 0L),
        )
        for (failureOffset in listOf(1, 2)) {
            var builds = 0
            var failAt = -1
            val factory = persistentEngineFactory { request ->
                val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
                object : PersistentLpSolver by delegate {
                    override fun prepareLogicals(token: ExecutionControl): Basis? =
                        if (++builds == failAt) null else delegate.prepareLogicals(token)
                }
            }
            LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { solver ->
                assertNotNull(solver.solve())
                assertTrue(solver.deactivate(0))
                val before = solver.state
                failAt = builds + failureOffset

                assertFalse(solver.compact())

                assertSame(before, solver.state)
                assertEquals(1L, solver.metrics.currentOwners)
                assertEquals(1, solver.metrics.retainedRows)
                assertEquals(0, solver.metrics.activeRows)
                assertEquals(1L, solver.metrics.preparationDeclines)
                assertEquals(listOf(BigFraction.ZERO), assertNotNull(solver.solve()).exactPrimal)
                failAt = -1
                assertTrue(solver.compact())
                assertEquals(0, solver.state.model.m)
            }
        }
    }

    @Test
    fun `resource and adoption declines should be atomic and cancelled solves should withhold committed assertions`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        var reject = false
        val factory = rejectingEngineFactory { reject }
        LpScopedSolver(
            LpExactState(source),
            context = LpSolveContext(engineFactory = factory),
            maxRetainedRows = 0,
        ).use { solver ->
            val original = assertNotNull(solver.solve())
            val before = solver.state
            assertFalse(solver.append(LpScopedRow(0, emptyList(), zero, exactColumn()), false))
            assertSame(before, solver.state)
            reject = true
            assertFalse(solver.assertBound(0, false, ExactLpSide(one), 1))
            assertSame(before, solver.state)
            assertSame(original, solver.lastResult)
            reject = false
            assertTrue(solver.assertBound(0, false, ExactLpSide(one), 1))

            assertNull(solver.solve(token = ExecutionControl { true }))

            assertNull(solver.lastResult)
            assertEquals(1L, solver.state.assertions.single().witness)
            assertEquals(listOf(BigFraction.ONE), assertNotNull(solver.solve()).exactPrimal)
            assertEquals(2L, solver.metrics.editDeclines)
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
                    override fun solve(warm: Basis?, allowance: LpFloatAllowance?): FloatLpResult? = null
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

    private fun mergingAdmission(work: Long): LpComponentAdmission = object : LpComponentAdmission {
        override val ownerMergeWork = work
        override fun accepts(shape: LpComponentShape): Boolean = true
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

internal fun scopedLowerBoundModel(): ExactLpModel = exactModel(
    listOf(exactColumn(0L, 10L), exactColumn(0L)),
    matrix = listOf(exactEntries(-1L)),
    rhs = longArrayOf(-1L),
    costs = longArrayOf(1L, 0L),
)
