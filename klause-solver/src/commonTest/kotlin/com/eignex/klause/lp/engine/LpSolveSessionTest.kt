package com.eignex.klause.lp.engine

import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpSolveSessionTest {
    @Test
    fun `retained solves should continue exact pivots under an extended caller allowance`() {
        val model = singleRealRowLp(doubleArrayOf(1.0), Relation.EQ, 1.0) {
            addRealVar(0.0, 2.0)
        }.authorityWorkingModel()
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override val solvedExactState: LpExactState? = null
                override fun solve(warm: Basis?): FloatLpResult? = null
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                override fun continuationBasis(model: LpModel) =
                    Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC))
            }
        }
        LpSolveSession(LpSolveContext(engineFactory = factory), componentSplit = false).use { owner ->
            val limits = ExactContinuationLimits(maxPivots = 0)
            val paused = owner.openSolve(model, continuationLimits = limits).complete()
            val repeated = owner.openSolve(model, continuationLimits = limits).complete()
            val completed = owner.openSolve(model, continuationLimits = limits.copy(maxPivots = 1)).complete()

            assertEquals(ContinuationDecline.PIVOTS, assertNotNull(paused.continuation).decline)
            assertEquals(ContinuationDecline.PIVOTS, assertNotNull(repeated.continuation).decline)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, completed.verdict)
            assertEquals(listOf(BigFraction.ONE), assertNotNull(completed.witness).primal)
            assertTrue(assertNotNull(completed.continuation).resumed)
        }
    }

    @Test
    fun `float-only cursors should pause after spending work on a stopped solve`() {
        val model = ownerModel(upper = 5.0)
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun solve(warm: Basis?): FloatLpResult? {
                    delegate.solve(warm)
                    return null
                }
            }
        }
        val sink = LpStatsSink()

        LpSolveSession(LpSolveContext(factory, numericalDeductions = true), componentSplit = false).use { owner ->
            owner.openSolveFloat(model, ExecutionControl.Never, sink.certificationObserver(LpRoute.STANDALONE),
                { error("a stopped solve supplies no point") }).use { cursor ->
                assertIs<WorkStep.Paused>(cursor.advance(1L))
                assertTrue(sink.standaloneWork > 0L)

                assertNull(assertIs<WorkStep.Completed<FloatLpResult?>>(cursor.advance()).value)
            }
        }
    }

    @Test
    fun `float-only cursors should resume without certifying a refused optimum`() {
        val model = ownerModel(upper = 5.0)
        var proposals = 0
        val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ ->
            error("float-only completion must not certify")
        }, numericalDeductions = true)

        LpSolveSession(context, componentSplit = false).use { owner ->
            owner.openSolveFloat(model, ExecutionControl.Never, null, {
                proposals++
                false
            }).use { cursor ->
                var step = cursor.advance(1L)
                assertIs<WorkStep.Paused>(step)
                repeat(64) { if (step is WorkStep.Paused) step = cursor.advance(1L) }

                assertNull(assertIs<WorkStep.Completed<FloatLpResult?>>(step).value)
            }
        }
        assertEquals(1, proposals)
    }

    @Test
    fun `paused solve work should be charged once before certification`() {
        for (split in listOf(false, true)) {
            val model = separateRowsModel(1.0, 2.0)
            val baseline = LpStatsSink(LpRoute.STANDALONE)
            val expected = LpSolveSession(componentSplit = split).use { owner ->
                owner.openSolve(model, observer = baseline.certificationObserver()).complete()
            }
            val sink = LpStatsSink(LpRoute.STANDALONE)

            LpSolveSession(componentSplit = split).use { owner ->
                owner.openSolve(model, observer = sink.certificationObserver()).use { cursor ->
                    var step = cursor.advance(1L)
                    assertIs<WorkStep.Paused>(step)
                    assertTrue(sink.standaloneWork > 0L)
                    assertEquals(0.0, sink.snapshot().standalonePasses.sum + sink.snapshot().componentPasses.sum)
                    var pauses = 0
                    while (step is WorkStep.Paused && pauses++ < 64) step = cursor.advance(1L)
                    val actual = assertIs<WorkStep.Completed<CertifiedLpResult>>(step).value

                    assertEquals(expected.verdict, actual.verdict)
                    assertEquals(baseline.standaloneWork, sink.standaloneWork)
                    assertEquals(baseline.snapshot().standalonePasses, sink.snapshot().standalonePasses)
                    assertEquals(baseline.snapshot().componentPasses, sink.snapshot().componentPasses)
                }
            }
        }
    }

    @Test
    fun `retained fractional equalities should reject a rounded product`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.EQ, 0.1)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(0.1), Relation.EQ, 0.010000000000000002)
        val model = assertNotNull(builder.build(Sense.MINIMIZE).authorityState().ownerWorkingModel())
        val fresh = solveAndCertify(model)

        LpSolveSession().use { owner ->
            val actual = owner.openSolve(model).complete()

            assertEquals(LpVerdict.INFEASIBLE, fresh.verdict)
            assertEquals(
                fresh.verdict,
                actual.verdict,
                "continuation=${actual.continuation}, refinement=${actual.refinement}",
            )
        }
    }

    @Test
    fun `solve failures should preserve the primary error and retire owned factors`() {
        val model = ownerModel(upper = 2.0)
        val primary = IllegalArgumentException("solve")
        val cleanup = IllegalStateException("close")
        var closed = 0
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun solve(warm: Basis?): FloatLpResult? = throw primary
                override fun close() {
                    closed++
                    delegate.close()
                    throw cleanup
                }
            }
        }
        val owner = LpSolveSession(LpSolveContext(factory))

        val failure = assertFailsWith<IllegalArgumentException> { owner.openSolve(model).complete() }
        owner.close()

        assertSame(primary, failure)
        assertEquals(listOf(cleanup), failure.suppressedExceptions)
        assertEquals(1, closed)
    }

    @Test
    fun `retained solves should match fresh proofs across bounds and pops`() {
        for (split in listOf(false, true)) {
            val trail = LpBoundTrail(assertNotNull(separateRowsModel(1.0, 1.0).authoritativeModel()))
            val factory = RecordingLpEngineFactory()
            LpSolveSession(LpSolveContext(factory), componentSplit = split).use { owner ->
                assertEquals(
                    BigFraction.ofLong(2L),
                    owner.openSolve(assertNotNull(trail.state.ownerWorkingModel())).complete().lowerBound,
                )
                assertTrue(trail.push())
                assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
                for (depth in listOf(1, 0)) {
                    if (depth < 1) assertTrue(trail.pop(depth))
                    val model = assertNotNull(trail.state.ownerWorkingModel())
                    val actual = owner.openSolve(model).complete()
                    val fresh = solveAndCertify(model, componentSplit = split)

                    assertEquals(fresh.verdict, actual.verdict)
                    assertEquals(fresh.lowerBound, actual.lowerBound)
                    assertEquals(fresh.exactPrimal, actual.exactPrimal)
                    val actualFloat = assertNotNull(actual.float)
                    assertSame(trail.state, actualFloat.exactState)
                    assertEquals(0, actualFloat.refactorizations)
                    assertTrue(actualFloat.warmStarted)
                }
            }
            assertEquals(if (split) 2 else 1, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
            assertEquals(if (split) 1 else 0, factory.calls.count { it.kind == EngineConstruction.COMPONENT })
            assertEquals(0, factory.calls.count { it.kind == EngineConstruction.GENERAL })
        }
    }

    @Test
    fun `release should retire factors and permit a fresh numerical lifetime`() {
        val model = ownerModel(upper = 2.0, cost = 1.0)
        var opened = 0
        var closed = 0
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            opened++
            object : PersistentLpSolver by delegate {
                override fun close() {
                    closed++
                    delegate.close()
                }
            }
        }
        val owner = LpSolveSession(LpSolveContext(factory))
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, owner.openSolve(model).complete().verdict)
        owner.releaseSolvers()
        assertEquals(1, closed)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, owner.openSolve(model).complete().verdict)
        owner.close()
        owner.close()

        assertEquals(2, opened)
        assertEquals(opened, closed)
        assertFailsWith<IllegalStateException> { owner.openSolve(model).complete() }
    }

    @Test
    fun `session bound certification should follow the solve work limit`() {
        val source = exactModel(
            listOf(
                exactColumn(integral = false),
                exactColumn(0L, 1L, integral = false),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(3L, -1L), exactEntries(3L, 3L)),
            rhs = longArrayOf(3L, -1L),
            costs = longArrayOf(0L, -1L, 0L, 0L),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val optimal = LpSolveSession().use { session ->
            val result = session.openSolve(model, claim = LpClaim.BOUND).complete()
            assertEquals(BigFraction.ZERO, assertNotNull(result.bound).value)
            assertNotNull(result.float)
        }
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override val solvedExactState: LpExactState? get() = request.model.exactState
                override fun solve(warm: Basis?): FloatLpResult = optimal
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult = optimal
                override val lastMetrics: LpSolveMetrics get() = LpSolveMetrics(workOps = 50L)
            }
        }

        LpSolveSession(LpSolveContext(factory)).use { session ->
            val starved = session.openSolve(model, workLimit = 50L, claim = LpClaim.BOUND).complete()
            assertEquals(LpVerdict.INDETERMINATE, starved.verdict)
            assertNull(starved.bound)

            val funded = session.openSolve(model, workLimit = 50_000L, claim = LpClaim.BOUND).complete()
            assertEquals(LpVerdict.CERTIFIED_BOUND, funded.verdict)
            assertEquals(BigFraction.ZERO, assertNotNull(funded.bound).value)
        }
    }

    // x >= 1 for one continuous column on [0, upper].
    private fun ownerModel(upper: Double, cost: Double = 0.0): LpModel =
        assertNotNull(singleRealRowLp(doubleArrayOf(1.0), Relation.GE, 1.0) {
            addRealVar(0.0, upper, cost = cost)
        }.authorityState().ownerWorkingModel())

    // One continuous column of cost 1 on [0, 5] for every bound, each at least that bound by a row of its own.
    private fun separateRowsModel(vararg bounds: Double): LpModel = assertNotNull(LpBuilder().apply {
        repeat(bounds.size) { addRealVar(0.0, 5.0, cost = 1.0) }
        for ((column, bound) in bounds.withIndex()) {
            addRealRow(intArrayOf(column), doubleArrayOf(1.0), Relation.GE, bound)
        }
    }.build(Sense.MINIMIZE).authorityState().ownerWorkingModel())
}
