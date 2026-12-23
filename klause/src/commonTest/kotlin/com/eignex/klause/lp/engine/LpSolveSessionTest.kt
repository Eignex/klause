package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.util.ExecutionControl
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
        val source = LpBuilder().apply {
            addRealVar(0.0, 2.0)
            addRealRow(intArrayOf(0), doubleArrayOf(1.0), Relation.EQ, 1.0)
        }.build(Sense.MINIMIZE)
        val model = assertNotNull(LpExactState(assertNotNull(source.authoritativeModel())).toWorkingModel())
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(model, cancellation,
                    refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing)
                return object : PersistentLpSolver by delegate {
                    override val solvedExactState: LpExactState? = null
                    override fun solve(warm: Basis?): FloatLpResult? = null
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                    override fun continuationBasis(model: LpModel) =
                        Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC))
                }
            }
        }
        LpSolveSession(LpSolveContext(engineFactory = factory), componentSplit = false).use { owner ->
            val limits = ExactContinuationLimits(maxPivots = 0)
            val paused = owner.solve(model, continuationLimits = limits)
            val repeated = owner.solve(model, continuationLimits = limits)
            val completed = owner.solve(model, continuationLimits = limits.copy(maxPivots = 1))

            assertEquals(ContinuationDecline.PIVOTS, assertNotNull(paused.continuation).decline)
            assertEquals(ContinuationDecline.PIVOTS, assertNotNull(repeated.continuation).decline)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, completed.verdict)
            assertEquals(listOf(BigFraction.ONE), assertNotNull(completed.witness).primal)
            assertTrue(assertNotNull(completed.continuation).resumed)
        }
    }

    @Test
    fun `float-only cursors should pause after spending work on a stopped solve`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 5.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        val model = assertNotNull(LpExactState(assertNotNull(
            builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel())
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                refactorUpdateLimit: Int,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(model, cancellation,
                    refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing)
                return object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? {
                        delegate.solve(warm)
                        return null
                    }
                }
            }
        }
        val sink = LpStatsSink()

        LpSolveSession(LpSolveContext(factory), componentSplit = false).use { owner ->
            owner.openSolveFloat(model, ExecutionControl.Never, sink.certificationObserver(LpRoute.STANDALONE),
                { error("a stopped solve supplies no point") }, 0.0).use { cursor ->
                assertIs<LpSolveStep.Paused>(cursor.advance(1L))
                assertTrue(sink.standaloneWork > 0L)

                assertNull(assertIs<LpSolveStep.Completed<FloatLpResult?>>(cursor.advance()).value)
            }
        }
    }

    @Test
    fun `float-only cursors should resume without certifying a refused optimum`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 5.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        val model = assertNotNull(LpExactState(assertNotNull(
            builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel())
        var proposals = 0
        val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ ->
            error("float-only completion must not certify")
        })

        LpSolveSession(context, componentSplit = false).use { owner ->
            owner.openSolveFloat(model, ExecutionControl.Never, null, {
                proposals++
                false
            }, 0.0).use { cursor ->
                var step = cursor.advance(1L)
                assertIs<LpSolveStep.Paused>(step)
                repeat(64) { if (step is LpSolveStep.Paused) step = cursor.advance(1L) }

                assertNull(assertIs<LpSolveStep.Completed<FloatLpResult?>>(step).value)
            }
        }
        assertEquals(1, proposals)
    }

    @Test
    fun `query observations should capture exact bounds before retained solves`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 5.0, cost = 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val captures = ArrayList<ByteArray>()
        val queries = ArrayList<LpQueryObservation>()
        val pricing = LpPricingOptions(tieSeed = 7L)
        val context = LpSolveContext(onQuery = { query ->
            queries += query
            captures += LpExactCapture.capture(assertNotNull(query.model.exactState),
                LpReplaySettings("query", query.pricing.tieSeed, workLimit = query.workLimit), emptyList()).encode()
        })

        LpSolveSession(context, pricing, componentSplit = false).use { owner ->
            assertEquals(BigFraction.ONE,
                owner.solve(assertNotNull(trail.state.ownerWorkingModel()), workLimit = 100_000L).lowerBound)
            assertTrue(trail.push())
            assertTrue(trail.assertBound(x, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
            assertEquals(BigFraction.ofLong(3L),
                owner.solve(assertNotNull(trail.state.ownerWorkingModel()), workLimit = 200_000L).lowerBound)
        }

        assertEquals(listOf(1L, 2L), queries.map { it.sequence })
        assertSame(queries[0].owner, queries[1].owner)
        assertEquals(listOf(false, true), queries.map { it.retained })
        assertEquals(listOf(100_000L, 200_000L), queries.map { it.workLimit })
        assertTrue(queries.all { it.claim == LpClaim.ATTAINED_OPTIMUM && !it.componentSplit })
        assertTrue(queries.all { it.pricing === pricing })
        assertEquals(BigFraction.ZERO,
            assertNotNull(LpExactCapture.decode(captures[0]).initialState.model.column(x).bounds.lower).number.value)
        assertEquals(BigFraction.ofLong(3L),
            assertNotNull(LpExactCapture.decode(captures[1]).initialState.model.column(x).bounds.lower).number.value)
    }

    @Test
    fun `cursor queries should be observed once when numerical work starts`() {
        val builder = LpBuilder()
        repeat(2) {
            val x = builder.addRealVar(0.0, 5.0, cost = 1.0)
            builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        }
        val model = assertNotNull(LpExactState(assertNotNull(
            builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel())
        var observations = 0
        val context = LpSolveContext(onQuery = { observations++ })

        LpSolveSession(context, componentSplit = false).use { owner ->
            owner.openSolve(model).use { cursor ->
                assertEquals(0, observations)
                var step = cursor.advance(1L)
                assertIs<LpSolveStep.Paused>(step)
                var pauses = 0
                while (step is LpSolveStep.Paused && pauses++ < 64) step = cursor.advance(1L)
                assertEquals(LpVerdict.ATTAINED_OPTIMUM,
                    assertIs<LpSolveStep.Completed<CertifiedLpResult>>(step).value.verdict)
            }
        }

        assertEquals(1, observations)
    }

    @Test
    fun `failed query observers should release borrowed views and permit another solve`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 5.0, cost = 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        val model = assertNotNull(LpExactState(assertNotNull(
            builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel())
        val primary = IllegalArgumentException("capture stopped")
        val factory = RecordingLpEngineFactory()
        val queries = ArrayList<LpQueryObservation>()
        val context = LpSolveContext(factory, onQuery = { query ->
            queries += query
            if (query.sequence == 1L) throw primary
        })

        LpSolveSession(context, componentSplit = false).use { owner ->
            assertSame(primary, assertFailsWith<IllegalArgumentException> { owner.solve(model) })
            assertEquals(BigFraction.ONE, owner.solve(model).lowerBound)
        }

        assertEquals(2, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
        for (query in queries) {
            assertFailsWith<IllegalStateException> { query.model }
            assertFailsWith<IllegalStateException> { query.captureBasis() }
        }
    }

    @Test
    fun `component cursors should reuse unchanged child results without resumable support`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 5.0, cost = 1.0)
        val y = builder.addRealVar(0.0, 5.0, cost = 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        builder.addRealRow(intArrayOf(y), doubleArrayOf(1.0), Relation.GE, 2.0)
        val model = assertNotNull(
            LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel(),
        )
        var cold = 0
        var retained = 0
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                refactorUpdateLimit: Int,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? {
                        cold++
                        return delegate.solve(warm)
                    }

                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                        retained++
                        return delegate.resolveBounds(allowance)
                    }
                }
            }
        }

        LpSolveSession(LpSolveContext(factory)).use { owner ->
            repeat(2) {
                owner.openSolve(model).use { cursor ->
                    val result = assertIs<LpSolveStep.Completed<CertifiedLpResult>>(cursor.advance()).value
                    assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
                }
            }
        }

        assertEquals(2, cold)
        assertEquals(0, retained)
    }

    @Test
    fun `paused solve work should be charged once before certification`() {
        for (split in listOf(false, true)) {
            val builder = LpBuilder()
            val x = builder.addRealVar(0.0, 5.0, cost = 1.0)
            val y = builder.addRealVar(0.0, 5.0, cost = 1.0)
            builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
            builder.addRealRow(intArrayOf(y), doubleArrayOf(1.0), Relation.GE, 2.0)
            val model = assertNotNull(
                LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel(),
            )
            val baseline = LpStatsSink(LpRoute.STANDALONE)
            val expected = LpSolveSession(componentSplit = split).use { owner ->
                owner.solve(model, observer = baseline.certificationObserver())
            }
            val sink = LpStatsSink(LpRoute.STANDALONE)

            LpSolveSession(componentSplit = split).use { owner ->
                owner.openSolve(model, observer = sink.certificationObserver()).use { cursor ->
                    var step = cursor.advance(1L)
                    assertIs<LpSolveStep.Paused>(step)
                    assertTrue(sink.standaloneWork > 0L)
                    assertEquals(0.0, sink.snapshot().standalonePasses.sum + sink.snapshot().componentPasses.sum)
                    var pauses = 0
                    while (step is LpSolveStep.Paused && pauses++ < 64) step = cursor.advance(1L)
                    val actual = assertIs<LpSolveStep.Completed<CertifiedLpResult>>(step).value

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
        val model = assertNotNull(
            LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                .ownerWorkingModel(),
        )
        val fresh = solveAndCertify(model)

        LpSolveSession().use { owner ->
            val actual = owner.solve(model)

            assertEquals(LpVerdict.INFEASIBLE, fresh.verdict)
            assertEquals(
                fresh.verdict,
                actual.verdict,
                "continuation=${actual.continuation}, refinement=${actual.refinement}",
            )
        }
    }

    @Test
    fun `retained solves should use a per call work allowance independent of construction`() {
        val model = assertNotNull(
            LpExactState(
                assertNotNull(
                    LpBuilder().apply {
                        val x = addRealVar(0.0, 5.0, cost = 1.0)
                        addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
                    }.build(Sense.MINIMIZE).authoritativeModel(),
                ),
            ).ownerWorkingModel(),
        )
        val allowances = ArrayList<LpFloatAllowance?>()
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                refactorUpdateLimit: Int,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model,
                    cancellation,
                    refactorUpdateLimit,
                    iterationLimit,
                    workLimit,
                    trackDegeneracy,
                    pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                        allowances += allowance
                        return delegate.resolveBounds(allowance)
                    }
                }
            }
        }
        LpSolveSession(LpSolveContext(factory)).use { owner ->
            owner.solve(model, workLimit = 1L)
            val actual = owner.solve(model, workLimit = 1000L)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, actual.verdict)
            assertNotNull(actual.float)
            owner.solve(model, workLimit = 1L)
        }

        assertEquals(listOf<LpFloatAllowance?>(LpFloatAllowance(1000L, 0), LpFloatAllowance(1L, 0)), allowances)
    }

    @Test
    fun `solve failures should preserve the primary error and retire owned factors`() {
        val model = assertNotNull(
            LpExactState(
                assertNotNull(
                    LpBuilder().apply {
                        val x = addRealVar(0.0, 2.0)
                        addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
                    }.build(Sense.MINIMIZE).authoritativeModel(),
                ),
            ).ownerWorkingModel(),
        )
        val primary = IllegalArgumentException("solve")
        val cleanup = IllegalStateException("close")
        var closed = 0
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                refactorUpdateLimit: Int,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model,
                    cancellation,
                    refactorUpdateLimit,
                    iterationLimit,
                    workLimit,
                    trackDegeneracy,
                    pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? = throw primary
                    override fun close() {
                        closed++
                        delegate.close()
                        throw cleanup
                    }
                }
            }
        }
        val owner = LpSolveSession(LpSolveContext(factory))

        val failure = assertFailsWith<IllegalArgumentException> { owner.solve(model) }
        owner.close()

        assertSame(primary, failure)
        assertEquals(listOf(cleanup), failure.suppressedExceptions)
        assertEquals(1, closed)
    }

    @Test
    fun `retained solves should match fresh proofs across bounds and pops`() {
        for (split in listOf(false, true)) {
            val builder = LpBuilder()
            repeat(2) {
                val x = builder.addRealVar(0.0, 5.0, cost = 1.0)
                builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
            }
            val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            val factory = RecordingLpEngineFactory()
            LpSolveSession(LpSolveContext(factory), componentSplit = split).use { owner ->
                assertEquals(
                    BigFraction.ofLong(2L),
                    owner.solve(assertNotNull(trail.state.ownerWorkingModel())).lowerBound,
                )
                assertTrue(trail.push())
                assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
                for (depth in listOf(1, 0)) {
                    if (depth < 1) assertTrue(trail.pop(depth))
                    val model = assertNotNull(trail.state.ownerWorkingModel())
                    val actual = owner.solve(model)
                    val fresh = solveAndCertify(model, componentSplit = split)

                    assertEquals(fresh.verdict, actual.verdict)
                    assertEquals(fresh.lowerBound, actual.lowerBound)
                    assertEquals(fresh.exactPrimal, actual.exactPrimal)
                    assertSame(trail.state, assertNotNull(actual.float).exactState)
                    assertEquals(0, actual.float.refactorizations)
                    assertTrue(actual.float.warmStarted)
                }
            }
            assertEquals(if (split) 2 else 1, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
            assertEquals(if (split) 1 else 0, factory.calls.count { it.kind == EngineConstruction.COMPONENT })
            assertEquals(0, factory.calls.count { it.kind == EngineConstruction.GENERAL })
        }
    }

    @Test
    fun `release should retire factors and permit a fresh numerical lifetime`() {
        val model = assertNotNull(
            LpExactState(
                assertNotNull(
                    LpBuilder().apply {
                        val x = addRealVar(0.0, 2.0, cost = 1.0)
                        addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
                    }.build(Sense.MINIMIZE).authoritativeModel(),
                ),
            ).ownerWorkingModel(),
        )
        var opened = 0
        var closed = 0
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                refactorUpdateLimit: Int,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model,
                    cancellation,
                    refactorUpdateLimit,
                    iterationLimit,
                    workLimit,
                    trackDegeneracy,
                    pricing,
                )
                opened++
                return object : PersistentLpSolver by delegate {
                    override fun close() {
                        closed++
                        delegate.close()
                    }
                }
            }
        }
        val owner = LpSolveSession(LpSolveContext(factory))
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, owner.solve(model).verdict)
        owner.releaseSolvers()
        assertEquals(1, closed)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, owner.solve(model).verdict)
        owner.close()
        owner.close()

        assertEquals(2, opened)
        assertEquals(opened, closed)
        assertFailsWith<IllegalStateException> { owner.solve(model) }
    }

    @Test
    fun `session bound certification should follow the solve work limit`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val three = ExactLpNumber.of(3L)
        val minusOne = ExactLpNumber.of(-1L)
        val source = ExactLpModel(
            listOf(
                listOf(ExactLpEntry(0, three), ExactLpEntry(1, minusOne)),
                listOf(ExactLpEntry(0, three), ExactLpEntry(1, three)),
            ),
            listOf(three, minusOne),
            listOf(
                ExactLpColumn(ExactLpBounds(), integral = false),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(one)), integral = false),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false),
            ),
            listOf(ExactLpRow(), ExactLpRow()),
            ExactLpObjective(listOf(zero, minusOne, zero, zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val optimal = LpSolveSession().use { session ->
            val result = session.solve(model, claim = LpClaim.BOUND)
            assertEquals(BigFraction.ZERO, assertNotNull(result.bound).value)
            assertNotNull(result.float)
        }
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override val solvedExactState: LpExactState? get() = model.exactState
                    override fun solve(warm: Basis?): FloatLpResult = optimal
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult = optimal
                    override val lastMetrics: LpSolveMetrics get() = LpSolveMetrics(workOps = 50L)
                }
            }
        }

        LpSolveSession(LpSolveContext(factory)).use { session ->
            val starved = session.solve(model, workLimit = 50L, claim = LpClaim.BOUND)
            assertEquals(LpVerdict.INDETERMINATE, starved.verdict)
            assertNull(starved.bound)

            val funded = session.solve(model, workLimit = 50_000L, claim = LpClaim.BOUND)
            assertEquals(LpVerdict.CERTIFIED_BOUND, funded.verdict)
            assertEquals(BigFraction.ZERO, assertNotNull(funded.bound).value)
        }
    }
}
