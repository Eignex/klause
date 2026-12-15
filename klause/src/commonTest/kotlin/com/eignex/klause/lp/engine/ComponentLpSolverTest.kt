package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ComponentLpSolverTest {
    @Test
    fun `a stopped component construction should retire its existing children`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val model = builder.build(Sense.MINIMIZE)
        var stopped = false
        var constructed = 0
        var closed = 0

        val owner = componentLpSolverOrNull(model, ExecutionControl { stopped }) { part, _ ->
            val child = newLpSolver(part, componentSplit = false)
            constructed++
            stopped = true
            object : LpSolver by child {
                override fun close() {
                    closed++
                    child.close()
                }
            }
        }

        assertNull(owner)
        assertEquals(1, constructed)
        assertEquals(constructed, closed)
    }

    @Test
    fun `appended rows should reject any edit to the existing matrix`() {
        for (change in 0..2) {
            val builder = LpBuilder()
            repeat(3) {
                val column = builder.addVar(0L, 5L, cost = 1L)
                builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
            }
            val base = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
            val state = LpExactState(base)
            val altered = ExactLpModel(
                List(base.n) { column ->
                    if (column != 0) base.columnEntries(column) else when (change) {
                        0 -> emptyList()
                        1 -> listOf(ExactLpEntry(0, ExactLpNumber.of(3L)))
                        else -> base.columnEntries(column) + ExactLpEntry(1, ExactLpNumber.of(1L))
                    }
                },
                List(base.m) { base.rhs(it) }, List(base.numVars) { base.column(it) },
                List(base.m) { base.row(it) }, base.objective,
            )
            val next = LpBoundTrail(altered)
            assertTrue(next.append(LpScopedRow(3L, listOf(2 to ExactLpNumber.of(-1L)), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L))))), false))
            assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
                val before = assertNotNull(owner.solve())

                val accepted = owner.appendLocalRows(next.state, ExecutionControl.Never, 0L) { model, token, work ->
                    newPersistentLpSolver(model, cancellation = token, workLimit = work)
                }
                val after = assertNotNull(owner.solve())

                assertFalse(accepted)
                assertSame(state, after.exactState)
                assertEquals(before.objective, after.objective, 1e-8)
            }
        }
    }

    @Test
    fun `cancellation before publication leaves the scalar owner usable`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val next = LpBoundTrail(state)
        val zero = ExactLpNumber.of(0L)
        assertTrue(next.assertBound(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))
        assertTrue(next.append(LpScopedRow(3L, listOf(0 to ExactLpNumber.of(-1L)), ExactLpNumber.of(-3L),
            ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))
        var cancelled = false

        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            val original = assertNotNull(owner.solve())
            val accepted = owner.appendLocalRows(next.state, ExecutionControl { cancelled }, 100_000L,
                adoptScalars = { source, previous, target, token, staging ->
                    val adoption = assertNotNull(ProductionLpEngineFactory.prepareScalarAdoption(
                        source, previous, target, token, staging,
                    ))
                    cancelled = true
                    adoption
                }) { model, token, work ->
                newPersistentLpSolver(model, cancellation = token, workLimit = work)
            }

            assertFalse(accepted)
            assertEquals(1L, owner.lastMetrics.componentScalarStages)
            assertEquals(0L, owner.lastMetrics.componentScalarAdoptions)
            val result = assertNotNull(owner.solve())
            assertSame(state, result.exactState)
            assertEquals(original.objective, result.objective, 1e-8)
        }
    }

    @Test
    fun `cancelling a scalar fork should preserve the unpublished collection`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        var cancelled = false
        var closed = 0
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            val original = assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            assertTrue(next.assertBound(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))
            assertTrue(next.append(LpScopedRow(3L, listOf(0 to ExactLpNumber.of(-1L)), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L))))), false))

            val accepted = owner.appendLocalRows(next.state, ExecutionControl { cancelled }, 100_000L,
                fork = { source, previous, target, warm, token, staging ->
                    ProductionLpEngineFactory.newScalarFork(source, previous, target, warm, token, staging,
                        LpPricingOptions())?.let { prepared ->
                        LpScalarFork {
                            val child = prepared.create()
                            cancelled = true
                            object : PersistentLpSolver by child {
                                override fun close() {
                                    closed++
                                    child.close()
                                }
                            }
                        }
                    }
                }) { model, token, work ->
                newPersistentLpSolver(model, cancellation = token, workLimit = work)
            }
            cancelled = false
            val repeated = assertNotNull(owner.solve())

            assertFalse(accepted)
            assertEquals(1, closed)
            assertEquals(original.objective, repeated.objective, 1e-8)
            assertEquals(3, owner.lastMetrics.componentReuses)
        }
    }

    @Test
    fun `a joining row and a separate bound edit should retain the unaffected child`() {
        val builder = LpBuilder()
        repeat(4) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val factory = RecordingLpEngineFactory()
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()),
            factory = factory)).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            assertTrue(next.assertBound(2, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))
            val zero = ExactLpNumber.of(0L)
            val minus = ExactLpNumber.of(-1L)
            assertTrue(next.append(LpScopedRow(4L, listOf(0 to minus, 1 to minus), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))

            assertTrue(owner.appendLocalRows(next.state, ExecutionControl.Never, 0L) { model, token, work ->
                newPersistentLpSolver(model, cancellation = token, workLimit = work, factory = factory)
            })
            val raw = assertNotNull(owner.solve())
            val result = certifyLpResult(assertNotNull(next.state.ownerWorkingModel()), owner, raw)

            assertEquals(BigFraction.ofLong(15L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
            assertEquals(3, raw.blocks)
            assertEquals(1, owner.lastMetrics.componentReuses)
            assertEquals(2, owner.lastMetrics.componentSolves)
            assertEquals(6, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
        }
    }

    @Test
    fun `stored zeros in appended rows should preserve an independent child`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val zero = ExactLpNumber.of(0L)
        val slack = ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))
        val minus = ExactLpNumber.of(-1L)
        val added = listOf(
            LpScopedRow(3L, listOf(0 to minus), ExactLpNumber.of(-2L), slack),
            LpScopedRow(4L, listOf(0 to minus, 1 to zero), ExactLpNumber.of(-3L), slack),
        )
        val owner = assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(trail.state.ownerWorkingModel())))
        owner.use {
            assertNotNull(it.solve())
            assertTrue(trail.append(emptyList(), added, scoped = false))

            assertTrue(it.appendLocalRows(trail.state, ExecutionControl.Never, 0L) { model, token, work ->
                newPersistentLpSolver(model, cancellation = token, workLimit = work)
            })
            val result = assertNotNull(it.solve())

            assertEquals(3, result.blocks)
            assertEquals(2, it.lastMetrics.componentReuses)
            assertEquals(BigFraction.ofLong(4L), assertNotNull(it.exactBound()).value)
        }
    }

    @Test
    fun `throwing child construction should retain its staging attempt`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            val zero = ExactLpNumber.of(0L)
            val minus = ExactLpNumber.of(-1L)
            assertTrue(next.append(LpScopedRow(3L, listOf(0 to minus, 1 to minus), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))

            assertFailsWith<IllegalStateException> {
                owner.appendLocalRows(next.state, ExecutionControl.Never, 0L) { _, _, _ ->
                    error("construction failed")
                }
            }

            assertEquals(1L, owner.lastMetrics.componentJoinStages)
            assertEquals(0L, owner.lastMetrics.componentScalarStages)
            assertEquals(0L, owner.lastMetrics.componentRowStages)
        }
    }

    @Test
    fun `throwing preparation without a construction report should retain its reserved charge`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            val zero = ExactLpNumber.of(0L)
            val minus = ExactLpNumber.of(-1L)
            assertTrue(next.append(LpScopedRow(3L, listOf(0 to minus, 1 to minus), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))

            assertFailsWith<IllegalStateException> {
                owner.appendLocalRows(next.state, ExecutionControl.Never, 0L) { model, token, work ->
                    val child = newPersistentLpSolver(model, cancellation = token, workLimit = work)
                    object : PersistentLpSolver by child {
                        override fun prepareBasis(basis: Basis, token: ExecutionControl): Basis? =
                            error("preparation failed")
                    }
                }
            }

            assertEquals(0L, owner.lastReservedConstructionWork)
        }
    }

    @Test
    fun `cancelled joining preparation should retain the original collection`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            val zero = ExactLpNumber.of(0L)
            val minus = ExactLpNumber.of(-1L)
            assertTrue(next.append(LpScopedRow(3L, listOf(0 to minus, 1 to minus), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))
            var cancelled = false
            var stagedClosed = false

            val accepted = owner.appendLocalRows(next.state, ExecutionControl { cancelled }, 0L) { model, token, work ->
                val child = newPersistentLpSolver(model, cancellation = token, workLimit = work)
                object : PersistentLpSolver by child {
                    override fun prepareBasis(basis: Basis, token: ExecutionControl): Basis? =
                        child.prepareBasis(basis, token).also { cancelled = true }

                    override fun close() {
                        stagedClosed = true
                        child.close()
                    }
                }
            }
            val stages = owner.lastMetrics.componentJoinStages
            val raw = assertNotNull(owner.solve())
            val result = certifyLpResult(assertNotNull(state.ownerWorkingModel()), owner, raw)

            assertFalse(accepted)
            assertTrue(stagedClosed)
            assertEquals(1L, stages)
            assertSame(state, raw.exactState)
            assertEquals(BigFraction.ofLong(3L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
        }
    }

    @Test
    fun `a joining edit exceeding its grant should retain the original collection`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            val zero = ExactLpNumber.of(0L)
            val minus = ExactLpNumber.of(-1L)
            assertTrue(next.append(LpScopedRow(3L, listOf(0 to minus, 1 to minus), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))
            var constructed = 0

            val accepted = owner.appendLocalRows(next.state, ExecutionControl.Never, 3L) { model, token, work ->
                constructed++
                newPersistentLpSolver(model, cancellation = token, workLimit = work)
            }
            val charged = owner.lastMetrics.workOps
            val raw = assertNotNull(owner.solve())
            val result = certifyLpResult(assertNotNull(state.ownerWorkingModel()), owner, raw)

            assertFalse(accepted)
            assertEquals(0, constructed)
            assertTrue(charged in 1L..3L)
            assertSame(state, raw.exactState)
            assertEquals(BigFraction.ofLong(3L) * BigFraction.ofLong(2L).reciprocal(), result.lowerBound)
        }
    }

    @Test
    fun `later staging exhaustion should close earlier replacements and retain the original collection`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()))).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            val zero = ExactLpNumber.of(0L)
            repeat(2) { column ->
                assertTrue(next.append(LpScopedRow(3L + column, listOf(column to ExactLpNumber.of(-1L)),
                    ExactLpNumber.of(-3L), ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))
            }
            var constructed = 0
            var closed = 0

            val accepted = owner.appendLocalRows(next.state, ExecutionControl.Never, 100_000L) { model, token, work ->
                constructed++
                val child = newPersistentLpSolver(model, cancellation = token, workLimit = work)
                var prepared = false
                object : PersistentLpSolver by child {
                    override val lastMetrics: LpSolveMetrics
                        get() = child.lastMetrics.let { if (prepared) it.copy(workOps = work - 1L) else it }

                    override fun prepareBasis(basis: Basis, token: ExecutionControl): Basis? =
                        child.prepareBasis(basis, token).also { prepared = true }

                    override fun close() {
                        closed++
                        child.close()
                    }
                }
            }
            val raw = assertNotNull(owner.solve())

            assertFalse(accepted)
            assertEquals(1, constructed)
            assertEquals(1, closed)
            assertSame(state, raw.exactState)
        }
    }

    @Test
    fun `a local row and a bound in another block should retain the unaffected child`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val factory = RecordingLpEngineFactory()
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()),
            factory = factory)).use { owner ->
            assertNotNull(owner.solve())
            val next = LpBoundTrail(state)
            assertTrue(next.assertBound(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))
            val zero = ExactLpNumber.of(0L)
            assertTrue(next.append(LpScopedRow(3L, listOf(0 to ExactLpNumber.of(-1L)), ExactLpNumber.of(-3L),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))), false))

            assertTrue(owner.appendLocalRows(next.state, ExecutionControl.Never, 0L) { model, token, work ->
                newPersistentLpSolver(model, cancellation = token, workLimit = work, factory = factory)
            })
            assertEquals(1L, owner.lastMetrics.componentScalarStages)
            assertEquals(1L, owner.lastMetrics.componentRowStages)
            assertEquals(0L, owner.lastMetrics.componentJoinStages)
            val result = assertNotNull(owner.solve())
            val certified = certifyLpResult(assertNotNull(next.state.ownerWorkingModel()), owner, result)

            assertEquals(BigFraction.ofLong(15L) * BigFraction.ofLong(2L).reciprocal(), certified.lowerBound)
            assertEquals(1, owner.lastMetrics.componentReuses)
            assertEquals(5, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
        }
    }

    @Test
    fun `advancing component cursors withhold returned guidance`() {
        val builder = LpBuilder()
        repeat(3) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()),
            factory = RecordingLpEngineFactory())).use { owner ->
            var observed = false
            owner.openSolve().use { cursor ->
                val step = cursor.advance(shouldPause = {
                    if (owner.lastMetrics.componentSolves < 2) false else {
                        observed = true
                        assertNull(owner.partialPrimalGuidance())
                        true
                    }
                })

                assertIs<LpSolveStep.Paused>(step)
                assertTrue(observed)
                assertNotNull(owner.partialPrimalGuidance())
            }
        }
    }

    @Test
    fun `completed component points supply fresh guidance without resolving`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0L, 5L, cost = 1L) }
        builder.addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
        builder.addRow(intArrayOf(1), longArrayOf(2L), Relation.GE, 1L)
        builder.addRow(intArrayOf(2), longArrayOf(2L), Relation.GE, 1L)
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val factory = RecordingLpEngineFactory()
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()),
            factory = factory)).use { owner ->
            val point = assertNotNull(owner.resolveBounds())
            val queries = factory.floatAllowances.size

            val guide = assertNotNull(owner.partialPrimalGuidance())

            assertTrue(guide.known.all { it })
            assertEquals(point.primal.toList(), guide.coordinates.toList())
            assertEquals(queries, factory.floatAllowances.size)
        }
    }

    @Test
    fun `fresh guidance retains returned children after parent cancellation`() {
        for (completed in listOf(false, true)) {
            val builder = LpBuilder()
            repeat(3) { builder.addVar(0L, 5L, cost = 1L) }
            builder.addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 1L)
            builder.addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
            builder.addRow(intArrayOf(1), longArrayOf(2L), Relation.GE, 1L)
            builder.addRow(intArrayOf(2), longArrayOf(2L), Relation.GE, 1L)
            val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            var queryCancelled = false
            var queries = 0
            val factory = object : LpEngineFactory by ProductionLpEngineFactory {
                override fun newPersistentSolver(
                    model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int, iterationLimit: Int,
                    workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
                ): PersistentLpSolver {
                    val delegate = ProductionLpEngineFactory.newPersistentSolver(model, cancellation,
                        refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing)
                    return object : PersistentLpSolver by delegate {
                        private var bounded = false
                        override val lastTermination: LpFloatTermination?
                            get() = if (bounded) LpFloatTermination.PIVOTS else delegate.lastTermination

                        override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                            if (++queries == 3) queryCancelled = true
                            val result = delegate.resolveBounds(allowance) ?: return null
                            if (completed) return result
                            bounded = true
                            return FloatLpResult(result.basis, result.objective, result.duals, result.primal,
                                pivots = result.pivots, optimal = false, exactState = result.exactState)
                        }
                    }
                }
            }
            assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()),
                ExecutionControl { queryCancelled }, factory = factory)).use { owner ->
                assertNull(owner.resolveBounds())
                assertEquals(LpFloatTermination.CANCELLED, owner.lastTermination)
                assertNull(owner.partialPrimalGuidance(ExecutionControl { true }))

                val guide = assertNotNull(owner.partialPrimalGuidance())

                assertEquals(listOf(false, true, true), guide.known.toList())
                assertTrue(guide.coordinates.filterIndexed { index, _ -> guide.known[index] }.all { it.isFinite() })
                assertNull(owner.partialBoundDuals(ExecutionControl.Never))
                assertNull(owner.exactBound())
            }
        }
    }

    @Test
    fun `fresh parent guidance excludes a cancelled child result`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0L, 5L, cost = 1L) }
        builder.addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
        builder.addRow(intArrayOf(1), longArrayOf(2L), Relation.GE, 1L)
        builder.addRow(intArrayOf(2), longArrayOf(2L), Relation.GE, 1L)
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        var queryCancelled = false
        var queries = 0
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int, iterationLimit: Int,
                workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(model, cancellation,
                    refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing)
                return object : PersistentLpSolver by delegate {
                    private var cancelledResult = false
                    override val lastTermination: LpFloatTermination?
                        get() = if (cancelledResult) LpFloatTermination.CANCELLED else delegate.lastTermination

                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                        val ordinal = ++queries
                        if (ordinal == 3) queryCancelled = true
                        val result = delegate.resolveBounds(allowance) ?: return null
                        if (ordinal != 1) return result
                        cancelledResult = true
                        return FloatLpResult(result.basis, result.objective, result.duals, result.primal,
                            pivots = result.pivots, optimal = false, exactState = result.exactState)
                    }
                }
            }
        }
        assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel()),
            ExecutionControl { queryCancelled }, factory = factory)).use { owner ->
            assertNull(owner.resolveBounds())
            assertEquals(LpFloatTermination.CANCELLED, owner.lastTermination)

            val guide = assertNotNull(owner.partialPrimalGuidance())

            assertEquals(listOf(false, false, true), guide.known.toList())
        }
    }

    @Test
    fun `an isolated improving direction withholds complete component points and tableaux`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        builder.addRealVar(0.0, null, cost = -1.0)
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val owner = assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel())))
        owner.use {
            assertNull(it.solve())

            assertNull(it.exactWitness())
            assertTrue(it.tableauCuts(TableauCutRequest(2, 0)).gomory.isEmpty())
        }
    }

    @Test
    fun `empty structural rows retain their logical objective in a separate child`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        builder.addRow(intArrayOf(), longArrayOf(), Relation.LE, 2L)
        val integer = builder.build(Sense.MINIMIZE)
        integer.cost[integer.slackCol(2)] = 3L
        val model = assertNotNull(LpExactState(assertNotNull(integer.authoritativeModel())).ownerWorkingModel())

        val result = solveAndCertify(model)

        assertEquals(3, result.float?.blocks)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(BigFraction.ofLong(8L), result.lowerBound)
    }

    @Test
    fun `an empty structural row can certify the component collection infeasible`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        builder.addRow(intArrayOf(), longArrayOf(), Relation.GE, 1L)
        val model = assertNotNull(
            LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())).ownerWorkingModel(),
        )

        val result = solveAndCertify(model)

        assertEquals(LpVerdict.INFEASIBLE, result.verdict)
        assertNull(result.witness)
    }

    @Test
    fun `a checked component refutation keeps the original row coordinates`() {
        val state = componentConflictState()
        val model = assertNotNull(state.ownerWorkingModel())
        assertNotNull(componentLpSolverOrNull(model, ExecutionControl.Never) { part, token ->
            newLpSolver(part, token, componentSplit = false)
        }).use { component ->
            assertNull(component.solve())

            val expected = assertNotNull(floatFarkasRay(model, assertNotNull(component.infeasibleRay)))
            assertTrue(expected[1] != 0L)
            val local = assertNotNull(component.numericalFarkasRay(state))
            assertEquals(expected.toList(), local.ray.toList())
            assertEquals(listOf(1), local.columns.toList())
        }
    }

    @Test
    fun `an unfunded component refutation leaves its parent candidate available`() {
        val state = componentConflictState()
        val model = assertNotNull(state.ownerWorkingModel())
        assertNotNull(componentLpSolverOrNull(model, ExecutionControl.Never) { part, token ->
            newLpSolver(part, token, componentSplit = false)
        }).use { component ->
            assertNull(component.solve())

            val local = component.numericalFarkasRay(state, canCheck = { false })

            assertNull(local)
            assertNotNull(component.infeasibleRay)
        }
    }

    private fun componentConflictState(): LpExactState {
        val builder = LpBuilder()
        val feasible = builder.addVar(0L, 5L)
        val infeasible = builder.addVar(0L, 5L)
        builder.addRow(intArrayOf(feasible), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(infeasible), longArrayOf(1L), Relation.GE, 6L)
        builder.addRow(intArrayOf(feasible), longArrayOf(1L), Relation.LE, 4L)
        return LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
    }

    @Test
    fun `component preparation reserves its grant before constructing children`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val model = builder.build(Sense.MINIMIZE)
        for (projection in listOf(LpProjectionMeter(workLimit = 50L), LpProjectionMeter(allocationLimit = 64L))) {
            var constructed = 0

            assertFailsWith<LpProjectionStop> {
                componentLpSolverOrNull(
                    model, ExecutionControl.Never,
                    engine = { part, token ->
                        constructed++
                        RevisedSimplex(part, token)
                    },
                    component = { parent, parts, solvers, isolated ->
                        ComponentLpSolver(parent, parts, solvers, isolated)
                    },
                    projection = projection,
                )
            }

            assertEquals(0, constructed)
            assertTrue(projection.work in 1L..50L)
            assertTrue(projection.allocation > 0L)
        }
    }

    @Test
    fun `tableau component queries should share their pivot allowance`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        newComponentTableauCutSolver(builder.build(Sense.MINIMIZE), iterationLimit = 1).use { owner ->
            val result = owner.solve()

            assertNull(result)
            assertEquals(LpFloatTermination.PIVOTS, owner.lastTermination)
            assertEquals(1, owner.lastPivots)
            assertEquals(1, owner.lastMetrics.componentSolves)
        }
    }

    @Test
    fun `a bound edit should solve only its owning component`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val solves = IntArray(2)
        var acquired = 0
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val index = acquired++
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? {
                        solves[index]++
                        return delegate.solve(warm)
                    }
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                        solves[index]++
                        return delegate.resolveBounds(allowance)
                    }
                }
            }
        }
        newRetainedLpSolver(assertNotNull(trail.state.ownerWorkingModel()), factory = factory).use { owner ->
            assertNotNull(owner.solve())
            assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
            assertTrue(owner.adopt(trail.state))

            val raw = assertNotNull(owner.resolveBounds())

            assertEquals(listOf(2, 1), solves.toList())
            assertEquals(BigFraction.ofLong(4L), assertNotNull(
                (owner as ComponentLpSolverCapability).exactBound(),
            ).value)
            assertEquals(listOf(3.0, 1.0), raw.primal.toList())
        }
    }

    @Test
    fun `unchanged children should reuse checked bounds and charge no numerical work`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val owner = assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel())))
        owner.use {
            assertNotNull(it.solve())
            val expected = assertNotNull(it.exactBound()).value
            var checks = 0
            val observer = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    checks++
                }
                override fun observeExactInput(accepted: Boolean) = Unit
                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
            }
            assertTrue(it.adopt(state))

            val raw = assertNotNull(it.resolveBounds())
            val bound = assertNotNull(it.exactBound(observer))

            assertEquals(expected, bound.value)
            assertEquals(0, checks)
            assertEquals(0L, it.lastMetrics.workOps)
            assertEquals(0, raw.pivots)
            assertEquals(0, raw.refactorizations)
        }
    }

    @Test
    fun `a reused component bound should cite the current parent bound witness`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
        val owner = assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(trail.state.ownerWorkingModel())))
        owner.use {
            assertNotNull(it.solve())
            assertNotNull(it.exactBound())
            assertTrue(trail.pop(0))
            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 8L))
            assertTrue(it.adopt(trail.state))
            assertNotNull(it.resolveBounds())

            val support = assertNotNull(assertNotNull(it.exactBound()).support)

            assertSame(trail.state, support.state)
            assertEquals(8L, support.sides.single { side -> side.column == 0 && !side.upper }.witness)
        }
    }

    @Test
    fun `tableau cuts should lift only their owning rows and structural columns`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val model = builder.build(Sense.MINIMIZE)
        newComponentTableauCutSolver(model).use { owner ->
            assertEquals(2, assertNotNull(owner.solve()).blocks)

            val cuts = owner.tableauCuts(TableauCutRequest(2, 0)).gomory

            assertEquals(2, cuts.size)
            for ((index, cut) in cuts.withIndex()) {
                assertEquals(listOf(index), cut.cols.toList())
                val proof = assertNotNull(cut.tableau)
                assertSame(model, proof.model)
                assertEquals(listOf(index), proof.rows.map { it.index })
                assertEquals(listOf(index), proof.columns.map { it.column })
                assertContentEquals(intArrayOf(index), proof.rows.single().terms.copyColumns())
                assertFalse(cut.global)
            }
        }
    }

    @Test
    fun `component tableau cuts should read each block from its live factors`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
        }
        val model = builder.build(Sense.MINIMIZE)
        newComponentTableauCutSolver(model).use { owner ->
            val result = assertNotNull(owner.solve())
            val request = TableauCutRequest(2, 2)
            val fresh = integerTableauCuts(model, result.basis, result.primal, request)

            val live = owner.tableauCuts(request)

            assertTrue(live.gomory.isNotEmpty() && live.mir.isNotEmpty())
            assertEquals(0, live.metrics.factorizations)
            assertEquals(fresh.gomory.map { it.key() }, live.gomory.map { it.key() })
            assertEquals(fresh.mir.map { it.key() }, live.mir.map { it.key() })
        }
    }

    @Test
    fun `checked component bounds should not bypass a different acceptance policy`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val owner = assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(state.ownerWorkingModel())))
        owner.use {
            assertNotNull(it.solve())
            assertNotNull(it.exactBound())

            val rejected = it.exactBound(policy = LpCertificationPolicy { _, _ -> false })

            assertNull(rejected)
        }
    }

    @Test
    fun `a numerical component solve should seat an isolated zero cost column at zero inside its box`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addRealVar(0.0, 3.0)
            builder.addRealRow(intArrayOf(column), doubleArrayOf(1.0), Relation.GE, 1.0)
        }
        val isolated = builder.addRealVar(-1.0, 3.0)
        val exact = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(exact).ownerWorkingModel())

        val result = newRetainedLpSolver(model, numericalDeductions = true).use { it.solve() }

        assertEquals(0.0, assertNotNull(result).primal[isolated])
    }

    @Test
    fun `a rounded component optimum should preserve its exact fractional contradiction`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 1.0)
        val y = builder.addRealVar(0.0, 3.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.EQ, 0.1)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(0.1), Relation.EQ, 0.010000000000000002)
        builder.addRealRow(intArrayOf(y), doubleArrayOf(1.0), Relation.GE, 1.0)
        val model = assertNotNull(
            LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                .ownerWorkingModel(),
        )

        val result = assertIs<RetainedComponentLpSolverCapability>(newRetainedLpSolver(model)).use { solver ->
            val raw = solver.solve()
            certifyLpResult(model, solver, raw)
        }

        assertEquals(LpVerdict.INFEASIBLE, result.verdict, "continuation=${result.continuation}")
        assertTrue(assertNotNull(result.conflictSupport).rows.any { it.first == 1 })
    }

    @Test
    fun `retained components should preserve fresh exact bounds across nested scopes and objective changes`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 5L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val factory = RecordingLpEngineFactory()
        val owner = assertIs<RetainedComponentLpSolverCapability>(
            newRetainedLpSolver(
                assertNotNull(trail.state.ownerWorkingModel()),
                factory = factory,
            ),
        )
        owner.use {
            assertNotNull(it.solve())
            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
            assertTrue(trail.push())
            assertTrue(trail.assertBound(1, true, ExactLpSide(ExactLpNumber.of(4L)), 8L))
            for (depth in listOf(2, 1, 0)) {
                if (depth < 2) assertTrue(trail.pop(depth))
                val state = trail.state
                assertTrue(it.adopt(state))
                val raw = assertNotNull(it.resolveBounds())
                val retained = certifyLpResult(assertNotNull(state.ownerWorkingModel()), it, raw)
                val fresh = solveAndCertify(assertNotNull(state.ownerWorkingModel()))
                assertEquals(fresh.lowerBound, retained.lowerBound)
                assertEquals(fresh.verdict, retained.verdict)
                assertSame(state, raw.exactState)
                assertEquals(0, raw.refactorizations)
                assertTrue(raw.warmStarted)
            }
            val zero = ExactLpNumber.of(0L)
            assertTrue(trail.replaceObjective(ExactLpObjective(listOf(ExactLpNumber.of(-1L), zero, zero, zero))))
            assertTrue(it.adopt(trail.state))
            val raw = assertNotNull(it.resolveBounds())
            assertEquals(BigFraction.ofLong(-5L), assertNotNull(it.exactBound()).value)
            assertEquals(0, raw.refactorizations)
        }
        assertEquals(2, factory.calls.count { it.kind == EngineConstruction.PERSISTENT })
        assertEquals(1, factory.calls.count { it.kind == EngineConstruction.COMPONENT })
    }

    @Test
    fun `an unbounded isolated objective should retain an exact source direction`() {
        val builder = LpBuilder()
        repeat(2) {
            val x = builder.addVar(0L, 3L)
            builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        }
        val isolated = builder.addFreeVar(4L, null, cost = -1L)
        val model = assertNotNull(
            LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                .ownerWorkingModel(),
        )

        val result = solveAndCertify(model)

        assertEquals(LpVerdict.UNBOUNDED, result.verdict)
        assertTrue(assertNotNull(result.unboundedness).direction[isolated] > BigFraction.ZERO)
    }

    @Test
    fun `inactive component rows should remain free and not supply certificate premises`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 5L, cost = 1L)
        val y = builder.addVar(0L, 5L, cost = 1L)
        builder.addRow(
            intArrayOf(x),
            longArrayOf(1L),
            Relation.GE,
            4L,
            global = false,
            premises = LpRowPremises(intArrayOf(7), booleanArrayOf(false), longArrayOf(4L)),
        )
        builder.addRow(intArrayOf(y), longArrayOf(1L), Relation.GE, 2L)
        val source = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        val state = LpExactState(source, rows = LpScopedRows.initial(2).deactivate(setOf(0)))
        val model = assertNotNull(state.ownerWorkingModel())

        val result = assertIs<ComponentLpSolver>(newLpSolver(model)).use { solver ->
            val raw = assertNotNull(solver.solve())
            val support = assertNotNull(assertNotNull(solver.exactBound()).support)
            assertTrue(support.rows.none { it.first == 0 })
            assertTrue(support.sides.none { it.column == model.n })
            certifyLpResult(model, solver, raw)
        }

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(BigFraction.ofLong(2L), result.lowerBound)
        assertEquals(BigFraction.ZERO, result.exactPrimal?.get(x))
    }

    @Test
    fun `zero cost isolated columns should receive a witness inside strict one sided bounds`() {
        val one = ExactLpNumber.of(1L)
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, one)), listOf(ExactLpEntry(1, one)), emptyList()),
            listOf(one, one),
            listOf(
                ExactLpColumn(ExactLpBounds()),
                ExactLpColumn(ExactLpBounds()),
                ExactLpColumn(ExactLpBounds(lower = ExactLpSide(one, strict = true))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(zero))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(zero))),
            ),
            listOf(ExactLpRow(), ExactLpRow()),
            ExactLpObjective(List(5) { zero }),
        )
        val model = assertNotNull(LpExactState(source).ownerWorkingModel())

        val result = solveAndCertify(model)

        assertEquals(2, result.float?.blocks)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertTrue(assertNotNull(result.exactPrimal)[2] > one.value)
    }

    @Test
    fun `a separable model should stitch to the monolithic optimum`() {
        val b = LpBuilder()
        val x0 = b.addVar(0L, 10L, cost = 1L)
        val x1 = b.addVar(0L, 10L, cost = -1L)
        val y0 = b.addVar(0L, 10L, cost = 2L)
        b.addVar(0L, 4L, cost = -3L) // isolated: rides to its upper bound
        b.addRow(intArrayOf(x0, x1), longArrayOf(1L, 1L), Relation.GE, 6L)
        b.addRow(intArrayOf(y0), longArrayOf(1L), Relation.GE, 3L)
        val model = b.build(Sense.MINIMIZE)

        val split = newLpSolver(model).solvePrimal(null)
        val mono = newLpSolver(model, componentSplit = false).solvePrimal(null)
        assertNotNull(split)
        assertNotNull(mono)
        assertEquals(mono.objective, split.objective, 1e-9)
        for (j in 0 until model.n) assertEquals(mono.primal[j], split.primal[j], 1e-9, "primal[$j]")
    }

    @Test
    fun `component solve should preserve a child work stop`() {
        val builder = LpBuilder()
        repeat(2) {
            val column = builder.addVar(0L, 4L, cost = 1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        var part = 0
        val solver = assertNotNull(
            componentLpSolverOrNull(
                builder.build(Sense.MINIMIZE),
                com.eignex.klause.util.ExecutionControl.Never,
                { model, _ -> RevisedSimplex(model, workLimit = if (part++ == 0) 0L else 1L) },
            ),
        )
        solver.use {
            assertNull(it.solve())

            assertEquals(LpFloatTermination.WORK, it.lastTermination)
            assertTrue(it.lastMetrics.workOps > 0L)
            assertNull(it.infeasibleRay)
        }
    }

    @Test
    fun `an infeasible block should certify the whole model infeasible`() {
        val b = LpBuilder()
        val ok = b.addVar(0L, 10L)
        val bad = b.addVar(0L, 10L)
        b.addRow(intArrayOf(ok), longArrayOf(1L), Relation.LE, 9L)
        b.addRow(intArrayOf(bad), longArrayOf(1L), Relation.GE, 5L)
        b.addRow(intArrayOf(bad), longArrayOf(1L), Relation.LE, 2L)
        val model = b.build(Sense.MINIMIZE)
        val solver = newLpSolver(model)
        assertIs<ComponentLpSolver>(solver)
        assertNull(solver.solve(null))
        assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
        val ray = solver.infeasibleRay
        assertNotNull(ray)
        assertEquals(model.m, ray.size)
        assertNotNull(integerFarkasRay(model, ray))
    }

    @Test
    fun `stitched duals should certify the objective bound on the full model`() {
        val b = LpBuilder()
        val x = b.addVar(0L, 10L, cost = 3L)
        val y = b.addVar(0L, 10L, cost = 2L)
        b.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 4L)
        b.addRow(intArrayOf(y), longArrayOf(1L), Relation.GE, 5L)
        val model = b.build(Sense.MINIMIZE)
        val solver = newLpSolver(model)
        assertIs<ComponentLpSolver>(solver)
        val result = assertNotNull(solver.solve(null))
        assertTrue(abs(result.objective - 22.0) < 1e-9)
        val ceil = integerDualLowerBoundCeil(model, result.duals)
        assertEquals(22L, ceil)
    }

    @Test
    fun `component certificates should sum before rounding the objective`() {
        val builder = LpBuilder()
        val first = builder.addVar(0L, 1L, cost = 1L)
        val second = builder.addVar(0L, 1L, cost = 1L)
        builder.addRow(intArrayOf(first), longArrayOf(2L), Relation.GE, 1L)
        builder.addRow(intArrayOf(second), longArrayOf(2L), Relation.GE, 1L)
        val model = builder.build(Sense.MINIMIZE)
        val solver = assertIs<ComponentLpSolver>(newLpSolver(model))

        assertNotNull(solver.solve())
        assertEquals(BigFraction.ONE, solver.exactBound()?.value)
    }

    @Test
    fun `an interrupted component should not promote a mixed proof to an attained optimum`() {
        val model = LpBuilder().apply {
            repeat(2) {
                val x = addVar(0L, 3L, cost = 1L)
                addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
            }
        }.build(Sense.MINIMIZE)
        var index = 0
        val solver = assertNotNull(
            componentLpSolverOrNull(
                model,
                com.eignex.klause.util.ExecutionControl.Never,
                { part, token ->
                    if (index++ == 0) {
                        ProductionLpEngineFactory.newGeneralSolver(part, token, 0L, LpPricingOptions())
                    } else {
                        object : LpSolver {
                            override val infeasibleRay: DoubleArray? = null
                            override fun solve(warm: Basis?) = FloatLpResult(
                                Basis(intArrayOf(1), arrayOf(VarStatus.AT_UPPER, VarStatus.BASIC)),
                                3.0,
                                doubleArrayOf(0.0),
                                doubleArrayOf(3.0),
                                optimal = false,
                            )
                            override fun solvePrimal(warm: Basis?) = solve(warm)
                        }
                    }
                },
            ),
        )

        solver.use {
            val hint = assertNotNull(it.solve())
            assertEquals(false, hint.optimal)
            assertNull(it.lastTermination)
            val result = certifyLpResult(model, it, hint)
            assertEquals(LpVerdict.FEASIBLE, result.verdict)
            assertEquals(listOf(BigFraction.ONE, BigFraction.ofLong(3L)), result.exactPrimal)
            assertEquals(BigFraction.ofLong(4L), result.witness?.objective)
            assertEquals(BigFraction.ONE, result.lowerBound)
        }
    }

    @Test
    fun `component bounds should include logical costs in the full objective`() {
        val model = LpBuilder().apply {
            repeat(2) {
                val x = addVar(0L, 3L)
                addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
            }
        }.build(Sense.MINIMIZE)
        for (column in model.n until model.numVars) model.cost[column] = -1L

        assertIs<ComponentLpSolver>(newLpSolver(model)).use { solver ->
            assertNotNull(solver.solve())
            assertEquals(BigFraction.ofLong(-4L), assertNotNull(solver.exactBound()).value)
            val point = assertNotNull(checkedLpWitness(model, List(2) { BigFraction.ofLong(3L) }))
            assertEquals(BigFraction.ofLong(-4L), point.objective)
        }
    }

    @Test
    fun `a component bound should lose authority when the shared objective changes`() {
        val model = LpBuilder().apply {
            repeat(2) {
                val x = addVar(0L, 3L, cost = 1L)
                addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
            }
        }.build(Sense.MINIMIZE)

        assertIs<ComponentLpSolver>(newLpSolver(model)).use { solver ->
            assertNotNull(solver.solve())
            assertEquals(BigFraction.ofLong(2L), solver.exactBound()?.value)
            model.cost[0] = -1L
            assertEquals(null, solver.exactBound())
        }
        assertEquals(BigFraction.ofLong(-2L), solveAndCertify(model).lowerBound)
    }
}
