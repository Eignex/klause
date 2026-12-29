package com.eignex.klause.lp.engine

import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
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

class LpBoundTrailTest {
    @Test
    fun `suspending a sparse row set should only resolve requested identities`() {
        val source = exactModel(List(128) { exactColumn(0L) }, LongArray(128))
        val rows = LpScopedRows(List(128) { LpRowIdentity(it * 3L, null) }, Long.MAX_VALUE)
        val trail = LpBoundTrail(LpExactState(source, rows = rows))
        assertTrue(trail.push())
        val requested = setOf(381L)
        var probes = 0
        val ids = object : Set<Long> by requested {
            override fun contains(element: Long): Boolean {
                probes++
                return element in requested
            }
        }

        assertTrue(trail.suspend(ids))

        assertTrue(probes < rows.size)
        assertFalse(trail.state.rows.row(127).active)
        assertTrue(trail.pop(0))
        assertTrue(trail.state.rows.row(127).active)
    }

    @Test
    fun `cancellation during row layout rebuild should leave the edit unpublished`() {
        val trail = LpBoundTrail(exactModel(List(512) { exactColumn(0L) }, LongArray(512)))
        assertTrue(trail.push())
        val before = trail.state
        var polls = 0

        val applied = trail.suspend(setOf(511L), ExecutionControl { ++polls >= 8 })

        assertFalse(applied)
        assertSame(before, trail.state)
        assertTrue(trail.suspend(setOf(511L)))
    }

    @Test
    fun `cancellation during assertion validation should leave the row active`() {
        val model = exactModel(listOf(exactColumn(), exactColumn(0L)), longArrayOf(0L))
        val side = ExactLpSide(ExactLpNumber.of(1L))
        val assertions = List(512) { LpBoundAssertion(0, false, side, it.toLong(), 0) }
        val trail = LpBoundTrail(LpExactState(model, assertions))
        assertTrue(trail.push())
        val before = trail.state
        var polls = 0

        val applied = trail.suspend(setOf(0L), ExecutionControl { ++polls >= 32 })

        assertFalse(applied)
        assertSame(before, trail.state)
    }

    @Test
    fun `a partial backjump should retain weaker witnesses and release the discarded suffix`() {
        val trail = LpBoundTrail(exactModel(listOf(exactColumn())))
        val side = ExactLpSide(ExactLpNumber.of(1L))
        val retained = listOf(9L, 3L, Long.MAX_VALUE, 0L)
        val updates = retained.map { LpBoundAssertion(0, false, side, it, 0) }
        assertIs<LpBoundBatchResult.Applied>(trail.assertBounds(updates))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, side, 4L))
        assertTrue(trail.assertBound(0, false, side, 2L))
        val sibling = LpBoundTrail(trail.state)

        assertTrue(trail.pop(0))

        for (id in retained) assertFalse(trail.assertBound(0, false, side, id))
        assertTrue(trail.assertBound(0, false, side, 2L))
        assertTrue(trail.assertBound(0, false, side, 4L))
        assertFalse(sibling.assertBound(0, false, side, 4L))
    }

    @Test
    fun `bounded cancellation should not delay an exhausted edit allowance`() {
        val zero = ExactLpNumber.of(0L)
        val model = exactModel(listOf(exactColumn()))
        val trail = LpBoundTrail(model)
        val before = trail.state
        val budget = PresolveBudget(1)
        val token = budget.slice(1).withBoundedPolling()
        assertFalse(token.pollStop())
        token.charge(1)

        val applied = trail.assertBound(0, false, ExactLpSide(zero), 1L, token)

        assertFalse(applied)
        assertSame(before, trail.state)
    }

    @Test
    fun `weaker active witnesses should survive arbitrary backjumps`() {
        val zero = ExactLpNumber.of(0L)
        val model = exactModel(listOf(exactColumn()))
        val trail = LpBoundTrail(model)
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(1L)), 1L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2L)), 2L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(zero), 3L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 4L))
        val deepest = trail.state

        assertTrue(trail.pop(1))

        assertEquals(listOf(1L, 2L), trail.state.assertions.map { it.witness })
        assertEquals(2L, trail.state.activeSide(0, false)?.witness)
        assertEquals(4, deepest.assertions.size)
        assertEquals(4L, deepest.activeSide(0, false)?.witness)
        assertEquals(1, trail.state.depth)
        assertEquals(5L, trail.state.boundRevision)
        assertEquals(1L, trail.state.popRevision)
        assertTrue(trail.pop(0))
        assertEquals(1L, trail.state.activeSide(0, false)?.witness)
    }

    @Test
    fun `strict equal endpoint conflicts should retain both exact witnesses`() {
        val zero = ExactLpNumber.of(0L)
        val premise = ExactLpPremises(listOf(ExactLpPremise(7, false, zero)), listOf(5))
        val model = exactModel(listOf(exactColumn(upper = 0L)))
        val trail = LpBoundTrail(model)
        assertTrue(trail.push())

        assertTrue(trail.assertBound(0, false, ExactLpSide(zero, strict = true, premises = premise), 9L))

        val conflict = assertNotNull(trail.state.conflict)
        assertEquals(9L, conflict.lower.witness)
        assertEquals(-2L, conflict.upper.witness)
        assertEquals(premise, conflict.lower.side.premises)
        assertTrue(conflict.lower.side.strict)
        assertTrue(trail.pop(0))
        assertNull(trail.state.conflict)
        assertNull(trail.state.model.column(0).bounds.lower)
    }

    @Test
    fun `bounds sharing a double should select by exact value and never manufacture fixedness`() {
        val low = ExactLpNumber.of(9007199254740992L)
        val high = ExactLpNumber.of(9007199254740993L)
        val model = exactModel(listOf(exactColumn(9007199254740992L, 9007199254740993L)))
        val trail = LpBoundTrail(model)
        assertEquals(low.value.toDouble(), high.value.toDouble())
        assertFalse(trail.state.model.column(0).bounds.fixed)

        assertTrue(trail.assertBound(0, false, ExactLpSide(high), 1L))

        assertTrue(trail.state.model.column(0).bounds.fixed)
        assertEquals(1L, trail.state.activeSide(0, false)?.witness)
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, true, ExactLpSide(low), 2L))
        assertEquals(1L, assertNotNull(trail.state.conflict).lower.witness)
        assertEquals(2L, assertNotNull(trail.state.conflict).upper.witness)
    }

    @Test
    fun `invalid and cancelled operations should leave the complete state unchanged`() {
        val zero = ExactLpNumber.of(0L)
        val model = exactModel(listOf(exactColumn(), exactColumn()), rhs = longArrayOf(0L))
        val trail = LpBoundTrail(model)
        val before = trail.state
        var polls = 0
        val during = ExecutionControl { ++polls >= 2 }

        assertFalse(trail.assertBound(0, false, ExactLpSide(zero), 1L, during))

        assertSame(before, trail.state)
        assertTrue(polls >= 2)
        assertFalse(trail.assertBound(2, false, ExactLpSide(zero), 1L))
        assertFalse(trail.assertBound(0, false, ExactLpSide(zero), -1L))
        assertFalse(trail.pop(1))
        assertFalse(trail.recenter(emptyList()))
        assertFalse(trail.replaceObjective(ExactLpObjective(listOf(zero))))
        assertFalse(trail.push(ExecutionControl { true }))
        assertSame(before, trail.state)
    }

    @Test
    fun `objective replacement and recenter should persist through pop with source witnesses`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val model = exactModel(
            listOf(exactColumn(0L), exactColumn(0L)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(8L),
            costs = longArrayOf(1L, 0L),
        )
        val trail = LpBoundTrail(model)
        val premise = ExactLpPremises(listOf(ExactLpPremise(42, false, ExactLpNumber.of(2L))))
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2L), premises = premise), 1L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 2L))
        assertTrue(trail.replaceObjective(ExactLpObjective(listOf(ExactLpNumber.of(3L), zero))))

        assertTrue(trail.recenter(listOf(one)))
        assertTrue(trail.pop(0))

        assertEquals(one, trail.state.model.column(0).origin)
        assertEquals(one, trail.state.model.column(0).bounds.lower?.number)
        assertEquals(premise, trail.state.model.column(0).bounds.lower?.premises)
        assertEquals(ExactLpNumber.of(7L), trail.state.model.rhs(0))
        assertEquals(ExactLpNumber.of(3L), trail.state.model.objective.constant)
        assertEquals(ExactLpNumber.of(3L), trail.state.model.objective.cost(0))
        assertEquals(2L, trail.state.objectiveRevision)
    }

    @Test
    fun `IEEE assertions and premises should reject changed origins without erasing authority`() {
        val zero = ExactLpNumber.of(0L)
        val model = exactModel(listOf(exactColumn()))
        val sides = listOf(
            ExactLpSide(ExactLpNumber.ofIeee(0.5)),
            ExactLpSide(zero, premises = ExactLpPremises(listOf(ExactLpPremise(3, true, ExactLpNumber.ofIeee(0.5))))),
        )
        for (side in sides) {
            val trail = LpBoundTrail(model)
            assertTrue(trail.assertBound(0, false, side, 1L))
            val before = trail.state

            assertFalse(trail.recenter(listOf(ExactLpNumber.of(1L))))

            assertSame(before, trail.state)
            assertTrue(trail.recenter(listOf(zero)))
            assertEquals(side, trail.state.assertions.single().side)
        }
    }

    @Test
    fun `rejected batch adoption should leave staged witnesses available for retry`() {
        val source = assertNotNull(
            LpBuilder().apply { addVar(0, 10, cost = 1) }.build(Sense.MINIMIZE).authoritativeModel(),
        )
        var reject = false
        val factory = rejectingEngineFactory { reject }
        LpPropagator(object : LpSearchPolicy {}, solveContext = LpSolveContext(engineFactory = factory)).use { core ->
            assertTrue(core.install(Any(), source))
            assertNotNull(core.solve())
            val before = core.state
            val lower = listOf(ExactLpSide(ExactLpNumber.of(2L)))
            val upper = listOf(ExactLpSide(ExactLpNumber.of(8L)))
            reject = true

            assertIs<LpBoundBatchResult.Declined>(core.assertBounds(lower, upper))

            assertSame(before, core.state)
            reject = false
            assertEquals(LpBoundBatchResult.Applied(2), core.assertBounds(lower, upper))
            assertEquals(listOf(0L, 1L), assertNotNull(core.state).assertions.map { it.witness })
            assertNotNull(core.solve())
        }
    }

    @Test
    fun `unprojectable donors should retain exact assertions in either order`() {
        val zero = ExactLpNumber.of(0L)
        val huge = ExactLpNumber.of(BigFraction.ofInteger(BIG_ONE shl 2048))
        val source = exactModel(listOf(exactColumn(), ExactLpColumn(ExactLpBounds(upper = ExactLpSide(huge)))))
        for (repairFirst in listOf(false, true)) {
            val trail = LpBoundTrail(source)
            val updates = listOf(
                LpBoundAssertion(0, false, ExactLpSide(zero), 0, 0),
                LpBoundAssertion(1, true, ExactLpSide(zero), 1, 0),
            ).let { if (repairFirst) it.reversed() else it }

            val result = trail.assertBounds(updates)

            assertEquals(LpBoundBatchResult.Applied(2), result)
            assertEquals(listOf(0, 1), trail.state.changedColumns)
            assertNotNull(trail.state.toWorkingModel())
        }
    }

    @Test
    fun `ordered batches should retain equal and weaker witnesses through backjump`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 10) }.build(Sense.MINIMIZE).authoritativeModel())
        val batch = LpBoundTrail(source)
        val sequential = LpBoundTrail(source)
        assertTrue(batch.push())
        assertTrue(sequential.push())
        val updates = listOf(
            LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(0L)), 0, 1),
            LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(8L)), 1, 1),
            LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(8L)), 2, 1),
            LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(9L)), 3, 1),
        )
        for (update in updates) {
            assertTrue(sequential.assertBound(update.column, update.upper, update.side, update.witness))
        }

        assertEquals(LpBoundBatchResult.Applied(4), batch.assertBounds(updates))

        assertTrue(batch.state.fullAuthorityEquals(sequential.state))
        assertEquals(1L, batch.state.activeSide(0, true)?.witness)
        assertEquals(listOf(0L, 1L, 2L, 3L), batch.state.assertions.map { it.witness })
        assertEquals(4L, batch.state.boundRevision)
        assertTrue(batch.pop(0))
        assertTrue(sequential.pop(0))
        assertTrue(batch.state.fullAuthorityEquals(sequential.state))
    }

    @Test
    fun `the first conflicting prefix should retain exact strict witnesses and ignore a malformed tail`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 10) }.build(Sense.MINIMIZE).authoritativeModel())
        val trail = LpBoundTrail(source)
        assertTrue(trail.push())
        val premise = ExactLpPremises(emptyList(), listOf(7))
        val updates = listOf(
            LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(5L), strict = true, premises = premise), 0, 1),
            LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(5L)), 1, 1),
            LpBoundAssertion(99, false, ExactLpSide(ExactLpNumber.of(0L)), -1, 9),
        )

        val result = assertIs<LpBoundBatchResult.Conflict>(trail.assertBounds(updates))

        assertEquals(2, result.count)
        assertEquals(0L, result.reason.lower.witness)
        assertEquals(1L, result.reason.upper.witness)
        assertEquals(premise, result.reason.lower.side.premises)
        val before = trail.state
        assertEquals(LpBoundBatchResult.Conflict(0, result.reason), trail.assertBounds(updates))
        assertSame(before, trail.state)
        assertTrue(trail.pop(0))
        assertNull(trail.state.conflict)
    }

    @Test
    fun `cancelled preparation should leave every ordered assertion unpublished`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 10) }.build(Sense.MINIMIZE).authoritativeModel())
        val updates = listOf(
            LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(2L)), 0, 0),
            LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(8L)), 1, 0),
        )
        for (stop in listOf(1, 7)) {
            val trail = LpBoundTrail(source)
            val before = trail.state
            var polls = 0

            assertIs<LpBoundBatchResult.Declined>(trail.assertBounds(updates, ExecutionControl { ++polls >= stop }))

            assertSame(before, trail.state)
        }
    }

    @Test
    fun `duplicate witnesses and revision overflow should reject the entire batch`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 10) }.build(Sense.MINIMIZE).authoritativeModel())
        val update = LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(2L)), 0, 0)
        for (overflow in listOf(false, true)) {
            val initial = LpExactState(source, boundRevision = if (overflow) Long.MAX_VALUE - 1 else 0L)
            val trail = LpBoundTrail(initial)
            val second = update.copy(
                upper = true,
                side = ExactLpSide(ExactLpNumber.of(8L)),
                witness = if (overflow) 1 else 0,
            )

            assertIs<LpBoundBatchResult.Declined>(trail.assertBounds(listOf(update, second)))

            assertSame(initial, trail.state)
        }
    }

    @Test
    fun `a reused live witness after a newer batch entry should reject the entire batch`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 10) }.build(Sense.MINIMIZE).authoritativeModel())
        val existing = LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(1L)), 4, 0)
        val initial = LpExactState(source, listOf(existing))
        val trail = LpBoundTrail(initial)
        val fresh = existing.copy(side = ExactLpSide(ExactLpNumber.of(2L)), witness = 6)
        val duplicate = existing.copy(upper = true, side = ExactLpSide(ExactLpNumber.of(8L)))

        assertEquals(LpBoundBatchResult.Declined(2), trail.assertBounds(listOf(fresh, duplicate)))

        assertSame(initial, trail.state)
    }

    @Test
    fun `a popped witness should be reusable in an out of order batch`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0, 10) }.build(Sense.MINIMIZE).authoritativeModel())
        val trail = LpBoundTrail(source)
        val lower = ExactLpSide(ExactLpNumber.of(1L))
        assertTrue(trail.assertBound(0, false, lower, 4))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2L)), 6))
        assertTrue(trail.pop(0))
        val updates = listOf(
            LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(3L)), 6, 0),
            LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(8L)), 2, 0),
        )

        assertEquals(LpBoundBatchResult.Applied(2), trail.assertBounds(updates))

        assertEquals(listOf(4L, 6L, 2L), trail.state.assertions.map { it.witness })
    }

    @Test
    fun `cancelled adoption should preserve the continuation target and successful adoption retire it`() {
        val source = assertNotNull(
            singleRowLp(longArrayOf(1), Relation.EQ, 1) { addVar(0, 10, cost = 1) }.authoritativeModel(),
        )
        for (stop in listOf(1, 2)) {
            val initial = LpExactState(source)
            val model = assertNotNull(initial.toWorkingModel())
            RevisedSimplex(model).use { solver ->
                assertNotNull(solver.solve())
                val basis = assertNotNull(solver.continuationBasis(model))
                var polls = 0

                assertFalse(solver.adopt(LpExactState(source), ExecutionControl { ++polls >= stop }))

                val retained = assertNotNull(solver.continuationBasis(model))
                assertContentEquals(basis.basicVars, retained.basicVars)
                assertContentEquals(basis.status, retained.status)
                assertNotNull(continueExactLp(model, retained).witness)
                assertTrue(solver.adopt(LpExactState(source)))
                assertNull(solver.continuationBasis(model))
            }
        }
    }

    @Test
    fun `failed numerical refresh should close the owner without publishing exact bounds`() {
        val source = assertNotNull(
            LpBuilder().apply { addVar(0, 10, cost = 1) }.build(Sense.MINIMIZE).authoritativeModel(),
        )
        val primary = IllegalStateException("refresh failure")
        val cleanup = IllegalStateException("cleanup failure")
        var fail = false
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
            object : PersistentLpSolver by delegate {
                override fun adopt(state: LpExactState, token: ExecutionControl): Boolean {
                    val accepted = delegate.adopt(state, token)
                    if (fail) throw primary
                    return accepted
                }
                override fun close() {
                    delegate.close()
                    if (fail) throw cleanup
                }
            }
        }
        LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { owner ->
            assertNotNull(owner.solve())
            val before = owner.state
            fail = true

            val failure = assertFailsWith<IllegalStateException> {
                owner.assertBounds(listOf(LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(2L)), 0, 0)))
            }

            assertSame(primary, failure)
            assertSame(cleanup, failure.suppressedExceptions.single())
            assertSame(before, owner.state)
            assertNull(owner.lastResult)
            assertNull(owner.solve())
            assertEquals(0L, owner.metrics.currentOwners)
        }
    }

    @Test
    fun `multi column conflict recovery restores earlier conflicting column on backjump`() {
        val source = exactModel(List(45) { exactColumn(0L, 10L) })
        val trail = LpBoundTrail(source)
        assertTrue(trail.push())
        assertTrue(trail.assertBound(40, false, ExactLpSide(ExactLpNumber.of(12L)), 1L))
        assertEquals(40, assertNotNull(trail.state.conflict).column)

        assertTrue(trail.push())
        assertTrue(trail.assertBound(5, false, ExactLpSide(ExactLpNumber.of(15L)), 2L))
        val innerConflict = assertNotNull(trail.state.conflict)
        assertEquals(5, innerConflict.column)
        assertEquals(2L, innerConflict.lower.witness)

        assertTrue(trail.push())
        assertTrue(trail.assertBound(5, true, ExactLpSide(ExactLpNumber.of(4L)), 3L))
        assertEquals(3L, assertNotNull(trail.state.conflict).upper.witness)

        assertTrue(trail.pop(1))
        val restoredConflict = assertNotNull(trail.state.conflict)
        assertEquals(40, restoredConflict.column)
        assertEquals(1L, restoredConflict.lower.witness)

        assertTrue(trail.pop(0))
        assertNull(trail.state.conflict)
    }

    @Test
    fun `batch assertions on wide models tighten and pop cleanly without mutating prior snapshots`() {
        val source = exactModel(List(1050) { exactColumn() })
        val trail = LpBoundTrail(source)
        val root = trail.state
        assertTrue(trail.push())
        val batch = listOf(
            LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(1L)), 1L, 1),
            LpBoundAssertion(31, true, ExactLpSide(ExactLpNumber.of(9L)), 2L, 1),
            LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(5L)), 3L, 1),
            LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(3L)), 4L, 1),
            LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(7L)), 5L, 1),
            LpBoundAssertion(500, true, ExactLpSide(ExactLpNumber.of(4L), strict = true), 6L, 1),
            LpBoundAssertion(1023, false, ExactLpSide(ExactLpNumber.of(2L)), 7L, 1),
            LpBoundAssertion(1024, true, ExactLpSide(ExactLpNumber.of(6L)), 8L, 1),
            LpBoundAssertion(1049, false, ExactLpSide(ExactLpNumber.of(8L)), 9L, 1),
        )

        assertEquals(LpBoundBatchResult.Applied(9), trail.assertBounds(batch))
        val tightened = trail.state

        assertEquals(listOf(0, 31, 32, 500, 1023, 1024, 1049), tightened.changedColumns)
        assertEquals(5L, tightened.activeSide(32, false)?.witness)
        assertEquals(ExactLpNumber.of(7L), tightened.model.column(32).bounds.lower?.number)
        assertEquals(true, tightened.model.column(500).bounds.upper?.strict)
        assertNull(root.activeSide(32, false))
        assertNull(root.model.column(1024).bounds.upper)

        assertTrue(trail.pop(0))
        assertTrue(trail.state.assertions.isEmpty())
        assertNull(trail.state.activeSide(32, false))
        assertNull(trail.state.model.column(1049).bounds.lower)
        assertEquals(5L, tightened.activeSide(32, false)?.witness)
    }

    @Test
    fun `deeply nested scope pushes and backjumps should preserve exact marks and bounds`() {
        val source = exactModel(List(4) { exactColumn(0L, 10_000L) })
        val trail = LpBoundTrail(source)
        val expectedMarks = IntArray(4096)
        var witness = 0L

        for (depth in 0 until 4096) {
            expectedMarks[depth] = trail.state.assertions.size
            assertTrue(trail.push())
            if (depth == 0 || depth == 6 || depth == 14 || depth == 62 || depth == 254 || depth == 1022 ||
                depth == 2047 || depth == 4095
            ) {
                val col = (witness % 4L).toInt()
                val bound = ExactLpNumber.of(witness + 1L)
                assertTrue(trail.assertBound(col, false, ExactLpSide(bound), witness))
                witness++
            }
        }

        val at4096 = trail.state
        assertEquals(4096, at4096.depth)
        assertEquals(expectedMarks.asList(), at4096.scopes)
        for (index in listOf(0, 1, 2, 6, 7, 14, 15, 62, 63, 254, 255, 1022, 1023, 2047, 2048, 4095)) {
            assertEquals(expectedMarks[index], at4096.scopeMark(index))
        }

        // pushToDepth from a deep stack appends only the new levels and stays atomic on cancellation.
        var cancelledPushes = 0
        assertFalse(
            trail.pushToDepth(4300, ExecutionControl { cancelledPushes >= 5 }) {
                cancelledPushes++
            },
        )
        assertSame(at4096, trail.state)

        var additionalPushes = 0
        assertTrue(trail.pushToDepth(4300, ExecutionControl.Never) { additionalPushes++ })
        assertEquals(203, additionalPushes)
        assertEquals(4300, trail.state.depth)
        assertEquals(at4096.assertions.size, trail.state.scopeMark(4096))
        assertEquals(at4096.assertions.size, trail.state.scopeMark(4299))

        for (target in listOf(4095, 2048, 1023, 255, 63, 15, 7, 3, 1, 0)) {
            assertTrue(trail.pop(target))
            val state = trail.state
            assertEquals(target, state.depth)
            assertEquals(expectedMarks[target], state.assertions.size)
            assertEquals(expectedMarks.slice(0 until target), state.scopes)
            val fresh = LpExactState(
                state.baseModel,
                state.assertions,
                state.scopes,
                matrixRevision = state.matrixRevision,
                boundRevision = state.boundRevision,
                objectiveRevision = state.objectiveRevision,
                popRevision = state.popRevision,
                changedColumns = state.changedColumns,
                rows = state.rows,
                rowRevision = state.rowRevision,
            )
            assertTrue(fresh.fullAuthorityEquals(state))
        }

        assertTrue(trail.resetRoot())
        assertEquals(0, trail.state.depth)
        assertTrue(trail.state.scopes.isEmpty())
        assertTrue(trail.state.assertions.isEmpty())
    }

    @Test
    fun `branching and repushing after pop should keep prior scope snapshots immutable`() {
        val source = exactModel(List(3) { exactColumn(0L, 1000L) })
        val trail = LpBoundTrail(source)
        val root = trail.state
        val branchA = LinkedHashMap<Int, Pair<LpExactState, List<Int>>>()
        var witness = 1L

        for (depth in 0 until 128) {
            assertTrue(trail.push())
            if (depth % 7 == 0) {
                assertTrue(trail.assertBound(depth % 3, false, ExactLpSide(ExactLpNumber.of(witness)), witness))
                witness++
            }
            val currentDepth = depth + 1
            if (currentDepth in listOf(5, 31, 64, 128)) {
                branchA[currentDepth] = trail.state to trail.state.scopes.toList()
            }
        }

        assertTrue(trail.pop(31))
        val forkAt31 = trail.state
        assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.of(900L)), 500L))
        assertTrue(trail.assertBound(1, true, ExactLpSide(ExactLpNumber.of(800L)), 501L))
        for (step in 31 until 128) {
            assertTrue(trail.push())
            if (step % 11 == 0) {
                assertTrue(trail.assertBound(2, true, ExactLpSide(ExactLpNumber.of(700L - step)), 600L + step))
            }
        }
        val branchB128 = trail.state
        val branchBScopes = branchB128.scopes.toList()

        assertTrue(trail.pop(5))
        assertTrue(trail.assertBound(2, false, ExactLpSide(ExactLpNumber.of(50L)), 900L))
        for (step in 5 until 64) {
            assertTrue(trail.push())
        }
        val branchC64 = trail.state

        assertTrue(root.scopes.isEmpty())
        assertEquals(31, forkAt31.depth)
        assertEquals(branchA.getValue(31).second, forkAt31.scopes)
        assertFalse(branchA.getValue(128).first.fullAuthorityEquals(branchB128))
        assertFalse(branchA.getValue(64).first.fullAuthorityEquals(branchC64))
        assertEquals(branchBScopes, branchB128.scopes)
        assertEquals(ExactLpNumber.of(50L), branchC64.activeSide(2, false)?.side?.number)

        for ((depth, entry) in branchA) {
            val (snapshot, expectedScopes) = entry
            assertEquals(depth, snapshot.depth)
            assertEquals(expectedScopes, snapshot.scopes)
            val fresh = LpExactState(
                snapshot.baseModel,
                snapshot.assertions,
                snapshot.scopes,
                matrixRevision = snapshot.matrixRevision,
                boundRevision = snapshot.boundRevision,
                objectiveRevision = snapshot.objectiveRevision,
                popRevision = snapshot.popRevision,
                changedColumns = snapshot.changedColumns,
                rows = snapshot.rows,
                rowRevision = snapshot.rowRevision,
            )
            assertTrue(fresh.fullAuthorityEquals(snapshot))
        }
    }

    @Test
    fun `empty nested scopes at scale should preserve marks across backjumps and repushes`() {
        val source = exactModel(listOf(exactColumn(0L, 100_000L)))
        val trail = LpBoundTrail(source)
        val checkpoints = LinkedHashMap<Int, LpExactState>()
        val targetCheckpoints = setOf(0, 1, 3, 7, 15, 63, 255, 1023, 4095, 8191, 8192)
        checkpoints[0] = trail.state

        for (depth in 1..8192) {
            assertTrue(trail.push())
            if (depth in targetCheckpoints) {
                checkpoints[depth] = trail.state
            }
        }

        val deepest = trail.state
        assertEquals(8192, deepest.depth)
        for ((depth, saved) in checkpoints) {
            assertEquals(depth, saved.depth)
            assertEquals(List(depth) { 0 }, saved.scopes)
            if (depth < 8192) assertEquals(0, deepest.scopeMark(depth))
        }

        for (depth in listOf(4095, 1023, 63, 7)) {
            assertTrue(trail.pop(depth))
            assertEquals(depth, trail.state.depth)
            assertEquals(checkpoints.getValue(depth).scopes, trail.state.scopes)
        }
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(42L)), 1L))
        assertTrue(trail.push())
        assertEquals(1, trail.state.scopeMark(7))
        assertEquals(0, deepest.scopeMark(7))
        assertTrue(deepest.assertions.isEmpty())
        assertEquals(8192, deepest.depth)
    }

    @Test
    fun `compacting deep scopes should remap dropped column marks`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 100L), exactColumn(0L, 100L)))
        val trail = LpBoundTrail(source)
        assertTrue(trail.assertBound(1, false, ExactLpSide(one), 1L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(one), 2L))
        assertTrue(trail.assertBound(1, true, ExactLpSide(ExactLpNumber.of(50L)), 3L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(1, false, ExactLpSide(ExactLpNumber.of(2L)), 4L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.of(80L)), 5L))
        val beforeCompact = trail.state
        assertEquals(listOf(1, 3, 4), beforeCompact.scopes)

        // Removing column 1 drops its assertions and shifts all subsequent scope marks.
        assertTrue(trail.compact(LpLayoutRemap(2, trail.state.rows, retainedColumns = listOf(0))))
        assertEquals(listOf(0, 1, 1), trail.state.scopes)
        assertEquals(listOf(2L, 5L), trail.state.assertions.map { it.witness })
        assertEquals(listOf(1, 3, 4), beforeCompact.scopes)
        assertTrue(trail.pop(2))
        assertEquals(listOf(2L), trail.state.assertions.map { it.witness })
        assertTrue(trail.pop(0))
        assertTrue(trail.state.assertions.isEmpty())
    }
}
