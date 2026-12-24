package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpExactStateTest {
    @Test
    fun `replaced declared bounds should not inherit an asserted witness`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0L, 10L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        val side = ExactLpSide(ExactLpNumber.of(4L))
        val parent = LpExactState(source, listOf(LpBoundAssertion(0, false, side, 7L, 0)))
        val replacement = source.withBoundColumns(listOf(source.column(0).copy(
            bounds = ExactLpBounds(side, source.column(0).bounds.upper),
        )))

        val next = LpExactState(replacement,
            listOf(LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(3L)), 8L, 0)), previous = parent)

        val conflict = assertNotNull(next.conflict)
        assertEquals(-1L, conflict.lower.witness)
        assertEquals(8L, conflict.upper.witness)
        assertEquals(7L, parent.activeSide(0, false)?.witness)
    }

    @Test
    fun `assertion captures should remain independent across empty scopes and later edits`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0L, 10L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        val assertion = LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(4L)), 1L, 0)
        val supplied = mutableListOf(assertion)
        val parent = LpExactState(source, supplied)
        val trail = LpBoundTrail(parent)
        assertTrue(trail.push())
        val emptyScope = trail.state
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(7L)), 2L))

        supplied.clear()

        assertEquals(listOf(assertion), parent.assertions)
        assertEquals(listOf(assertion), emptyScope.assertions)
        assertEquals(2, trail.state.assertions.size)
        assertEquals(BigFraction.ofLong(7L), trail.state.activeSide(0, false)?.side?.number?.value)
        assertTrue(trail.pop(0))
        assertEquals(listOf(assertion), trail.state.assertions)
    }

    @Test
    fun `single appended bounds match a fresh exact replay`() {
        val source = assertNotNull(LpBuilder().apply { repeat(2) { addVar(0L, 10L) } }
            .build(Sense.MINIMIZE).authoritativeModel())
        val root = LpExactState(source)
        val existing = LpBoundAssertion(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L, 0)
        val parent = LpExactState(source, listOf(existing), previous = root)
        val cases = listOf(
            Triple(0, false, ExactLpSide(ExactLpNumber.of(2L))),
            Triple(0, true, ExactLpSide(ExactLpNumber.of(8L))),
            Triple(0, false, ExactLpSide(ExactLpNumber.of(-1L))),
            Triple(0, true, ExactLpSide(ExactLpNumber.of(11L))),
            Triple(0, false, ExactLpSide(ExactLpNumber.of(0L), strict = true)),
            Triple(0, true, ExactLpSide(ExactLpNumber.of(10L), strict = true)),
            Triple(1, false, ExactLpSide(ExactLpNumber.of(5L))),
            Triple(1, true, ExactLpSide(ExactLpNumber.of(3L))),
        )
        for ((column, upper, side) in cases) {
            val assertions = parent.assertions + LpBoundAssertion(column, upper, side, 2L, 0)

            val incremental = LpExactState(source, assertions, previous = parent)
            val fresh = LpExactState(source, assertions)

            for (j in 0 until source.numVars) {
                assertEquals(fresh.model.column(j), incremental.model.column(j))
                assertEquals(fresh.activeSide(j, false), incremental.activeSide(j, false))
                assertEquals(fresh.activeSide(j, true), incremental.activeSide(j, true))
            }
            assertEquals(fresh.conflict, incremental.conflict)
        }
    }

    @Test
    fun `probe descendants preserve parent and sibling bounds`() {
        for (upper in listOf(false, true)) {
            val source = assertNotNull(LpBuilder().apply {
                addVar(3L, 9L)
                addVar(0L, 10L)
            }.build(Sense.MINIMIZE).authoritativeModel())
            val parent = LpExactState(source)
            val parentView = assertNotNull(parent.ownerWorkingModel())
            val expectedParent = List(2) { parent.model.column(it) }
            val parentSides = List(2) { listOf(parent.activeSide(it, false), parent.activeSide(it, true)) }
            val child = assertNotNull(parent.probeBound(0, upper, 6L, LpProjectionMeter()))
            val childView = assertNotNull(child.ownerWorkingModel())
            val expectedChild = List(2) { child.model.column(it) }
            val childSides = List(2) { listOf(child.activeSide(it, false), child.activeSide(it, true)) }
            val sibling = assertNotNull(parent.probeBound(0, !upper, 6L, LpProjectionMeter()))
            val siblingView = assertNotNull(sibling.ownerWorkingModel())
            val expectedSibling = List(2) { sibling.model.column(it) }
            val siblingSides = List(2) { listOf(sibling.activeSide(it, false), sibling.activeSide(it, true)) }

            val descendant = assertNotNull(child.probeBound(1, !upper, 5L, LpProjectionMeter()))
            assertNotNull(descendant.ownerWorkingModel())

            assertEquals(expectedParent, List(2) { parent.model.column(it) })
            assertEquals(expectedChild, List(2) { child.model.column(it) })
            assertEquals(expectedSibling, List(2) { sibling.model.column(it) })
            for (j in 0..1) {
                assertEquals(parentSides[j], listOf(parent.activeSide(j, false), parent.activeSide(j, true)))
                assertEquals(childSides[j], listOf(child.activeSide(j, false), child.activeSide(j, true)))
                assertEquals(siblingSides[j], listOf(sibling.activeSide(j, false), sibling.activeSide(j, true)))
            }
            assertEquals(3.0, parentView.lowerD(0))
            assertEquals(9.0, parentView.upperD(0))
            assertEquals(if (upper) 3.0 else 6.0, childView.lowerD(0))
            assertEquals(if (upper) 6.0 else 9.0, childView.upperD(0))
            assertEquals(if (upper) 6.0 else 3.0, siblingView.lowerD(0))
            assertEquals(if (upper) 9.0 else 6.0, siblingView.upperD(0))
        }
    }

    @Test
    fun `appended conflicts retain the first column and its exact witnesses`() {
        for (order in listOf(listOf(0, 1), listOf(1, 0))) {
            val source = assertNotNull(LpBuilder().apply { repeat(2) { addVar(0L, 10L) } }
                .build(Sense.MINIMIZE).authoritativeModel())
            var state = LpExactState(source)
            for (column in order) {
                val assertion = LpBoundAssertion(column, false,
                    ExactLpSide(ExactLpNumber.of(11L)), column.toLong(), 0)
                state = LpExactState(source, state.assertions + assertion, previous = state)
            }
            val upper = LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(9L)), 2L, 0)

            val tightened = LpExactState(source, state.assertions + upper, previous = state)

            val conflict = assertNotNull(tightened.conflict)
            assertEquals(0, conflict.column)
            assertEquals(0L, conflict.lower.witness)
            assertEquals(2L, conflict.upper.witness)
            assertEquals(ExactLpNumber.of(11L), conflict.lower.side.number)
            assertEquals(ExactLpNumber.of(9L), conflict.upper.side.number)
        }
    }

    @Test
    fun `cached owner views should respect cancellation and caller projection isolation`() {
        val source = assertNotNull(LpBuilder().apply { addVar(3L, 9L) }.build(Sense.MINIMIZE).authoritativeModel())
        val state = LpExactState(source)
        val owner = assertNotNull(state.ownerWorkingModel())
        val caller = assertNotNull(state.toWorkingModel())
        assertNotNull(caller.doubleView).upper[0] = -1.0
        val meter = LpProjectionMeter(workLimit = 1L, allocationLimit = 0L)

        val repeated = assertNotNull(state.ownerWorkingModel(meter))

        assertSame(owner, repeated)
        assertEquals(9.0, repeated.upperD(0))
        assertEquals(1L, meter.work)
        assertEquals(0L, meter.allocation)
        assertNull(state.ownerWorkingModel(LpProjectionMeter(cancellation = ExecutionControl { true })))
        assertSame(owner, assertNotNull(state.ownerWorkingModel()))
    }

    @Test
    fun `incremental and fresh projections should agree after bound and structural edits`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val source = exactModel(
            listOf(exactColumn(0L, 10L), exactColumn(0L)),
            matrix = listOf(listOf(ExactLpEntry(0, third))),
            rhs = longArrayOf(1L),
            objective = ExactLpObjective(listOf(third, zero)),
        )
        val trail = LpBoundTrail(source)
        assertNotNull(trail.state.ownerWorkingModel())
        val edits = listOf<(LpBoundTrail) -> Boolean>(
            { it.push() },
            { it.assertBound(0, false, ExactLpSide(one, strict = true), 1L) },
            { it.pop(0) },
            { it.recenter(listOf(third)) },
            { it.replaceObjective(ExactLpObjective(listOf(one, zero), constant = third)) },
            { it.push() },
            { it.append(LpScopedRow(10L, listOf(0 to one), one, exactColumn()), scoped = true) },
            { it.assertBound(2, true, ExactLpSide(third), 2L) },
            { it.pop(0) },
            { it.compact() },
        )
        for (edit in edits) {
            assertTrue(edit(trail))
            val state = trail.state

            val incremental = assertNotNull(state.ownerWorkingModel())
            val fresh = assertNotNull(
                LpExactState(state.baseModel, state.assertions, state.scopes, rows = state.rows).toWorkingModel(),
            )

            assertEquals(fresh.n, incremental.n)
            assertEquals(fresh.m, incremental.m)
            for (i in 0 until fresh.m) {
                assertEquals(fresh.rhsD(i).toRawBits(), incremental.rhsD(i).toRawBits())
                assertEquals(fresh.rowStrict[i], incremental.rowStrict[i])
                assertEquals(fresh.rowGlobal[i], incremental.rowGlobal[i])
            }
            for (j in 0 until fresh.numVars) {
                assertEquals(fresh.costD(j).toRawBits(), incremental.costD(j).toRawBits())
                assertEquals(fresh.lowerD(j).toRawBits(), incremental.lowerD(j).toRawBits())
                assertEquals(fresh.upperD(j).toRawBits(), incremental.upperD(j).toRawBits())
                assertEquals(fresh.hasFiniteUpper(j), incremental.hasFiniteUpper(j))
            }
            assertEquals(fresh.objConstantD.toRawBits(), incremental.objConstantD.toRawBits())
            assertEquals(fresh.objectiveD(3.0).toRawBits(), incremental.objectiveD(3.0).toRawBits())
            assertSame(state, incremental.exactState)
        }
    }

    @Test
    fun `objective revisions should retain exact values and signed zero when rounding agrees`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(List(2) { exactColumn() }, costs = longArrayOf(1L, 0L))
        val trail = LpBoundTrail(source)
        val original = assertNotNull(trail.state.ownerWorkingModel())
        val denominator = BIG_ONE shl 100
        val roundedOne = ExactLpNumber.of(BigFraction.of(denominator + BIG_ONE, denominator))
        val negativeZero = ExactLpNumber.ofIeee(-0.0)
        assertTrue(trail.replaceObjective(ExactLpObjective(listOf(roundedOne, negativeZero))))

        val changed = assertNotNull(trail.state.ownerWorkingModel())

        assertEquals(original.costD(0).toRawBits(), changed.costD(0).toRawBits())
        assertEquals((-0.0).toRawBits(), changed.costD(1).toRawBits())
        assertEquals(roundedOne, assertNotNull(changed.exactState).model.objective.cost(0))
        assertEquals(one, assertNotNull(original.exactState).model.objective.cost(0))
        assertFalse(assertNotNull(original.exactState).fullAuthorityEquals(assertNotNull(changed.exactState)))
    }

    @Test
    fun `a declined objective projection should preserve its predecessor and allow retry`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(List(4) { exactColumn() })
        val trail = LpBoundTrail(source)
        val original = assertNotNull(trail.state.ownerWorkingModel())
        assertTrue(trail.replaceObjective(ExactLpObjective(List(4) { one })))
        var polls = 0

        assertNull(trail.state.ownerWorkingModel(LpProjectionMeter(allocationLimit = 0L)))
        assertNull(trail.state.ownerWorkingModel(LpProjectionMeter(cancellation = ExecutionControl { ++polls >= 8 })))

        assertEquals(0.0, original.costD(0))
        val retry = assertNotNull(trail.state.ownerWorkingModel())
        assertEquals(1.0, retry.costD(0))
        assertSame(trail.state, retry.exactState)
    }

    @Test
    fun `bound underflow status should follow tightening and rollback on either side`() {
        val zero = ExactLpNumber.of(0L)
        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2048))
        for (upper in listOf(false, true)) {
            val source = exactModel(listOf(exactColumn(0L, 10L)))
            val trail = LpBoundTrail(source)
            val root = assertNotNull(trail.state.toWorkingModel())
            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, upper, ExactLpSide(tiny), 0L))
            val underflowed = assertNotNull(trail.state.toWorkingModel())
            assertTrue(trail.assertBound(0, upper, ExactLpSide(if (upper) zero else ExactLpNumber.of(1L)), 1L))
            val recovered = assertNotNull(trail.state.toWorkingModel())

            assertEquals(false, trail.state.projectionLostNonzero(recovered))
            assertEquals(true, underflowed.exactState?.projectionLostNonzero(underflowed))
            assertTrue(trail.pop(0))
            val restored = assertNotNull(trail.state.toWorkingModel())
            assertEquals(false, trail.state.projectionLostNonzero(restored))
            assertEquals(false, root.exactState?.projectionLostNonzero(root))
        }
    }

    @Test
    fun `inactive strict rows should remove logical strictness integrality and sides`() {
        val model = exactModel(
            listOf(exactColumn(), exactColumn(0L)), rhs = longArrayOf(0L), rows = listOf(ExactLpRow(strict = true)),
        )
        val active = LpExactState(model)
        val inactive = LpExactState(model, rows = LpScopedRows.initial(1).deactivate(setOf(0)))

        assertTrue(assertNotNull(active.model.column(1).bounds.lower).strict)
        assertTrue(active.model.column(1).integral)
        assertFalse(inactive.model.row(0).strict)
        assertFalse(inactive.model.column(1).integral)
        assertNull(inactive.model.column(1).bounds.lower)
        assertTrue(model.row(0).strict)
        assertFalse(assertNotNull(model.column(1).bounds.lower).strict)
    }

    @Test
    fun `working projections should preserve rational authority and source metadata`() {
        val zero = ExactLpNumber.of(0L)
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val premises = ExactLpPremises(listOf(ExactLpPremise(8, true, third)))
        val model = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, third))),
            listOf(third),
            listOf(
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(third, strict = true)), third, false, 42),
                exactColumn(0L, 0L),
            ),
            listOf(ExactLpRow(false, true, premises)),
            ExactLpObjective(listOf(third, zero), third, third, third, Sense.MAXIMIZE),
        )
        val state = LpExactState(model)

        val working = assertNotNull(state.toWorkingModel())

        assertSame(state, working.exactState)
        assertTrue(model.sameAuthority(assertNotNull(working.exactState).baseModel))
        assertTrue(assertNotNull(state.model.column(1).bounds.lower).strict)
        assertNotNull(state.conflict)
        assertEquals(1.0 / 3.0, working.costD(0))
        assertEquals(1.0 / 3.0, working.rhsD(0))
        assertEquals(1.0 / 3.0, working.loShiftD(0))
        assertEquals(0L, working.cost[0])
        assertEquals(0L, working.rhs[0])
        assertEquals(0L, working.csc.colVal[0])
        assertEquals(42, working.tag[0])
        assertTrue(working.colContinuous[0])
        assertFalse(working.rowGlobal[0])
        assertTrue(working.rowStrict[0])
        assertEquals(Sense.MAXIMIZE, working.sense)
    }

    @Test
    fun `matrix compatibility should include exact input identity and row premises`() {
        val one = ExactLpNumber.of(1L)
        val model = exactModel(
            listOf(exactColumn(), exactColumn()), matrix = listOf(exactEntries(1L)), rhs = longArrayOf(1L),
        )
        val state = LpExactState(model)
        val ieee = exactModel(
            List(2) { model.column(it) },
            matrix = listOf(listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1.0)))),
            rhs = longArrayOf(1L),
            rows = listOf(model.row(0)),
            objective = model.objective,
        )

        assertFalse(state.sameMatrix(LpExactState(ieee)))
        assertFalse(state.sameMatrix(LpExactState(model.copy(rows = listOf(ExactLpRow(global = false))))))
        assertTrue(state.sameMatrix(LpExactState(model.recentered(listOf(one)))))
        assertTrue(state.sameMatrix(LpExactState(model.copy(objective = ExactLpObjective(listOf(one, one))))))
    }

    @Test
    fun `an underflowed bound should not authorize cost or scale underflow`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2048))
        val boundModel = exactModel(
            listOf(ExactLpColumn(ExactLpBounds(upper = ExactLpSide(tiny))), exactColumn()),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
        )
        assertEquals(0.0, assertNotNull(LpExactState(boundModel).toWorkingModel()).upperD(0))
        for (role in listOf("matrix", "cost", "scale")) {
            val model = ExactLpModel(
                listOf(listOf(ExactLpEntry(0, if (role == "matrix") tiny else one))),
                listOf(one),
                List(2) { exactColumn() },
                listOf(ExactLpRow()),
                ExactLpObjective(
                    listOf(if (role == "cost") tiny else zero, zero),
                    scale = if (role == "scale") tiny else one,
                ),
            )

            val state = LpExactState(model)
            val working = state.toWorkingModel()
            if (role == "matrix") {
                assertNotNull(working)
                assertSame(state, working.exactState)
                assertEquals(tiny, state.model.entries(0).single().number)
                assertEquals(0.0, assertNotNull(working.doubleView).colVal.single())
                assertEquals(LpMatrixProjectionStatus(1, 0), state.matrixProjectionStatus)
            } else {
                assertNull(working)
            }
        }
    }

    @Test
    fun `matrix underflow should preserve structural support and exact authority`() {
        val tiny = BigFraction.of(BIG_ONE, parseBigInt("1" + "0".repeat(400)))
        val source = exactModel(
            List(2) { exactColumn() },
            matrix = listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(tiny)))),
            rhs = longArrayOf(0L),
        )
        val state = LpExactState(source)

        val working = assertNotNull(state.toWorkingModel())

        assertEquals(1, working.csc.rowIdx.size)
        assertEquals(tiny, state.model.entries(0).single().number.value)
        assertEquals(LpMatrixProjectionStatus(1, 0), state.matrixProjectionStatus)
    }

    @Test
    fun `budget and cancellation declines should permit a later projection`() {
        val source = exactModel(listOf(exactColumn()))
        val state = LpExactState(source)

        assertNull(state.toWorkingModel(LpProjectionMeter(workLimit = 0L)))
        assertNull(state.toWorkingModel(LpProjectionMeter(cancellation = ExecutionControl { true })))

        assertFalse(state.matrixProjectionDeclined)
        assertNotNull(state.toWorkingModel())
    }

    @Test
    fun `multi chunk column bounds match a fresh exact replay across batches and backjumps`() {
        val columns = List(1060) { index ->
            if (index < 4) exactColumn(0L, 20L) else exactColumn()
        }
        val source = exactModel(columns)
        val trail = LpBoundTrail(source)
        val snapshots = ArrayList<LpExactState>()
        snapshots.add(trail.state)

        assertTrue(trail.push())
        assertEquals(
            LpBoundBatchResult.Applied(6),
            trail.assertBounds(
                listOf(
                    LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(2L)), 1L, 1),
                    LpBoundAssertion(31, true, ExactLpSide(ExactLpNumber.of(15L)), 2L, 1),
                    LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(4L)), 3L, 1),
                    LpBoundAssertion(1023, true, ExactLpSide(ExactLpNumber.of(9L)), 4L, 1),
                    LpBoundAssertion(1024, false, ExactLpSide(ExactLpNumber.of(3L), strict = true), 5L, 1),
                    LpBoundAssertion(1059, true, ExactLpSide(ExactLpNumber.of(8L)), 6L, 1),
                ),
            ),
        )
        snapshots.add(trail.state)

        assertTrue(trail.push())
        assertEquals(
            LpBoundBatchResult.Applied(5),
            trail.assertBounds(
                listOf(
                    LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(2L)), 7L, 2),
                    LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(6L)), 8L, 2),
                    LpBoundAssertion(1024, false, ExactLpSide(ExactLpNumber.of(3L)), 9L, 2),
                    LpBoundAssertion(1024, true, ExactLpSide(ExactLpNumber.of(7L)), 10L, 2),
                    LpBoundAssertion(1059, false, ExactLpSide(ExactLpNumber.of(5L)), 11L, 2),
                ),
            ),
        )
        snapshots.add(trail.state)

        assertTrue(trail.pop(1))
        snapshots.add(trail.state)
        assertTrue(trail.pop(0))
        snapshots.add(trail.state)

        for (state in snapshots) {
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
            assertEquals(fresh.conflict, state.conflict)
            for (j in listOf(0, 1, 31, 32, 33, 500, 1023, 1024, 1025, 1059)) {
                assertEquals(fresh.model.column(j), state.model.column(j))
                assertEquals(fresh.activeSide(j, false), state.activeSide(j, false))
                assertEquals(fresh.activeSide(j, true), state.activeSide(j, true))
            }
        }
    }

    @Test
    fun `diverging assertion prefixes match a fresh replay and preserve conflict order`() {
        val source = exactModel(List(40) { exactColumn(0L, 10L) })
        val shared = LpBoundAssertion(35, false, ExactLpSide(ExactLpNumber.of(12L)), 1L, 0)
        val first = LpBoundAssertion(2, false, ExactLpSide(ExactLpNumber.of(11L)), 2L, 0)
        val parent = LpExactState(source, listOf(shared, first))
        assertEquals(2, assertNotNull(parent.conflict).column)

        val replaced = listOf(
            shared,
            LpBoundAssertion(2, false, ExactLpSide(ExactLpNumber.of(4L)), 3L, 0),
            LpBoundAssertion(35, true, ExactLpSide(ExactLpNumber.of(9L)), 4L, 0),
        )
        val incremental = LpExactState(source, replaced, previous = parent)
        val fresh = LpExactState(source, replaced)

        assertTrue(fresh.fullAuthorityEquals(incremental))
        assertEquals(35, assertNotNull(incremental.conflict).column)
        assertEquals(fresh.conflict, incremental.conflict)
        assertEquals(ExactLpNumber.of(4L), incremental.activeSide(2, false)?.side?.number)
        assertEquals(ExactLpNumber.of(11L), parent.activeSide(2, false)?.side?.number)
    }

    @Test
    fun `assertion trail boundaries preserve order across appends and truncations`() {
        val source = exactModel(List(4) { exactColumn() })
        val trail = LpBoundTrail(source)
        val checkpoints = LinkedHashMap<Int, LpExactState>()

        for (index in 0 until 1030) {
            if (index == 0 || index == 31 || index == 32 || index == 33 || index == 1023 || index == 1024) {
                assertTrue(trail.push())
            }
            val col = index and 3
            val bound = ExactLpNumber.of((index / 4).toLong())
            assertTrue(trail.assertBound(col, false, ExactLpSide(bound), index.toLong()))
            if (index + 1 in listOf(32, 33, 1024, 1025, 1030)) {
                checkpoints[index + 1] = trail.state
            }
        }

        for ((expectedSize, snapshot) in checkpoints) {
            assertEquals(expectedSize, snapshot.assertions.size)
            assertEquals((expectedSize - 1).toLong(), snapshot.assertions.last().witness)
            assertEquals(0L, snapshot.assertions.first().witness)
        }

        assertTrue(trail.pop(5))
        assertEquals(1024, trail.state.assertions.size)
        assertTrue(trail.pop(2))
        assertEquals(32, trail.state.assertions.size)
        assertEquals(31L, trail.state.assertions.last().witness)
        assertTrue(trail.pop(0))
        assertTrue(trail.state.assertions.isEmpty())
        assertNull(trail.state.activeSide(0, false))
        assertEquals(1030, checkpoints.getValue(1030).assertions.size)
    }
}
