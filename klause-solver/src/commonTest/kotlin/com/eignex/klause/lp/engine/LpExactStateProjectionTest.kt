package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpExactStateProjectionTest {
    @Test
    fun `cached owner views should respect cancellation and caller projection isolation`() {
        val source = assertNotNull(LpBuilder().apply { addVar(3L, 9L) }.build(Sense.MINIMIZE).authoritativeModel())
        val state = LpExactState(source)
        val owner = assertNotNull(state.ownerWorkingModel())
        val caller = assertNotNull(state.toWorkingModel())
        assertNotNull(caller.doubleView).upper[0] = 0.0
        val meter = LpProjectionMeter(workLimit = 1L, allocationLimit = 0L)

        val repeated = assertNotNull(state.ownerWorkingModel(meter))

        assertSame(owner, repeated)
        assertEquals(9.0, repeated.upperD(0))
        assertEquals(true, state.projectionLostNonzero(caller))
        assertEquals(false, state.projectionLostNonzero(repeated))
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
                assertEquals(fresh.hasFiniteLower(j), incremental.hasFiniteLower(j))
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
            val source = exactModel(List(2) { exactColumn(0L, 10L) })
            val trail = LpBoundTrail(source)
            val root = assertNotNull(trail.state.ownerWorkingModel())
            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, upper, ExactLpSide(tiny), 0L))
            val underflowed = assertNotNull(trail.state.ownerWorkingModel())
            assertTrue(trail.assertBound(1, upper, ExactLpSide(tiny), 1L))
            assertNotNull(trail.state.ownerWorkingModel())
            val tighter = ExactLpSide(if (upper) zero else ExactLpNumber.of(1L))
            assertTrue(trail.assertBound(0, upper, tighter, 2L))
            val partial = assertNotNull(trail.state.ownerWorkingModel())
            assertEquals(true, trail.state.projectionLostNonzero(partial))
            assertTrue(trail.assertBound(1, upper, tighter, 3L))
            val recovered = assertNotNull(trail.state.ownerWorkingModel())

            assertEquals(false, trail.state.projectionLostNonzero(recovered))
            assertEquals(true, underflowed.exactState?.projectionLostNonzero(underflowed))
            assertTrue(trail.pop(0))
            val restored = assertNotNull(trail.state.ownerWorkingModel())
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
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(third, strict = true)), integral = false, tag = 42),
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
        assertTrue(working.cost.isEmpty())
        assertTrue(working.rhs.isEmpty())
        assertTrue(working.csc.colVal.isEmpty())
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
    fun `budget and cancellation declines should permit a later projection`() {
        val source = exactModel(listOf(exactColumn()))
        val state = LpExactState(source)

        assertNull(state.toWorkingModel(LpProjectionMeter(workLimit = 0L)))
        assertNull(state.toWorkingModel(LpProjectionMeter(cancellation = ExecutionControl { true })))

        assertNotNull(state.toWorkingModel())
    }

    @Test
    fun `owner projections keep independent snapshots across single-column branches and resets`() {
        val columnCount = 300
        val source = exactModel(List(columnCount) { index ->
            if (index % 3 == 0) exactColumn() else exactColumn(0L, 100L)
        })
        val trail = LpBoundTrail(source)
        val rootModel = assertNotNull(trail.state.ownerWorkingModel())

        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(5L)), 1L))
        val afterLower = assertNotNull(trail.state.ownerWorkingModel())

        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.of(12L)), 2L))
        assertTrue(trail.assertBound(260, false, ExactLpSide(ExactLpNumber.of(7L)), 3L))
        assertTrue(trail.assertBound(260, true, ExactLpSide(ExactLpNumber.of(20L)), 4L))
        val branchA = assertNotNull(trail.state.ownerWorkingModel())

        assertTrue(trail.pop(1))
        val resetToOne = assertNotNull(trail.state.ownerWorkingModel())

        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.of(9L)), 5L))
        assertTrue(trail.assertBound(299, false, ExactLpSide(ExactLpNumber.of(3L)), 6L))
        val branchB = assertNotNull(trail.state.ownerWorkingModel())

        assertFalse(rootModel.hasFiniteLower(0))
        assertFalse(rootModel.hasFiniteUpper(0))
        assertTrue(afterLower.hasFiniteLower(0))
        assertEquals(5.0, afterLower.lowerD(0))
        assertFalse(afterLower.hasFiniteUpper(0))

        assertEquals(12.0, branchA.upperD(0))
        assertEquals(7.0, branchA.lowerD(260))
        assertEquals(20.0, branchA.upperD(260))
        assertEquals(0.0, branchA.lowerD(299))

        assertTrue(resetToOne.hasFiniteLower(0))
        assertEquals(5.0, resetToOne.lowerD(0))
        assertFalse(resetToOne.hasFiniteUpper(0))
        assertEquals(0.0, resetToOne.lowerD(260))
        assertEquals(100.0, resetToOne.upperD(260))

        assertEquals(9.0, branchB.upperD(0))
        assertEquals(3.0, branchB.lowerD(299))
        assertEquals(0.0, branchB.lowerD(260))
    }

    @Test
    fun `repeated single-column owner projections avoid full vector copies and match fresh replay`() {
        val columnCount = 512
        val source = exactModel(List(columnCount) { index ->
            if (index % 4 == 0) exactColumn() else exactColumn(0L, 1000L)
        })
        val trail = LpBoundTrail(source)
        val rootModel = assertNotNull(trail.state.ownerWorkingModel())
        var witness = 1L
        var totalVectorWork = 0L
        var totalAllocation = 0L
        val snapshots = ArrayList<Pair<LpExactState, LpModel>>()

        for (col in 0 until columnCount) {
            val upper = (col and 1) == 1
            val bound = if (upper) ExactLpNumber.of(500L - (col % 100)) else ExactLpNumber.of(1L + (col % 50))
            if (col % 5 == 0) {
                assertEquals(
                    LpBoundBatchResult.Applied(2),
                    trail.assertBounds(
                        listOf(
                            LpBoundAssertion(col, upper, ExactLpSide(bound), witness++, 0),
                            LpBoundAssertion(col, !upper, ExactLpSide(ExactLpNumber.of(250L)), witness++, 0),
                        ),
                    ),
                )
            } else {
                assertTrue(trail.assertBound(col, upper, ExactLpSide(bound), witness++))
            }
            val meter = LpProjectionMeter()
            val projected = assertNotNull(trail.state.ownerWorkingModel(meter))
            totalVectorWork += meter.vectorWork
            totalAllocation += meter.allocation
            if (col in intArrayOf(0, 15, 16, 255, 256, 511)) {
                snapshots.add(trail.state to projected)
            }
        }

        // Full-vector copying across 512 single-column steps would exceed 512 * 512 * 8 bytes (~2 MB) and 262k work.
        assertTrue(totalVectorWork < columnCount.toLong() * 140L)
        assertTrue(totalAllocation < columnCount.toLong() * 2048L)

        for (col in 0 until columnCount) {
            if (col % 4 == 0) {
                assertFalse(rootModel.hasFiniteLower(col))
                assertFalse(rootModel.hasFiniteUpper(col))
            } else {
                assertEquals(0.0, rootModel.lowerD(col))
                assertEquals(1000.0, rootModel.upperD(col))
            }
        }

        for ((state, incremental) in snapshots) {
            val fresh = assertNotNull(
                LpExactState(state.baseModel, state.assertions, state.scopes, rows = state.rows).toWorkingModel(),
            )
            for (j in 0 until fresh.numVars) {
                assertEquals(fresh.hasFiniteLower(j), incremental.hasFiniteLower(j))
                assertEquals(fresh.hasFiniteUpper(j), incremental.hasFiniteUpper(j))
                assertEquals(fresh.lowerD(j).toRawBits(), incremental.lowerD(j).toRawBits())
                assertEquals(fresh.upperD(j).toRawBits(), incremental.upperD(j).toRawBits())
                assertEquals(fresh.costD(j).toRawBits(), incremental.costD(j).toRawBits())
            }
        }
    }
}
