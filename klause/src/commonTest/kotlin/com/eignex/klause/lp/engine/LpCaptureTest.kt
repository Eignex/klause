package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpCaptureTest {
    @Test
    fun `bounded exact encoding should retain the complete wire format`() {
        val model = assertNotNull(LpBuilder().apply { addVar(0L, 3L, cost = 1L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        val capture = LpExactCapture.capture(model, LpReplaySettings("bounded", 1L), emptyList())

        val bytes = assertNotNull(capture.encodeWithin(4096, 65_536, ExecutionControl.Never))

        assertContentEquals(capture.encode(), bytes)
        assertContentEquals(bytes, LpExactCapture.decode(bytes).encode())
    }

    @Test
    fun `bounded exact encoding should withhold partial or cancelled payloads`() {
        val model = assertNotNull(LpBuilder().apply { addVar(0L, 3L, cost = 1L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        val capture = LpExactCapture.capture(model, LpReplaySettings("bounded", 1L), emptyList())

        assertNull(capture.encodeWithin(0, 65_536, ExecutionControl.Never))
        assertNull(capture.encodeWithin(4096, 8, ExecutionControl.Never))
        assertNull(capture.encodeWithin(4096, 65_536, ExecutionControl { true }))
    }

    @Test
    fun `mixed structural capture should restore scoped rows without dropping permanent definitions`() {
        val source = assertNotNull(
            LpBuilder().apply { addVar(0L, 3L, cost = 1L) }
                .build(Sense.MINIMIZE).authoritativeModel(),
        )
        val logical = ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L))))
        val rows = listOf(
            LpScopedRow(0L, listOf(0 to ExactLpNumber.of(-1L)), ExactLpNumber.of(-1L), logical),
            LpScopedRow(1L, listOf(0 to ExactLpNumber.of(-1L)), ExactLpNumber.of(-2L), logical),
        )
        val capture = LpExactCapture.capture(
            source,
            LpReplaySettings(
                "mixed-rows",
                1L,
                componentSplit = false,
                solverKind = LpReplaySolverKind.PERSISTENT,
            ),
            listOf(
                LpExactReplayEvent.Push(),
                LpExactReplayEvent.Extend(emptyList(), rows, true, setOf(0L)),
                LpExactReplayEvent.Solve(),
                LpExactReplayEvent.Pop(0),
                LpExactReplayEvent.Solve(),
            ),
        )

        val decoded = LpExactCapture.decode(capture.encode())
        val report = LpExactReplay.replay(decoded)

        assertContentEquals(capture.encode(), decoded.encode())
        assertEquals(setOf(0L), (decoded.events[1] as LpExactReplayEvent.Extend).permanentRows)
        assertTrue(report.steps.all { it.accepted })
        assertEquals(listOf(BigFraction.ofLong(2L), BigFraction.ONE), report.steps.mapNotNull { it.result?.lowerBound })
    }

    @Test
    fun `structural capture should replay new columns with exact origins costs and row guards`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val source = ExactLpModel(
            listOf(emptyList()),
            emptyList(),
            listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(one)))),
            emptyList(),
            ExactLpObjective(listOf(one)),
        )
        val column = LpStructuralColumn(
            ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(one)), third, false, 7),
            third,
        )
        val row = LpScopedRow(
            5,
            listOf(0 to third, 1 to one),
            one,
            ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ExactLpRow(false, premises = ExactLpPremises(emptyList(), listOf(11))),
        )
        val capture = LpExactCapture.capture(
            source,
            LpReplaySettings(
                "structural-extension",
                1L,
                componentSplit = false,
                solverKind = LpReplaySolverKind.PERSISTENT,
            ),
            listOf(LpExactReplayEvent.Push(), LpExactReplayEvent.Extend(listOf(column), listOf(row), true)),
        )

        val decoded = LpExactCapture.decode(capture.encode())
        val report = LpExactReplay.replay(decoded)

        assertContentEquals(capture.encode(), decoded.encode())
        assertNull(report.declinedEventIndex)
        val state = report.steps.last().state
        assertEquals(column.column, state.baseModel.column(1))
        assertEquals(third, state.model.objective.cost(1))
        assertEquals(row.metadata, state.model.row(0))
        assertEquals(5L, state.rows.row(0).id)
    }

    @Test
    fun `scoped row replay should retain fractional coefficients and signed zero`() {
        val zero = ExactLpNumber.of(0L)
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val negativeZero = ExactLpNumber.ofIeee(-0.0)
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 3L)
            addVar(0L, 3L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val columns = intArrayOf(0, 1)
        val coefficients = arrayOf(third, negativeZero)
        val terms = ExactLpRowTerms.fromColumns(columns) { coefficients[it] }
        val row = LpScopedRow(0L, terms, zero, ExactLpColumn(ExactLpBounds()))
        columns.reverse()
        coefficients.reverse()
        val capture = LpExactCapture.capture(
            source,
            LpReplaySettings(
                "scoped-row-terms",
                1L,
                componentSplit = false,
                solverKind = LpReplaySolverKind.PERSISTENT,
            ),
            listOf(LpExactReplayEvent.Append(row, false)),
        )

        val decoded = LpExactCapture.decode(capture.encode())
        val report = LpExactReplay.replay(decoded)

        assertContentEquals(capture.encode(), decoded.encode())
        assertNull(report.declinedEventIndex)
        val model = report.steps.single().state.baseModel
        assertEquals(ExactLpEntry(0, third), model.entries(0).single())
        assertEquals(ExactLpEntry(0, negativeZero), model.entries(1).single())
    }

    @Test
    fun `row state keys should distinguish identity lifetime tombstones and retired high water`() {
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(emptyList()),
            listOf(zero),
            listOf(ExactLpColumn(ExactLpBounds()), ExactLpColumn(ExactLpBounds())),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero)),
        )
        val original = LpExactState(source)
        val key = assertNotNull(LpExactCapture.stateKey(original))
        val variants = listOf(
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(1, null)), 1)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, 0)), 0)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, null, false)), 0)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, null)), 2)),
            LpExactState(source, rowRevision = 1),
        )
        for (variant in variants) {
            assertFalse(original.fullAuthorityEquals(variant))
            assertFalse(key.contentEquals(assertNotNull(LpExactCapture.stateKey(variant))))
        }
    }

    @Test
    fun `exact capture should preserve all numeric and source authority`() {
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val negativeZero = ExactLpNumber.ofIeee(-0.0)
        val premises = ExactLpPremises(listOf(ExactLpPremise(7, true, third)), listOf(11, -13))
        val model = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, third)), listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(0.1)))),
            listOf(third),
            listOf(
                ExactLpColumn(ExactLpBounds(), third, integral = false, tag = 17),
                ExactLpColumn(ExactLpBounds(ExactLpSide(negativeZero), ExactLpSide(negativeZero))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(third, strict = true, premises))),
            ),
            listOf(ExactLpRow(global = false, strict = true, premises)),
            ExactLpObjective(listOf(third, negativeZero, third), third, third, third, Sense.MAXIMIZE),
        )
        val basis = Basis(intArrayOf(2), arrayOf(VarStatus.FREE, VarStatus.FIXED, VarStatus.BASIC), false)
        val events = listOf(
            LpExactReplayEvent.Push(),
            LpExactReplayEvent.Assert(0, false, ExactLpSide(third, true, premises), 29L),
            LpExactReplayEvent.Objective(model.objective),
            LpExactReplayEvent.Recenter(listOf(third, negativeZero)),
            LpExactReplayEvent.Solve(basis),
            LpExactReplayEvent.Pop(0),
        )
        val capture = LpExactCapture.capture(model, LpReplaySettings("exact", 31L), events)
        basis.status[0] = VarStatus.AT_LOWER

        val decoded = LpExactCapture.decode(capture.encode())

        assertTrue(model.sameAuthority(decoded.model))
        assertContentEquals(capture.encode(), decoded.encode())
        val restoredBasis = assertNotNull((decoded.events[4] as LpExactReplayEvent.Solve).warm)
        assertEquals(VarStatus.FREE, restoredBasis.status[0])
        assertEquals(VarStatus.FIXED, restoredBasis.status[1])
        restoredBasis.status[0] = VarStatus.AT_UPPER
        assertEquals(VarStatus.FREE, assertNotNull((decoded.events[4] as LpExactReplayEvent.Solve).warm).status[0])
        assertEquals((-0.0).toRawBits(), decoded.model.column(1).bounds.lower?.number?.ieeeBits)
    }

    @Test
    fun `exact capture should decode versions 2 3 and 5 and reject version 4`() {
        val zero = ExactLpNumber.of(0L)
        val model = ExactLpModel(
            listOf(emptyList()),
            emptyList(),
            listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))),
            emptyList(),
            ExactLpObjective(listOf(zero)),
        )
        val bytes = LpExactCapture.capture(model, LpReplaySettings("versions", 0L), listOf(LpExactReplayEvent.Push()))
            .encode()

        for (version in listOf(2, 3, 5)) {
            val decoded = LpExactCapture.decode(bytes.copyOf().also { it[11] = version.toByte() })
            assertTrue(model.sameAuthority(decoded.model))
        }
        assertFails { LpExactCapture.decode(bytes.copyOf().also { it[11] = 4 }) }
    }

    @Test
    fun `exact capture should reject unknown format and event versions`() {
        val zero = ExactLpNumber.of(0L)
        val model = ExactLpModel(
            listOf(emptyList()),
            emptyList(),
            listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))),
            emptyList(),
            ExactLpObjective(listOf(zero)),
        )
        val bytes = LpExactCapture.capture(
            model,
            LpReplaySettings("version", 0L),
            listOf(LpExactReplayEvent.Push()),
        ).encode()
        val badFormat = bytes.copyOf().also { it[11] = 99 }
        val badEvent = bytes.copyOf().also { it[it.lastIndex] = 99 }

        assertFails { LpExactCapture.decode(badFormat) }
        assertFails { LpExactCapture.decode(badEvent) }
        assertFails { LpExactCapture.decode(bytes + byteArrayOf(1)) }
    }

    @Test
    fun `exact state keys should distinguish weaker witnesses and restored revisions`() {
        val zero = ExactLpNumber.of(0L)
        val model = ExactLpModel(
            listOf(emptyList()),
            emptyList(),
            listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))),
            emptyList(),
            ExactLpObjective(listOf(zero)),
        )
        val trail = LpBoundTrail(model)
        val first = assertNotNull(LpExactCapture.stateKey(trail.state))
        assertTrue(trail.push(ExecutionControl.Never))
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(-1L)), 1L, ExecutionControl.Never))
        val weak = assertNotNull(LpExactCapture.stateKey(trail.state))
        assertTrue(trail.state.model.sameAuthority(model))
        assertFalse(first.contentEquals(weak))
        assertTrue(trail.pop(0, ExecutionControl.Never))
        val popped = assertNotNull(LpExactCapture.stateKey(trail.state))
        assertTrue(trail.state.model.sameAuthority(model))
        assertFalse(first.contentEquals(popped))
        assertContentEquals(popped, LpExactCapture.stateKey(trail.state))
    }

    @Test
    fun `the exact state key should decline oversized rational bytes below the value budget`() {
        val large = ExactLpNumber.of(BigFraction.of(BIG_ONE shl 4096, BIG_ONE))
        val model = ExactLpModel(
            List(40) { emptyList() },
            emptyList(),
            List(40) { ExactLpColumn(ExactLpBounds(), origin = large) },
            emptyList(),
            ExactLpObjective(List(40) { ExactLpNumber.of(0L) }),
        )

        assertNull(LpExactCapture.stateKey(LpExactState(model)))
    }

    @Test
    fun `integer model capture should reject exact projection and round trip native status`() {
        val zero = ExactLpNumber.of(0L)
        val model = ExactLpModel(
            listOf(emptyList()),
            emptyList(),
            listOf(ExactLpColumn(ExactLpBounds())),
            emptyList(),
            ExactLpObjective(listOf(zero)),
        )
        val working = assertNotNull(LpExactState(model).toWorkingModel())

        assertFailsWith<IllegalArgumentException> { LpCapturedModel.capture(working) }
        assertNull(LpCapturedModel.captureOrNull(working))
        val freeBasis = Basis(intArrayOf(), arrayOf(VarStatus.FREE))
        val fixedBasis = Basis(intArrayOf(), arrayOf(VarStatus.FIXED))
        assertEquals(
            VarStatus.FREE,
            LpCapturedBasis.capture(freeBasis).toBasis(booleanArrayOf(false), 0).status.single(),
        )
        assertEquals(
            VarStatus.FIXED,
            LpCapturedBasis.capture(fixedBasis).toBasis(booleanArrayOf(true), 0).status.single(),
        )
    }

    @Test
    fun `capture should round trip every authoritative model field losslessly`() {
        val large = (1L shl 53) + 19L
        val nanBits = 0x7ff8000000000042L
        val model = LpModel(
            n = 2,
            m = 2,
            csc = Csc(intArrayOf(0, 2, 3), intArrayOf(0, 1, 1), longArrayOf(large, -7L, 11L)),
            rhs = longArrayOf(large + 1L, Long.MIN_VALUE + 41L),
            cost = longArrayOf(large + 2L, -13L, 0L, 0L),
            upper = longArrayOf(large + 3L, 0L, 0L, Long.MAX_VALUE),
            hasUpper = booleanArrayOf(true, false, false, true),
            loShift = longArrayOf(-large, 17L),
            objConstant = large + 4L,
            sense = Sense.MAXIMIZE,
            tag = intArrayOf(31, -9),
            rowGlobal = booleanArrayOf(false, true),
            rowStrict = booleanArrayOf(true, false),
            rowPremises = arrayOf(
                LpRowPremises(
                    intArrayOf(8, 3),
                    booleanArrayOf(true, false),
                    longArrayOf(large + 5L, -large),
                    intArrayOf(71, -72),
                ),
                null,
            ),
            flippedRhs = longArrayOf(large + 6L, -23L),
            lower = longArrayOf(-large, 1L, 0L, 0L),
            hasLower = booleanArrayOf(false, true, true, true),
            colContinuous = booleanArrayOf(true, false),
            doubleView = LpDoubleView(
                intArrayOf(0, 1, 3),
                intArrayOf(1, 0, 1),
                doubleArrayOf(Double.fromBits(nanBits), Double.POSITIVE_INFINITY, -0.0),
                doubleArrayOf(Double.NEGATIVE_INFINITY, Double.fromBits(nanBits)),
                doubleArrayOf(-0.0, Double.POSITIVE_INFINITY, 0.0, Double.NaN),
                doubleArrayOf(Double.POSITIVE_INFINITY, -0.0, 0.0, Double.NEGATIVE_INFINITY),
                booleanArrayOf(false, true, false, true),
                Double.fromBits(nanBits),
                doubleArrayOf(-0.0, Double.NEGATIVE_INFINITY),
                lower = doubleArrayOf(Double.NEGATIVE_INFINITY, -0.0, 0.0, Double.POSITIVE_INFINITY),
                hasLower = booleanArrayOf(false, true, true, true),
            ),
        )
        val settings = LpReplaySettings(
            "lossless",
            large,
            LpReplaySolverKind.TABLEAU,
            componentSplit = false,
            cancellationPollLimit = 3,
            pivotLimit = 17,
            workLimit = large + 7L,
            refactorUpdateLimit = 61,
            trackDegeneracy = true,
        )

        val capture = LpCapture.capture(
            model,
            settings,
            listOf(
                LpReplayEvent.Solve(),
                LpReplayEvent.ObjectiveSwap(
                    longArrayOf(1L, 2L, 0L, 0L),
                    longArrayOf(nanBits, (-0.0).toRawBits(), 0L, Double.POSITIVE_INFINITY.toRawBits()),
                    large + 8L,
                    nanBits,
                ),
            ),
        )

        val decoded = LpCapture.decode(capture.encode())
        val restored = decoded.model.toModel()

        assertContentEquals(capture.encode(), decoded.encode())
        assertEquals(LpNumericAuthority.IEEE754_BITS_SOURCE_RATIONAL_ABSENT, decoded.model.numericAuthority)
        assertModelEquals(model, restored)
        assertContentEquals(intArrayOf(8, 3), assertNotNull(restored.rowPremises[0]).vars)
        assertNull(restored.rowPremises[1])
    }

    @Test
    fun `capture decoding should reject unknown versions and malformed bytes`() {
        val capture = LpCapture.capture(
            LpBuilder().build(Sense.MINIMIZE),
            LpReplaySettings("versions", 0L),
            listOf(LpReplayEvent.Solve()),
        )
        val unknownCapture = capture.encode().also { bytes ->
            bytes[8] = 0
            bytes[9] = 0
            bytes[10] = 0
            bytes[11] = 99
        }
        val truncated = capture.encode().copyOf(capture.encode().size - 1)
        val unknownEvent = capture.encode().also { bytes ->
            val eventOffset = bytes.size - 9
            bytes[eventOffset] = 0
            bytes[eventOffset + 1] = 0
            bytes[eventOffset + 2] = 0
            bytes[eventOffset + 3] = 99
        }
        val unknownSolverKind = capture.encode().also { bytes ->
            val solverKindOffset = 8 + 4 + 4 + "versions".encodeToByteArray().size + 8
            bytes[solverKindOffset] = 0
            bytes[solverKindOffset + 1] = 0
            bytes[solverKindOffset + 2] = 0
            bytes[solverKindOffset + 3] = 99
        }

        assertFailsWith<IllegalArgumentException> { LpCapture.decode(unknownCapture) }
        assertFailsWith<IllegalArgumentException> { LpCapture.decode(truncated) }
        assertFails { LpCapture.decode(unknownEvent) }
        assertFails { LpCapture.decode(unknownSolverKind) }
        assertFailsWith<IllegalArgumentException> {
            LpCapture(
                LP_CAPTURE_VERSION,
                capture.settings,
                capture.model,
                listOf(LpReplayEvent.Solve(eventVersion = LP_EVENT_VERSION + 1)),
            ).validateFormat()
        }
    }

    private fun assertModelEquals(expected: LpModel, actual: LpModel) {
        assertEquals(expected.n, actual.n)
        assertEquals(expected.m, actual.m)
        assertContentEquals(expected.csc.colPtr, actual.csc.colPtr)
        assertContentEquals(expected.csc.rowIdx, actual.csc.rowIdx)
        assertContentEquals(expected.csc.colVal, actual.csc.colVal)
        assertContentEquals(expected.rhs, actual.rhs)
        assertContentEquals(expected.cost, actual.cost)
        assertContentEquals(expected.lower, actual.lower)
        assertContentEquals(expected.hasLower, actual.hasLower)
        assertContentEquals(expected.upper, actual.upper)
        assertContentEquals(expected.hasUpper, actual.hasUpper)
        assertContentEquals(expected.loShift, actual.loShift)
        assertEquals(expected.objConstant, actual.objConstant)
        assertEquals(expected.sense, actual.sense)
        assertContentEquals(expected.tag, actual.tag)
        assertContentEquals(expected.rowGlobal, actual.rowGlobal)
        assertContentEquals(expected.rowStrict, actual.rowStrict)
        assertContentEquals(expected.flippedRhs, actual.flippedRhs)
        assertContentEquals(expected.colContinuous, actual.colContinuous)
        val expectedDouble = assertNotNull(expected.doubleView)
        val actualDouble = assertNotNull(actual.doubleView)
        assertContentEquals(expectedDouble.colPtr, actualDouble.colPtr)
        assertContentEquals(expectedDouble.rowIdx, actualDouble.rowIdx)
        assertContentEquals(expectedDouble.colVal.map(Double::toRawBits), actualDouble.colVal.map(Double::toRawBits))
        assertContentEquals(expectedDouble.rhs.map(Double::toRawBits), actualDouble.rhs.map(Double::toRawBits))
        assertContentEquals(expectedDouble.cost.map(Double::toRawBits), actualDouble.cost.map(Double::toRawBits))
        assertContentEquals(expectedDouble.lower.map(Double::toRawBits), actualDouble.lower.map(Double::toRawBits))
        assertContentEquals(expectedDouble.hasLower, actualDouble.hasLower)
        assertContentEquals(expectedDouble.upper.map(Double::toRawBits), actualDouble.upper.map(Double::toRawBits))
        assertContentEquals(expectedDouble.hasUpper, actualDouble.hasUpper)
        assertEquals(expectedDouble.objConstant.toRawBits(), actualDouble.objConstant.toRawBits())
        assertContentEquals(expectedDouble.loShift.map(Double::toRawBits), actualDouble.loShift.map(Double::toRawBits))
    }
}
