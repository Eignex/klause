package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpReplayTest {
    @Test
    fun `descending witness replay should release only retracted ids`() {
        val source = exactModel(listOf(exactColumn()))
        val events = buildList {
            add(LpExactReplayEvent.Assert(0, false, ExactLpSide(ExactLpNumber.of(0L)), Long.MAX_VALUE))
            add(LpExactReplayEvent.Push())
            for (id in 255L downTo 0L) {
                add(LpExactReplayEvent.Assert(0, false, ExactLpSide(ExactLpNumber.of(256L - id)), id))
            }
            add(LpExactReplayEvent.Pop(0))
            add(LpExactReplayEvent.Assert(0, false, ExactLpSide(ExactLpNumber.of(1L)), 0L))
        }
        val capture = LpExactCapture.capture(source, persistentSettings("descending witnesses"), events)

        val report = LpExactReplay.replay(LpExactCapture.decode(capture.encode()))

        assertNull(report.declinedEventIndex)
        val last = report.steps.last().state
        assertEquals(listOf(Long.MAX_VALUE, 0L), last.assertions.map { it.witness })
        val side = ExactLpSide(ExactLpNumber.of(2L))
        assertFalse(LpBoundTrail(last).assertBound(0, false, side, Long.MAX_VALUE))
        val nested = report.steps.dropLast(2).last().state
        assertFalse(LpBoundTrail(nested).assertBound(0, false, side, 127L))
    }

    @Test
    fun `column compaction replay should preserve exact bounds and rollback after retired rows`() {
        val source = LpBuilder().apply {
            addVar(0L, 4L)
            addVar(0L, 4L, cost = 1L)
        }.build(Sense.MINIMIZE)
        val one = ExactLpNumber.of(1L)
        val events = listOf(
            LpExactReplayEvent.Assert(0, false, ExactLpSide(one), 10L),
            LpExactReplayEvent.Push(),
            LpExactReplayEvent.Assert(1, false, ExactLpSide(one), 11L),
            LpExactReplayEvent.Append(
                LpScopedRow(
                    0L,
                    listOf(0 to one),
                    one,
                    exactColumn(0L),
                ),
                true,
            ),
            LpExactReplayEvent.Suspend(setOf(0L)),
            LpExactReplayEvent.Solve(),
            LpExactReplayEvent.CompactColumns(listOf(1)),
            LpExactReplayEvent.Solve(),
            LpExactReplayEvent.Pop(0),
            LpExactReplayEvent.Solve(),
        )
        val capture = LpExactCapture.capture(
            assertNotNull(source.authoritativeModel()),
            persistentSettings("compact columns"),
            events,
        )
        val decoded = LpExactCapture.decode(capture.encode())

        val report = LpExactReplay.replay(decoded)

        assertNull(report.declinedEventIndex)
        assertTrue(report.steps.all { it.accepted })
        assertEquals(
            listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.ZERO),
            report.steps.mapNotNull { it.result?.lowerBound },
        )
        val compacted = report.steps[7].state
        assertEquals(1, compacted.model.n)
        assertEquals(0, compacted.model.m)
        assertEquals(listOf(0), compacted.scopes)
        assertEquals(11L, compacted.activeSide(0, false)?.witness)
        assertEquals(listOf(BigFraction.ONE), report.steps[7].result?.exactPrimal)
        assertEquals(listOf(BigFraction.ZERO), report.steps.last().result?.exactPrimal)
        assertEquals(0L, assertNotNull(report.rowMetrics).currentOwners)
    }

    @Test
    fun `row replay should preserve interleaved persistent guards through nested backjumps`() {
        val minusOne = ExactLpNumber.of(-1L)
        val source = exactModel(listOf(exactColumn(0L, 10L)), costs = longArrayOf(1L))
        val logical = exactColumn(0L)
        val localGuard = ExactLpPremises(emptyList(), listOf(30))
        val events = listOf(
            LpExactReplayEvent.Push(),
            LpExactReplayEvent.Append(
                LpScopedRow(
                    1,
                    listOf(0 to minusOne),
                    ExactLpNumber.of(-4L),
                    logical,
                    ExactLpRow(false, premises = ExactLpPremises(emptyList(), listOf(10))),
                ),
                true,
            ),
            LpExactReplayEvent.Append(
                LpScopedRow(
                    2,
                    listOf(0 to minusOne),
                    ExactLpNumber.of(-2L),
                    logical,
                    ExactLpRow(false, premises = ExactLpPremises(emptyList(), listOf(20))),
                ),
                false,
            ),
            LpExactReplayEvent.Push(),
            LpExactReplayEvent.Append(
                LpScopedRow(
                    3,
                    listOf(0 to minusOne),
                    ExactLpNumber.of(-6L),
                    logical,
                    ExactLpRow(false, premises = localGuard),
                ),
                true,
            ),
            LpExactReplayEvent.Append(LpScopedRow(4, listOf(0 to minusOne), ExactLpNumber.of(-3L), logical), false),
            LpExactReplayEvent.Solve(),
            LpExactReplayEvent.Pop(1),
            LpExactReplayEvent.Solve(),
            LpExactReplayEvent.Pop(0),
            LpExactReplayEvent.Solve(),
            LpExactReplayEvent.Compact(),
            LpExactReplayEvent.Solve(),
        )
        val capture = LpExactCapture.capture(source, persistentSettings("scoped rows"), events)

        val replay = LpExactReplay.replay(LpExactCapture.decode(capture.encode()))

        assertNull(replay.declinedEventIndex)
        val results = replay.steps.mapNotNull { it.result }
        assertEquals(listOf(6L, 4L, 3L, 3L).map { BigFraction.ofLong(it) }, results.map { it.lowerBound })
        val deep = assertNotNull(results.first().bound?.support)
        assertEquals(3L, deep.state.rows.row(deep.rows.single().first).id)
        assertEquals(localGuard, deep.rows.single().second.premises)
        val final = replay.steps.last().state
        assertEquals(listOf(2L, 4L), final.rows.entries().map { it.id })
        val support = assertNotNull(results.last().bound?.support)
        assertEquals(4L, support.state.rows.row(support.rows.single().first).id)
    }

    @Test
    fun `invalid later row transitions should be rejected before any factory construction`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn()))
        val logical = exactColumn()
        val row = LpScopedRow(0, listOf(0 to one), zero, logical)
        val histories = listOf(
            listOf(
                LpExactReplayEvent.Append(row, true),
                LpExactReplayEvent.Deactivate(0),
                LpExactReplayEvent.Compact(),
                LpExactReplayEvent.Append(row, false),
            ),
            listOf(
                LpExactReplayEvent.Push(),
                LpExactReplayEvent.Append(LpScopedRow(0, listOf(0 to one), zero, logical, cost = one), true),
                LpExactReplayEvent.Pop(0),
            ),
            listOf(
                LpExactReplayEvent.Append(row, false),
                LpExactReplayEvent.Assert(1, true, ExactLpSide(zero), 1),
                LpExactReplayEvent.Deactivate(0),
            ),
            listOf(
                LpExactReplayEvent.Append(row, false),
                LpExactReplayEvent.Deactivate(0),
                LpExactReplayEvent.Compact(),
                LpExactReplayEvent.Solve(Basis(intArrayOf(1), arrayOf(VarStatus.FREE, VarStatus.BASIC))),
            ),
        )
        for (history in histories) {
            val factory = RecordingLpEngineFactory()
            val capture = LpExactCapture.capture(
                source,
                persistentSettings("invalid rows"),
                listOf(LpExactReplayEvent.Solve()) + history,
            )

            assertFails { LpExactReplay.replay(capture, LpSolveContext(engineFactory = factory)) }

            assertTrue(factory.calls.isEmpty())
        }
    }

    @Test
    fun `exact replay preflight should reject an unsupported later projection`() {
        val model = exactModel(listOf(exactColumn(0L)))
        val huge = ExactLpNumber.of(BigFraction.ofInteger(BIG_ONE shl 2048))
        val capture = LpExactCapture.capture(
            model,
            persistentSettings("unsupported projection"),
            listOf(LpExactReplayEvent.Solve(), LpExactReplayEvent.Assert(0, false, ExactLpSide(huge), 7L)),
        )

        assertFails { LpExactReplay.replay(capture) }
    }

    @Test
    fun `exact replay cancellation should decline before any event claim`() {
        val model = exactModel(listOf(exactColumn()))
        val settings = LpReplaySettings(
            "cancelled exact",
            0L,
            LpReplaySolverKind.PERSISTENT,
            componentSplit = false,
            cancellationPollLimit = 1,
        )

        val report = LpExactReplay.replay(LpExactCapture.capture(model, settings, listOf(LpExactReplayEvent.Solve())))

        assertEquals(-1, report.declinedEventIndex)
        assertTrue(report.steps.isEmpty())
    }

    private fun persistentSettings(label: String): LpReplaySettings = LpReplaySettings(
        label,
        0x4c50573034L,
        LpReplaySolverKind.PERSISTENT,
        componentSplit = false,
    )
}
