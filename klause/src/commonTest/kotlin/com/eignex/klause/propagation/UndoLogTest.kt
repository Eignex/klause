package com.eignex.klause.propagation

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.ir.values
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class UndoLogTest {
    @Test
    fun `Boolean replay and repinning keep trail positions across a page boundary`() {
        val state = recordingState(Problem(1_032, 0, emptyArray(), emptyList()))
        repeat(1_000) { assertTrue(state.pinBool(it, true)) }
        assertNull(state.runToFixpoint(allFactors = false))
        val before = state.mark()
        for (v in 1_000..1_031) assertTrue(state.pinBool(v, true))
        assertNull(state.runToFixpoint(allFactors = false))
        val retracted = ArrayList<Int>()
        state.unassignListener = { retracted.add(it) }

        state.undoTo(before)
        assertTrue(state.pinBool(1_031, false))

        assertEquals((1_031 downTo 1_000).toList(), retracted)
        assertEquals(true, state.boolValues[999])
        assertNull(state.boolValues[1_024])
        assertEquals(1_000, state.booleanReasons.positionAt(1_031))
        assertTrue(state.undoIsBoolAt(1_000))
        assertEquals(1_031, state.undoVarAt(1_000))
    }

    @Test
    fun `mixed journal reads preserve bound and hole rollback`() {
        val state = recordingState(Problem(1, 1, arrayOf(IntDomain(0, 5)), emptyList()))
        val before = state.mark()
        assertTrue(state.pinBool(0, true))
        assertTrue(state.tightenIntMin(0, 1))
        assertTrue(state.excludeIntValue(0, 3))
        assertNull(state.runToFixpoint(allFactors = false))
        val tags = (0 until state.undo.size).map(state.undo::tagAt)

        state.undoTo(before)

        assertEquals(listOf(0, 1, 2), tags)
        assertNull(state.boolValues[0])
        assertEquals(IntDomain(0, 5), state.intDomains[0])
    }

    @Test
    fun `sparse interior exclusion rollback restores exact survivors in one backjump`() {
        val values = LongArray(514) { it.toLong() * 128L }
        val initial = intDomainFromSurvivors(values)
        val state = recordingState(Problem(0, 1, arrayOf(initial), emptyList()))
        val before = state.mark()
        // Exclude interior values out of order to exercise sorting before the linear merge.
        for (k in 0 until 512) {
            val index = 1 + ((k * 37) % 512)
            assertTrue(state.excludeIntValue(0, index.toLong() * 128L))
        }
        assertEquals(2L, state.intDomains[0].valueCount)
        assertEquals(512, state.undo.size)

        state.undoTo(before)

        assertEquals(initial, state.intDomains[0])
        assertEquals(514, state.intDomains[0].values.size)
        assertFalse(state.holeHistHas(0, 128L))
        assertEquals(0, state.boundHistory.holeCount(0))
    }

    @Test
    fun `multi-level rollback handles carves before and after bound tightenings`() {
        val sparse = intDomainFromSurvivors(LongArray(20) { it.toLong() * 1_000L })
        val state = recordingState(Problem(0, 1, arrayOf(sparse), emptyList()))
        val mark1 = state.mark()

        assertTrue(state.excludeIntValue(0, 5_000L))
        assertTrue(state.excludeIntValue(0, 2_000L))
        val afterMark1 = state.intDomains[0]
        val mark2 = state.mark()

        assertTrue(state.excludeIntValue(0, 15_000L))
        assertTrue(state.tightenIntMin(0, 3_000L))
        assertTrue(state.excludeIntValue(0, 12_000L))
        assertTrue(state.excludeIntValue(0, 8_000L))
        val afterMark2 = state.intDomains[0]
        val mark3 = state.mark()

        assertTrue(state.excludeIntValue(0, 9_000L))
        assertTrue(state.tightenIntMax(0, 14_000L))
        assertTrue(state.excludeIntValue(0, 10_000L))

        state.undoTo(mark3)
        assertEquals(afterMark2, state.intDomains[0])
        assertTrue(state.holeHistHas(0, 8_000L))
        assertFalse(state.holeHistHas(0, 9_000L))

        state.undoTo(mark2)
        assertEquals(afterMark1, state.intDomains[0])
        assertTrue(state.holeHistHas(0, 2_000L))
        assertFalse(state.holeHistHas(0, 15_000L))

        state.undoTo(mark1)
        assertEquals(sparse, state.intDomains[0])
        assertEquals(0, state.boundHistory.holeCount(0))
    }

    @Test
    fun `interleaved multi-variable rollback restores all domain representations`() {
        val sparse = intDomainFromSurvivors(LongArray(32) { it.toLong() * 256L })
        val wide = IntDomain(0L, 10_000L)
        val narrow = IntDomain(0L, 30L)
        val multiWord = IntDomain(0L, 200L)
        val state = recordingState(Problem(1, 4, arrayOf(sparse, wide, narrow, multiWord), emptyList()))
        val before = state.mark()

        assertTrue(state.pinBool(0, true))
        assertTrue(state.excludeIntValue(0, 10L * 256L))
        assertTrue(state.excludeIntValue(1, 5_000L))
        assertTrue(state.excludeIntValue(2, 15L))
        assertTrue(state.excludeIntValue(3, 64L))
        assertTrue(state.excludeIntValue(0, 3L * 256L))
        assertTrue(state.excludeIntValue(1, 5_001L))
        assertTrue(state.excludeIntValue(3, 128L))
        assertTrue(state.excludeIntValue(2, 7L))
        assertTrue(state.excludeIntValue(0, 20L * 256L))
        assertTrue(state.excludeIntValue(1, 2_000L))
        assertTrue(state.excludeIntValue(3, 63L))
        assertTrue(state.tightenIntMax(2, 20L))
        assertTrue(state.excludeIntValue(2, 10L))

        state.undoTo(before)

        assertNull(state.boolValues[0])
        assertEquals(sparse, state.intDomains[0])
        assertEquals(wide, state.intDomains[1])
        assertEquals(narrow, state.intDomains[2])
        assertEquals(multiWord, state.intDomains[3])
        for (v in 0 until 4) assertEquals(0, state.boundHistory.holeCount(v))
    }

    @Test
    fun `retracting listener observes fixed value before batched interior carve restore`() {
        val sparse = intDomainFromSurvivors(LongArray(10) { it.toLong() * 500L })
        val state = recordingState(Problem(0, 1, arrayOf(sparse), emptyList()))
        val before = state.mark()
        assertTrue(state.excludeIntValue(0, 1_500L))
        assertTrue(state.excludeIntValue(0, 2_500L))
        assertTrue(state.tightenIntMin(0, 3_000L))
        assertTrue(state.tightenIntMax(0, 3_000L))

        var capturedFixed: Long? = null
        state.retractingListener = VariableUndoListener {
            val d = state.intDomains[it]
            if (d.isFixed && capturedFixed == null) capturedFixed = d.min
        }

        state.undoTo(before)

        assertEquals(3_000L, capturedFixed)
        assertEquals(sparse, state.intDomains[0])
    }
}
