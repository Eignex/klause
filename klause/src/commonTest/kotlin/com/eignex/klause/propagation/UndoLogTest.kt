package com.eignex.klause.propagation

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.klause.util.SharingMemoryStatus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class UndoLogTest {
    @Test
    fun `Boolean appends retain less observed journal capacity than mixed appends`() {
        val boolJournal = UndoLog(pagedBool = true)
        val mixedJournal = UndoLog()
        repeat(2_049) { v ->
            boolJournal.add(0, v)
            mixedJournal.add(0, v)
        }

        fun observe(journal: UndoLog): Long {
            val observation = SharingMemoryObservation(1_000, 32, { false }, {})
            var bytes = 0L
            val snapshot = observation.snapshot { bytes = journal.observeEntryMemory(observation) }
            assertEquals(SharingMemoryStatus.COMPLETE, snapshot.status)
            assertEquals(bytes, snapshot.values["protectedPrimitiveBytes"])
            return bytes
        }

        assertTrue(observe(boolJournal) < observe(mixedJournal))
    }

    @Test
    fun `Boolean replay and repinning keep trail positions across a page boundary`() {
        val state = PropagationState(Problem(1_032, 0, emptyArray(), emptyList()), Assumptions.None)
        state.undoLogging = true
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
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 5)), emptyList()), Assumptions.None)
        state.undoLogging = true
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
}
