package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.lp.LpChildBoundCensus.Outcome.OPEN
import com.eignex.klause.backtrack.lp.LpChildBoundCensus.Outcome.PROVED
import com.eignex.klause.solver.search.VarRef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class LpChildBoundCensusTest {
    @Test
    fun `two separate matching proofs favor the open child at a later committed split`() {
        val events = ArrayList<String>()
        val census = LpChildBoundCensus(events::add, 16L)
        val variable = VarRef.IntVar(0)
        for (start in listOf(1L, 4L)) {
            val frame = census.open(variable, 2L, start)
            census.finish(frame, up = false, PROVED, start + 1)
            census.finish(frame, up = true, OPEN, start + 2)
        }
        val later = census.open(variable, 2L, 7L)

        census.ordinaryOrder(later, up = false)
        census.commit(later, up = false)

        assertEquals(1, events.count { it == "CHILD_BOUND_WOULD_CHANGE_COMMIT" })
    }

    @Test
    fun `overlapping frames do not supply two separate observations`() {
        val events = ArrayList<String>()
        val census = LpChildBoundCensus(events::add, 16L)
        val variable = VarRef.IntVar(0)
        val outer = census.open(variable, 2L, 1L)
        val inner = census.open(variable, 2L, 2L)
        census.finish(inner, up = false, PROVED, 3L)
        census.finish(inner, up = true, OPEN, 4L)
        census.finish(outer, up = false, PROVED, 5L)
        census.finish(outer, up = true, OPEN, 6L)
        val later = census.open(variable, 2L, 7L)

        census.ordinaryOrder(later, up = false)
        census.commit(later, up = false)

        assertFalse("CHILD_BOUND_WOULD_CHANGE_COMMIT" in events)
    }
}
