package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class SearchTrailTest {
    @Test
    fun `packed trail levels and positions should survive push retract and conflict resolution`() {
        val trail = SearchTrail()
        trail.assignBool(variable = 0, value = 1, source = null, atoms = null)
        assertEquals(1, trail.rootFixedCount)
        assertEquals(0, trail.levelOf(0))
        assertEquals(0, trail.trailPosition(0))

        trail.enter(SearchDecision.Bool(2))
        trail.assignBool(variable = 1, value = 1, source = null, atoms = null)
        trail.assignBool(variable = 2, value = 0, source = null, atoms = null)
        assertEquals(1, trail.levelOf(2))
        assertEquals(1, trail.levelOf(4))
        assertEquals(1, trail.levelStart(1))
        assertEquals(3, trail.levelEnd(1))
        assertEquals(2, trail.trailPosition(2))
        assertEquals(false, trail.boolValue(2))

        trail.enter(SearchDecision.Bool(6))
        trail.assignBool(variable = 3, value = 1, source = null, atoms = null)
        assertEquals(2, trail.levelOf(6))
        assertEquals(3, trail.levelStart(2))
        assertEquals(4, trail.levelEnd(2))

        trail.retractTo(1, listener = null)
        assertNull(trail.boolValue(3))
        assertEquals(-1, trail.trailPosition(3))
        assertEquals(1, trail.levelOf(4))
        assertEquals(3, trail.levelEnd(1))
        assertEquals(1, trail.rootFixedCount)
    }
}
