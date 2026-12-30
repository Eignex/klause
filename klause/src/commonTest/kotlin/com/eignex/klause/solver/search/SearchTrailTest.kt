package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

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

    @Test
    fun `assertion queue should drain and re-queue Boolean ranges without leaking prior source or cursor`() {
        val queue = SearchAssertionQueue()
        val publisher = object : SearchComponent {}

        queue.addBoolean(position = 0, source = publisher)
        queue.addBoolean(position = 1, source = publisher)
        assertEquals(0, queue.headPosition)
        assertEquals(2, queue.headEnd)
        assertSame(publisher, queue.headSource)
        queue.headNextComponent = 3

        queue.removeFirst()
        assertEquals(1, queue.headPosition)
        assertEquals(0, queue.headNextComponent)
        assertSame(publisher, queue.headSource)
        queue.headNextComponent = 2

        queue.removeFirst()
        assertTrue(queue.isEmpty())
        assertEquals(0, queue.headNextComponent)

        queue.addBoolean(position = 5, source = null)
        queue.addBoolean(position = 6, source = null)
        assertEquals(5, queue.headPosition)
        assertEquals(7, queue.headEnd)
        assertNull(queue.headSource)
        assertEquals(0, queue.headNextComponent)
    }

    @Test
    fun `assertion queue should split ranges across sources gaps and explicit decisions`() {
        val queue = SearchAssertionQueue()
        val first = object : SearchComponent {}
        val second = object : SearchComponent {}
        val bound = SearchDecision.IntAtLeast(variable = 1, lower = 4L)

        queue.addBoolean(position = 0, source = first)
        queue.addBoolean(position = 1, source = first)
        queue.addBoolean(position = 2, source = second)
        queue.addBoolean(position = 4, source = second)
        queue.addDecision(bound, source = first)
        queue.addBoolean(position = 5, source = first)

        assertEquals(0, queue.headPosition)
        assertEquals(2, queue.headEnd)
        assertSame(first, queue.headSource)
        queue.removeFirst()
        assertEquals(1, queue.headPosition)
        queue.removeFirst()

        assertEquals(2, queue.headPosition)
        assertEquals(3, queue.headEnd)
        assertSame(second, queue.headSource)
        queue.removeFirst()

        assertEquals(4, queue.headPosition)
        assertEquals(5, queue.headEnd)
        assertSame(second, queue.headSource)
        queue.removeFirst()

        assertEquals(-1, queue.headPosition)
        assertEquals(bound, queue.headDecision)
        assertSame(first, queue.headSource)
        queue.removeFirst()

        assertEquals(5, queue.headPosition)
        assertEquals(6, queue.headEnd)
        assertSame(first, queue.headSource)
        queue.removeFirst()
        assertTrue(queue.isEmpty())
    }

    @Test
    fun `assertion queue should preserve head cursor across wraparound growth`() {
        val queue = SearchAssertionQueue()
        val publisher = object : SearchComponent {}

        repeat(4) { index ->
            queue.addDecision(SearchDecision.IntAtLeast(index, index.toLong()), source = publisher)
        }
        repeat(3) { queue.removeFirst() }

        queue.headNextComponent = 2
        repeat(10) { offset ->
            queue.addBoolean(position = offset * 2, source = if (offset % 2 == 0) null else publisher)
        }

        assertEquals(-1, queue.headPosition)
        assertEquals(SearchDecision.IntAtLeast(3, 3L), queue.headDecision)
        assertEquals(2, queue.headNextComponent)
        queue.removeFirst()
        assertEquals(0, queue.headNextComponent)

        for (offset in 0 until 10) {
            assertEquals(offset * 2, queue.headPosition)
            assertEquals(offset * 2 + 1, queue.headEnd)
            assertSame(if (offset % 2 == 0) null else publisher, queue.headSource)
            queue.removeFirst()
        }
        assertTrue(queue.isEmpty())
    }

    @Test
    fun `assertion queue should reset grown storage and head cursor on clear`() {
        val queue = SearchAssertionQueue()
        val publisher = object : SearchComponent {}

        repeat(12) { index ->
            queue.addDecision(SearchDecision.IntAtMost(index, index.toLong()), source = publisher)
        }
        queue.headNextComponent = 4
        queue.clear()
        assertTrue(queue.isEmpty())
        assertEquals(0, queue.headNextComponent)

        queue.addBoolean(position = 0, source = null)
        assertEquals(0, queue.headPosition)
        assertNull(queue.headSource)
    }

    @Test
    fun `decision prefix should preserve mixed primitive Boolean and explicit decisions across retractions`() {
        val trail = SearchTrail()
        val bound = SearchDecision.IntAtMost(variable = 0, upper = 3L)

        trail.enterBool(2)
        trail.enter(bound)
        trail.enterBool(5)

        assertEquals(
            listOf(SearchDecision.Bool(2), bound, SearchDecision.Bool(5)),
            trail.decisionPrefix(0),
        )
        assertEquals(listOf(bound, SearchDecision.Bool(5)), trail.decisionPrefix(1))

        trail.retractTo(1, listener = null)
        trail.enterBool(7)

        assertEquals(listOf(SearchDecision.Bool(2), SearchDecision.Bool(7)), trail.decisionPrefix(0))
    }
}
