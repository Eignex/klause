package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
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

    @Test
    fun `dense level and value array should clear retracted assignments and retain new reassignments`() {
        val trail = SearchTrail()
        val vars = intArrayOf(0, 31, 32, 63, 64)
        trail.enter(SearchDecision.Bool(0))
        for ((index, variable) in vars.withIndex()) {
            trail.assignBool(variable, value = index and 1, source = null, atoms = null)
        }
        val dense = assertNotNull(trail.denseLevelAndValueOrNull())
        for ((index, variable) in vars.withIndex()) {
            val expectedValue = index and 1
            val posLit = variable shl 1
            val negLit = posLit or 1
            assertEquals(expectedValue, trail.rawBoolValue(variable))
            assertEquals(expectedValue, denseBoolValue(dense, variable))
            assertTrue(denseIsAssigned(dense, variable))
            assertEquals(expectedValue, trail.literalTruth(posLit))
            assertEquals(1 - expectedValue, trail.literalTruth(negLit))
            assertEquals(expectedValue, denseLiteralTruth(dense, posLit))
            assertEquals(1 - expectedValue, denseLiteralTruth(dense, negLit))
            assertEquals(expectedValue == 0, trail.isFalseLiteral(posLit))
            assertEquals(expectedValue == 1, trail.isFalseLiteral(negLit))
            assertEquals(expectedValue == 0, denseIsFalseLiteral(dense, posLit))
            assertEquals(expectedValue == 1, denseIsFalseLiteral(dense, negLit))
            assertEquals(if (expectedValue == 1) 1 else -1, trail.trueLiteralLevel(posLit))
            assertEquals(if (expectedValue == 0) 1 else -1, trail.trueLiteralLevel(negLit))
        }
        assertEquals(-1, trail.rawBoolValue(95))
        assertEquals(-1, trail.literalTruth(95 shl 1))
        assertFalse(trail.isFalseLiteral(95 shl 1))
        assertFalse(denseIsAssigned(dense, 95))
        assertTrue(denseLiteralTruth(dense, 95 shl 1) < 0)

        val prefix = trail.premisePrefix()
        trail.retractTo(0, listener = null)
        val afterRetract = assertNotNull(trail.denseLevelAndValueOrNull())
        for (variable in vars) {
            val posLit = variable shl 1
            val negLit = posLit or 1
            assertEquals(-1, trail.rawBoolValue(variable))
            assertEquals(-1, trail.literalTruth(posLit))
            assertEquals(-1, trail.literalTruth(negLit))
            assertFalse(trail.isFalseLiteral(posLit))
            assertFalse(trail.isFalseLiteral(negLit))
            assertEquals(0, trail.levelOf(posLit))
            assertEquals(-1, trail.trailPosition(variable))
            assertEquals(-1, trail.trueLiteralLevel(posLit))
            assertEquals(-1, trail.trueLiteralLevel(negLit))
            assertFalse(trail.canCiteFrom(prefix, posLit))
            assertFalse(denseIsAssigned(afterRetract, variable))
            assertTrue(denseLiteralTruth(afterRetract, posLit) < 0)
            assertTrue(denseLiteralTruth(afterRetract, negLit) < 0)
        }

        trail.enter(SearchDecision.Bool(64))
        trail.enter(SearchDecision.Bool(0))
        trail.assignBool(variable = 32, value = 1, source = null, atoms = null)
        assertEquals(2, trail.trueLiteralLevel(64))
        assertEquals(-1, trail.trueLiteralLevel(65))
        assertEquals(2, trail.levelOf(64))
        assertEquals(0, trail.trailPosition(32))
    }

    @Test
    fun `sparse boolean assignments should disable dense view while keeping lookups and retraction exact`() {
        val trail = SearchTrail()
        trail.enter(SearchDecision.Bool(64))
        trail.enter(SearchDecision.Bool(0))
        trail.assignBool(variable = 32, value = 1, source = null, atoms = null)

        val sparseVar = TRAIL_DENSE_BOOL_LIMIT
        val sparsePos = sparseVar shl 1
        trail.assignBool(variable = sparseVar, value = 0, source = null, atoms = null)
        assertNull(trail.denseLevelAndValueOrNull())
        assertEquals(0, trail.rawBoolValue(sparseVar))
        assertEquals(0, trail.literalTruth(sparsePos))
        assertEquals(1, trail.literalTruth(sparsePos or 1))
        assertTrue(trail.isFalseLiteral(sparsePos))
        assertFalse(trail.isFalseLiteral(sparsePos or 1))
        assertEquals(2, trail.trueLiteralLevel(sparsePos or 1))
        assertEquals(-1, trail.trueLiteralLevel(sparsePos))
        assertEquals(1, trail.rawBoolValue(32))

        trail.retractTo(0, listener = null)
        assertEquals(-1, trail.rawBoolValue(sparseVar))
        assertFalse(trail.isFalseLiteral(sparsePos))
        assertEquals(-1, trail.trueLiteralLevel(sparsePos or 1))
    }
}
