package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SearchSessionBooleanWatchTest {
    @Test
    fun `selective Boolean delivery should visit only watching recipients without boxing`() {
        val first = PrimitiveBoolRecorder()
        val second = PrimitiveBoolRecorder()
        val third = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(first, second, third))
        val watches = session.indexBooleanWatches(first, second, third)
        watches.forRecipient(first).watch(0)
        watches.forRecipient(first).watch(3)
        watches.forRecipient(second).watch(1)
        watches.forRecipient(third).watch(1)
        watches.forRecipient(third).watch(3)
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.publish(0))
        assertIs<ComponentResult.Consistent>(session.publish(3))
        assertIs<ComponentResult.Consistent>(session.publish(4))
        assertIs<ComponentResult.Consistent>(session.publish(7))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(listOf(0, 7), first.literals)
        assertEquals(listOf(3), second.literals)
        assertEquals(listOf(3, 7), third.literals)
        assertEquals(0, first.boxedAssertions)
        assertEquals(0, second.boxedAssertions)
        assertEquals(0, third.boxedAssertions)
    }

    @Test
    fun `selective Boolean push should skip unwatched recipients and deliver late watchers`() {
        lateinit var thirdHandle: BooleanWatchHandle
        val first = PrimitiveBoolRecorder { literal, _ ->
            if (literal == 2) thirdHandle.watch(1)
            ComponentResult.Consistent
        }
        val second = PrimitiveBoolRecorder()
        val third = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(first, second, third))
        val watches = session.indexBooleanWatches(first, second, third)
        watches.forRecipient(first).watch(1)
        thirdHandle = watches.forRecipient(third)
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))

        assertEquals(listOf(2), first.literals)
        assertEquals(emptyList(), second.literals)
        assertEquals(listOf(2), third.literals)
        assertEquals(0, first.boxedAssertions)
        assertEquals(0, second.boxedAssertions)
        assertEquals(0, third.boxedAssertions)
    }

    @Test
    fun `self published Boolean watched only by source should skip all peers`() {
        val source = PrimitiveBoolRecorder()
        val idlePeer = PrimitiveBoolRecorder()
        val interestedPeer = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(source, idlePeer, interestedPeer))
        val watches = session.indexBooleanWatches(source, idlePeer, interestedPeer)
        watches.forRecipient(source).watch(0)
        watches.forRecipient(source).watch(1)
        watches.forRecipient(interestedPeer).watch(1)
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.publishBoolFrom(source, 0))
        assertIs<ComponentResult.Consistent>(session.publishBoolFrom(source, 2))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(emptyList(), source.literals)
        assertEquals(emptyList(), idlePeer.literals)
        assertEquals(listOf(2), interestedPeer.literals)
    }

    @Test
    fun `late watch registered during delivery should receive the active literal`() {
        lateinit var thirdHandle: BooleanWatchHandle
        val first = PrimitiveBoolRecorder { literal, _ ->
            if (literal == 10) thirdHandle.watch(5)
            ComponentResult.Consistent
        }
        val second = PrimitiveBoolRecorder()
        val third = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(first, second, third))
        val watches = session.indexBooleanWatches(first, second, third)
        watches.forRecipient(first).watch(5)
        thirdHandle = watches.forRecipient(third)
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.publish(10))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(listOf(10), first.literals)
        assertEquals(emptyList(), second.literals)
        assertEquals(listOf(10), third.literals)
    }

    @Test
    fun `pause mid selective delivery should skip finished peers and include watches added while paused`() {
        var blocked = true
        val first = PrimitiveBoolRecorder()
        val second = PrimitiveBoolRecorder { _, _ ->
            if (blocked) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        val third = PrimitiveBoolRecorder()
        val fourth = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(first, second, third, fourth))
        val watches = session.indexBooleanWatches(first, second, third, fourth)
        watches.forRecipient(first).watch(10)
        watches.forRecipient(second).watch(10)
        val thirdHandle = watches.forRecipient(third)
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.publish(20))
        assertIs<ComponentResult.Consistent>(session.publish(22))
        assertIs<ComponentResult.Indeterminate>(session.propagate())

        blocked = false
        thirdHandle.watch(10)
        thirdHandle.watch(11)
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(listOf(20), first.literals)
        assertEquals(listOf(20, 20), second.literals)
        assertEquals(listOf(20, 22), third.literals)
        assertEquals(emptyList(), fourth.literals)
    }

    @Test
    fun `conflict mid selective delivery should drop the failing literal and keep subsequent ones`() {
        val first = PrimitiveBoolRecorder()
        val second = PrimitiveBoolRecorder { literal, _ ->
            if (literal == 2) ComponentResult.Conflict() else ComponentResult.Consistent
        }
        val third = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(first, second, third))
        val watches = session.indexBooleanWatches(first, second, third)
        watches.forRecipient(first).watch(1)
        watches.forRecipient(second).watch(1)
        watches.forRecipient(third).watch(1)
        watches.forRecipient(third).watch(2)
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        assertIs<ComponentResult.Consistent>(session.publish(2))
        assertIs<ComponentResult.Consistent>(session.publish(4))
        assertIs<ComponentResult.Conflict>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(listOf(2), first.literals)
        assertEquals(listOf(2), second.literals)
        assertEquals(listOf(4), third.literals)
    }

    @Test
    fun `selective Boolean delivery should support sparse variable ids above dense limit`() {
        val sparseVar = TRAIL_DENSE_BOOL_LIMIT + 7
        val sparseLit = sparseVar shl 1
        val first = PrimitiveBoolRecorder()
        val second = PrimitiveBoolRecorder()
        val session = SearchSession(listOf(first, second))
        val watches = session.indexBooleanWatches(first, second)
        watches.forRecipient(second).watch(sparseVar)
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.publish(sparseLit))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(emptyList(), first.literals)
        assertEquals(listOf(sparseLit), second.literals)
    }

    @Test
    fun `selective Boolean delivery should preserve pause and late watches across long and wide tiers`() {
        for (recipientCount in intArrayOf(12, 70)) {
            var blocked = true
            val firstIndex = 1
            val pausedIndex = recipientCount - 4
            val lateIndex = recipientCount - 2
            val components = List(recipientCount) { index ->
                PrimitiveBoolRecorder { _, _ ->
                    if (index == pausedIndex && blocked) {
                        ComponentResult.Indeterminate
                    } else {
                        ComponentResult.Consistent
                    }
                }
            }
            val session = SearchSession(components)
            val watches = session.indexBooleanWatches(*components.toTypedArray())
            watches.forRecipient(components[firstIndex]).watch(4)
            watches.forRecipient(components[pausedIndex]).watch(4)
            val lateHandle = watches.forRecipient(components[lateIndex])
            assertIs<ComponentResult.Consistent>(session.initialize())

            assertIs<ComponentResult.Consistent>(session.publish(8))
            assertIs<ComponentResult.Consistent>(session.publish(10))
            assertIs<ComponentResult.Indeterminate>(session.propagate())

            blocked = false
            lateHandle.watch(4)
            lateHandle.watch(5)
            assertIs<ComponentResult.Consistent>(session.propagate())

            for (index in components.indices) {
                val expected = when (index) {
                    firstIndex -> listOf(8)
                    pausedIndex -> listOf(8, 8)
                    lateIndex -> listOf(8, 10)
                    else -> emptyList()
                }
                assertEquals(expected, components[index].literals, "tier size $recipientCount recipient $index")
            }
        }
    }

    private class PrimitiveBoolRecorder(
        private val onLiteral: (Int, SearchContext) -> ComponentResult = { _, _ -> ComponentResult.Consistent },
    ) : SearchComponent {
        val literals = mutableListOf<Int>()
        var boxedAssertions = 0

        override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
            boxedAssertions++
            return ComponentResult.Consistent
        }

        override fun assertBoolean(literal: Int, context: SearchContext): ComponentResult {
            literals.add(literal)
            return onLiteral(literal, context)
        }
    }
}
