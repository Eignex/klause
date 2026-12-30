package com.eignex.klause.localsearch

import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import kotlin.test.Test
import kotlin.test.assertEquals

class MoveSinkTest {

    @Test
    fun `indexed moves should retain filtered primitives and compound order across clear`() {
        val sink = MoveSink(Assumptions(bools = mapOf(1 to true), ints = mapOf(1 to 0L)))
        repeat(2) {
            sink.addBoolFlip(0)
            sink.addCompound(listOf(Move.BoolFlip(2), Move.IntSet(0, Long.MIN_VALUE)))
            sink.addBoolFlip(1)
            sink.addIntSet(1, 42)
            sink.addIntSet(0, Long.MAX_VALUE)
            sink.addRealSet(0, -0.0)

            assertEquals(sink.list, List(sink.size) { sink.moveAt(it) })
            assertEquals(4, sink.size)
            sink.clear()
            assertEquals(0, sink.size)
        }
    }

    @Test
    fun `a compound with any frozen part should be dropped entirely`() {
        val sink = MoveSink(Assumptions(ints = mapOf(1 to 5)))
        sink.addCompound(listOf(Move.IntSet(0, 10), Move.IntSet(1, 20))) // 1 is frozen
        sink.addCompound(listOf(Move.IntSet(2, 30), Move.IntSet(3, 40)))
        assertEquals(1, sink.list.size)
    }
}
