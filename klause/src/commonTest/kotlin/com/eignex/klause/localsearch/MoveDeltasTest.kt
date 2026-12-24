package com.eignex.klause.localsearch

import com.eignex.klause.solution.Move
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MoveDeltasTest {
    @Test
    fun `each distinct move should keep its own score change`() {
        val moves = (0 until 20).flatMap { v ->
            listOf(
                Move.BoolFlip(v),
                Move.IntSet(v, 0L),
                Move.IntSet(v, Long.MIN_VALUE),
                Move.RealSet(v, 0.0),
                Move.Compound(listOf(Move.BoolFlip(v), Move.IntSet(v, 1L))),
            )
        }
        val deltas = MoveDeltas()

        moves.forEachIndexed { i, move -> deltas[deltas.entryOf(move)] = i.toDouble() }

        assertEquals(moves.indices.map { it.toDouble() }, moves.map { deltas[deltas.entryOf(it)] })
        assertEquals(moves, moves.indices.map(deltas::moveAt))
    }

    @Test
    fun `a cleared move should be ungraded`() {
        val deltas = MoveDeltas()
        deltas[deltas.entryOf(Move.IntSet(3, 5L))] = 1.0

        deltas.clear()

        assertTrue(deltas[deltas.entryOf(Move.IntSet(3, 5L))].isNaN())
    }
}
