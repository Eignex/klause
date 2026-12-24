package com.eignex.klause.propagation

import com.eignex.klause.solution.DeducedRestrictions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs

class PropagationResultTest {
    private fun setOf(v: Int, survivors: LongArray): PropagationResult.Implied = PropagationResult.Implied(
        deductions = DeducedRestrictions(
            intSetKeys = intArrayOf(v),
            intSetOffsets = intArrayOf(0, survivors.size),
            intSetValues = survivors,
        ),
    )

    private fun sets(i: PropagationResult.Implied): Map<Int, List<Long>> {
        val m = HashMap<Int, List<Long>>()
        i.deductions.forEachIntSet { id, survivors -> m[id] = survivors.toList() }
        return m
    }

    @Test
    fun `merge should intersect set-restrictions on the same variable`() {
        val merged = assertIs<PropagationResult.Implied>(
            setOf(2, longArrayOf(1, 3, 5)).merge(setOf(2, longArrayOf(3, 5, 7))),
        )
        assertEquals(mapOf(2 to listOf(3L, 5L)), sets(merged))
    }

    @Test
    fun `merge should return Unsat on conflicting deductions`() {
        val cases = listOf(
            PropagationResult.Implied(bools = mapOf(0 to true)) to
                PropagationResult.Implied(bools = mapOf(0 to false)),
            PropagationResult.Implied(ints = mapOf(2 to 1)) to
                PropagationResult.Implied(ints = mapOf(2 to 3)),
            PropagationResult.Implied(ints = mapOf(2 to 1)) to
                PropagationResult.Implied.EMPTY.withMin(2, 2),
            PropagationResult.Implied(ints = mapOf(2 to 5)) to
                PropagationResult.Implied.EMPTY.withMax(2, 3),
            PropagationResult.Implied(ints = mapOf(2 to 3)) to
                PropagationResult.Implied.EMPTY.withHole(2, 3),
            PropagationResult.Implied(ints = mapOf(2 to 3)) to
                setOf(2, longArrayOf(1, 5)),
            PropagationResult.Implied.EMPTY.withMin(2, 5) to
                PropagationResult.Implied.EMPTY.withMax(2, 3),
            setOf(2, longArrayOf(1, 3)) to
                setOf(2, longArrayOf(5, 7)),
            PropagationResult.Implied.EMPTY.withMin(2, 3).withMax(2, 4) to
                PropagationResult.Implied.EMPTY.withHole(2, 3).withHole(2, 4),
            setOf(2, longArrayOf(1, 3, 5)) to
                PropagationResult.Implied.EMPTY.withMin(2, 2).withMax(2, 4).withHole(2, 3),
        )
        for ((left, right) in cases) {
            assertIs<PropagationResult.Unsat>(left.merge(right))
            assertIs<PropagationResult.Unsat>(right.merge(left))
        }
    }

    @Test
    fun `merge should promote a singleton narrowed by bounds or survivor set to an int pin`() {
        val fromBounds = assertIs<PropagationResult.Implied>(
            PropagationResult.Implied.EMPTY.withMin(2, 3).merge(PropagationResult.Implied.EMPTY.withMax(2, 3)),
        )
        assertEquals(3L, fromBounds.intValueOrNull(2))
        assertEquals(null, fromBounds.deductions.intMinOrNull(2))
        assertEquals(null, fromBounds.deductions.intMaxOrNull(2))

        val fromSet = assertIs<PropagationResult.Implied>(
            setOf(2, longArrayOf(1, 3, 5)).merge(PropagationResult.Implied.EMPTY.withMin(2, 2).withMax(2, 4)),
        )
        assertEquals(3L, fromSet.intValueOrNull(2))
        assertEquals(emptyMap(), sets(fromSet))
    }

    @Test
    fun `merge should union holes once in variable and value order`() {
        val left = PropagationResult.Implied.EMPTY.withHole(7, Long.MAX_VALUE).withHole(2, 3)
        val right = PropagationResult.Implied.EMPTY.withHole(7, Long.MIN_VALUE)
            .withHole(2, 3).withHole(0, 0).withHole(2, -1)

        val merged = assertIs<PropagationResult.Implied>(left.merge(right))

        assertContentEquals(intArrayOf(0, 2, 2, 7, 7), merged.deductions.intHoleVarIds)
        assertContentEquals(longArrayOf(0, -1, 3, Long.MIN_VALUE, Long.MAX_VALUE), merged.deductions.intHoleValues)
    }

    @Test
    fun `adding a hole should leave the original deductions unchanged`() {
        val original = PropagationResult.Implied.EMPTY.withHole(2, 4)

        val extended = original.withHole(2, 3).withHole(2, 4)

        assertContentEquals(longArrayOf(4), original.deductions.intHoleValues)
        assertContentEquals(longArrayOf(3, 4), extended.deductions.intHoleValues)
    }

    @Test
    fun `merge should drop holes for a variable pinned in either input`() {
        val holes = PropagationResult.Implied.EMPTY.withHole(2, 4).withHole(7, 3)
        val pinTwo = PropagationResult.Implied(ints = mapOf(2 to 3))

        for (result in listOf(holes.merge(pinTwo), pinTwo.merge(holes))) {
            val merged = assertIs<PropagationResult.Implied>(result)
            assertContentEquals(intArrayOf(7), merged.deductions.intHoleVarIds)
            assertContentEquals(longArrayOf(3), merged.deductions.intHoleValues)
        }
    }

    @Test
    fun `merge should drop the set-restriction of a variable pinned in the union`() {
        val pinTwo = PropagationResult.Implied(ints = mapOf(2 to 3))
        val merged = assertIs<PropagationResult.Implied>(setOf(2, longArrayOf(1, 3, 5)).merge(pinTwo))
        assertEquals(emptyMap(), sets(merged))
    }
}
