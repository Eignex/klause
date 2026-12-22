package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.ir.LinearOp
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LearnedIntegerRowsTest {
    @Test
    fun `large cache admissions should fit the existing work grant`() {
        val row = assertNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(0),
            longArrayOf(1), intArrayOf(0), LinearOp.LE, 10), useLo = true))
        val rows = Array(20_000) { LearnedIntegerPropagator(row) }
        val cache = LearnedIntegerRows()
        var maximumWork = 0L

        for (propagator in rows) maximumWork = maxOf(maximumWork, cache.admissionWork + cache.admit(propagator))

        assertTrue(maximumWork <= 32_768L)
        assertEquals(rows.size, cache.size)
        for (index in listOf(0, 63, 64, 127, 128, rows.lastIndex)) {
            assertSame(rows[index], cache[index])
            assertEquals(index, rows[index].retentionSlot)
        }
    }

    @Test
    fun `retired tail capacity should release within the small surviving row grant`() {
        val row = assertNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(0),
            longArrayOf(1), intArrayOf(0), LinearOp.LE, 10), useLo = true))
        val rows = Array(20_000) { LearnedIntegerPropagator(row) }
        val cache = LearnedIntegerRows()
        for (propagator in rows) cache.admit(propagator)
        for (index in 1 until rows.size) cache.unlink(rows[index])
        val budget = ReclamationPreparation(32_768L, 4096L, { false }, {})

        budget.visit(cache.trimmingWork, cache.trimmingScratchBytes)
        budget.visit(0L)
        cache.trim()

        assertEquals(7L, budget.work)
        assertEquals(1, cache.capacity)
        assertEquals(1155L, cache.referenceCapacity)
        assertSame(rows[0], cache[0])
        assertEquals(0, rows[0].retentionSlot)
    }

    @Test
    fun `a large surviving prefix should trim within the existing scratch grant`() {
        val row = assertNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(0),
            longArrayOf(1), intArrayOf(0), LinearOp.LE, 10), useLo = true))
        val rows = Array(20_000) { LearnedIntegerPropagator(row) }
        val cache = LearnedIntegerRows()
        for (propagator in rows) cache.admit(propagator)
        for (index in rows.lastIndex downTo 10_001) cache.unlink(rows[index])
        val budget = ReclamationPreparation(32_768L, 4096L, { false }, {})

        budget.visit(cache.trimmingWork, cache.trimmingScratchBytes)
        budget.visit(0L)
        cache.trim()

        assertEquals(10_001, cache.capacity)
        assertEquals(10_001, cache.size)
        assertTrue(budget.work <= 32_768L)
        assertSame(rows[10_000], cache[10_000])
    }

    @Test
    fun `trimmed partial pages should preserve swap removal after another admission`() {
        val row = assertNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(0),
            longArrayOf(1), intArrayOf(0), LinearOp.LE, 10), useLo = true))
        val rows = Array(130) { LearnedIntegerPropagator(row) }
        val cache = LearnedIntegerRows()
        for (propagator in rows) cache.admit(propagator)
        cache.unlink(rows[129])
        cache.trim()
        val appended = LearnedIntegerPropagator(row)
        cache.admit(appended)

        cache.unlink(rows[64])

        assertEquals(129, cache.size)
        assertSame(appended, cache[64])
        assertEquals(64, appended.retentionSlot)
        assertEquals(-1, rows[64].retentionSlot)
    }

    @Test
    fun `a direction lookup should visit exactly the live rows of that direction`() {
        val rows = (0 until 600).map { index ->
            val direction = index % 200
            LearnedIntegerPropagator(assertNotNull(IntegerConflictRow.source(intArrayOf(0, 1),
                arrayOf(bigIntOf(1), bigIntOf(direction + 1L)), bigIntOf(index.toLong()), useLo = true)))
        }
        val cache = LearnedIntegerRows()
        for (row in rows) cache.admit(row)
        val removed = rows.filterIndexed { index, _ -> index % 3 == 1 || index < 150 }

        for (row in removed) cache.unlink(row)

        val live = rows - removed.toSet()
        for (direction in live.map { it.row.directionHash }.distinct()) {
            val visited = mutableListOf<LearnedIntegerPropagator>()
            cache.anySameDirection(direction, {}) {
                visited.add(it)
                false
            }
            assertEquals(live.filter { it.row.directionHash == direction }.toSet(), visited.toSet())
            assertEquals(visited.size, visited.toSet().size)
        }
        for (row in removed) assertTrue(!cache.anySameDirection(row.row.directionHash, {}) { it === row })
    }
}
