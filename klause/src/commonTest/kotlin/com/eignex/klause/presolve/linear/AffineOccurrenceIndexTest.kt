package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.SharedIntOccurrence
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AffineOccurrenceIndexTest {
    @Test
    fun `working column edits should leave the shared readers intact`() {
        val common = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4)
        val factors = Array<Factor>(3) { common }
        val seed = SharedIntOccurrence.build(factors, 2)
        val index = AffineOccurrenceIndex(2, seed)
        assertTrue(ScanMeter(ExecutionControl.Never).use { index.prepare(0, it) })

        index.remove(0, 0)
        index.add(0, 3)
        index.clear(1)
        index.add(1, 4)

        assertContentEquals(intArrayOf(2, 1, 3), index[0].toIntArray())
        assertContentEquals(intArrayOf(4), index[1].toIntArray())
        assertContentEquals(intArrayOf(0, 1, 2, 0, 1, 2), seed.flat)
    }

    @Test
    fun `an interrupted copy should leave the borrowed column readable`() {
        val common = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4)
        val factors = Array<Factor>(48) { common }
        val seed = SharedIntOccurrence.build(factors, 1)
        val index = AffineOccurrenceIndex(1, seed)
        val budget = PresolveBudget(60L)

        val completed = ScanMeter(budget.orSpent(ExecutionControl.Never)).use { index.prepare(0, it) }

        assertFalse(completed)
        assertContentEquals(IntArray(factors.size) { it }, index[0].toIntArray())
    }

    @Test
    fun `swap removal should keep repeated occurrences in their expected slots`() {
        val index = AffineOccurrenceIndex(1)
        val ids = IntArray(70) { it + 2 }
        for (slot in intArrayOf(1, 34, 65, 69)) ids[slot] = 1
        for (id in ids) index.add(0, id)

        index.remove(0, 4)
        index.remove(0, 1)
        index.remove(0, 1)
        index.remove(0, 1)
        index.add(0, 1)
        index.remove(0, 1)

        val expected = ids.copyOf(66)
        expected[1] = 70
        expected[2] = 69
        expected[34] = 68
        assertContentEquals(expected, index[0].toIntArray())
    }

    @Test
    fun `clearing an indexed column should discard its old positions`() {
        val index = AffineOccurrenceIndex(1)
        repeat(40) { index.add(0, it) }

        index.clear(0)
        index.add(0, 100)
        index.remove(0, 0)

        assertContentEquals(intArrayOf(100), index[0].toIntArray())
    }
}
