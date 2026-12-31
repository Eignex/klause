package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PassResumeTest {

    private fun simpleMatrix(): PresolveMatrix = assertNotNull(
        PresolveMatrixCodec.load(
            Problem(
                numBoolVars = 3,
                numIntVars = 0,
                intDomains = emptyArray(),
                factors = arrayOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                    Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
                ),
            ),
            foldSingleVar = false,
        ),
    )

    @Test
    fun `resumable pass work should pause and resume across turns with fresh controls`() {
        val matrix = simpleMatrix()
        val work = ResumablePassWork<List<Int>>()
        val observed = mutableListOf<Int>()
        var starts = 0

        fun step(stopAfter: Int): List<Int>? {
            var checks = 0
            val control = ExecutionControl { ++checks >= stopAfter }
            return work.advance(matrix, control, bools = true) { currentControl ->
                starts++
                val items = mutableListOf<Int>()
                for (i in 0 until 4) {
                    items.add(i)
                    observed.add(i)
                    if (currentControl()()) pauseAt(0L)
                }
                items
            }
        }

        assertNull(step(stopAfter = 1))
        assertTrue(work.hasPending)
        assertEquals(listOf(0), observed)

        assertNull(step(stopAfter = 2))
        assertTrue(work.hasPending)
        assertEquals(listOf(0, 1, 2), observed)

        assertEquals(listOf(0, 1, 2, 3), step(stopAfter = 10))
        assertFalse(work.hasPending)
        assertEquals(1, starts)
    }

    @Test
    fun `external matrix mutations should invalidate suspended pass work and restart cleanly`() {
        val matrix = simpleMatrix()
        val work = ResumablePassWork<Int>()
        var starts = 0
        var closedCount = 0

        fun runStep(stop: Boolean): Int? = work.advance(matrix, ExecutionControl { stop }, bools = true) { active ->
            starts++
            try {
                if (active()()) pauseAt(0L)
                42
            } finally {
                closedCount++
            }
        }

        assertNull(runStep(stop = true))
        assertTrue(work.hasPending)
        assertEquals(1, starts)
        assertEquals(0, closedCount)

        matrix.pinBool(0, true, ExecutionControl.Never)

        assertEquals(42, runStep(stop = false))
        assertFalse(work.hasPending)
        assertEquals(2, starts)
        assertEquals(2, closedCount)
    }

    @Test
    fun `clearing suspended pass work should unwind its cursor and reset pending state`() {
        val matrix = simpleMatrix()
        val work = ResumablePassWork<Int>()
        var unwound = false

        val first = work.advance(matrix, ExecutionControl { true }, bools = true) { active ->
            try {
                if (active()()) pauseAt(0L)
                1
            } finally {
                unwound = true
            }
        }

        assertNull(first)
        assertTrue(work.hasPending)
        assertFalse(unwound)

        work.clear()

        assertFalse(work.hasPending)
        assertTrue(unwound)
    }
}
