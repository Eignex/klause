package com.eignex.klause.factor.global

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import kotlin.test.Test
import kotlin.test.assertEquals

class GlobalCardinalityTest {
    @Test
    fun `an empty base should fix each count to zero in a direct model`() {
        val factor = GlobalCardinality(intArrayOf(), longArrayOf(7, 8), countVars = intArrayOf(0, 1), closed = true)
        val problem = Problem(0, 2, arrayOf(IntDomain(-1, 1), IntDomain(0, 2)), arrayOf(factor))

        val solution = BacktrackSolver(problem.bake()).enumerate().single()

        assertEquals(listOf(0L, 0L), solution.ints.toList())
    }

    @Test
    fun `an empty base should require every fixed interval to contain zero in a direct model`() {
        for ((lo, hi, expected) in listOf(Triple(-1, 1, 1), Triple(1, 2, 0), Triple(Int.MIN_VALUE, -1, 0))) {
            val factor = GlobalCardinality(intArrayOf(), longArrayOf(7), countLow = intArrayOf(lo),
                countHigh = intArrayOf(hi))
            val problem = Problem(0, 0, emptyArray(), arrayOf(factor))

            val solutions = BacktrackSolver(problem.bake()).enumerate().count()

            assertEquals(expected, solutions)
        }
    }
}
