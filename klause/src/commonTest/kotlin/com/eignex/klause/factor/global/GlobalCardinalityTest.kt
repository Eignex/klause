package com.eignex.klause.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import kotlin.test.Test
import kotlin.test.assertEquals

class GlobalCardinalityTest {
    @Test
    fun `repeated count variables should equal the same occurrence count in every solution`() {
        val factor = GlobalCardinality(intArrayOf(0), longArrayOf(1, 1), countVars = intArrayOf(1, 2))
        val problem = Problem(0, 3, arrayOf(IntDomain(1, 2), IntDomain(0, 1), IntDomain(0, 1)), arrayOf(factor))

        val solutions = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints.toList() }.toSet()

        assertEquals(setOf(listOf(1L, 1L, 1L), listOf(2L, 0L, 0L)), solutions)
    }
}
