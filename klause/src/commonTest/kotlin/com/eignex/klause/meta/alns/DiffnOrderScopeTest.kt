package com.eignex.klause.meta.alns

import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals

class DiffnOrderScopeTest {
    @Test
    fun `a perpendicular separation path should release the largest outside span`() {
        val main = Diffn(
            intArrayOf(0, 1, 2), intArrayOf(5, 6, 7), longArrayOf(), longArrayOf(2L, 2L, 2L),
            widthVars = intArrayOf(10, 11, 12),
        )
        val unrelated = Diffn(
            intArrayOf(3, 4), intArrayOf(8, 9), longArrayOf(), longArrayOf(2L, 2L),
            widthVars = intArrayOf(13, 14),
        )
        val problem = Problem(0, 15, Array(15) { IntDomain(0, 50) }, listOf(main, unrelated)).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(0, 6, 1, 40, 42, 0, 0, 2, 0, 0, 6, 6, 10, 1, 1))

        val pins = DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(mapOf(3 to 40L, 4 to 42L, 8 to 0L, 9 to 0L, 13 to 1L, 14 to 1L), pins.ints)
    }
}
