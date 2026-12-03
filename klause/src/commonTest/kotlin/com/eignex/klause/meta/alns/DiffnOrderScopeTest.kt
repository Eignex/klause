package com.eignex.klause.meta.alns

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals

class DiffnOrderScopeTest {
    @Test
    fun `a perpendicular separation chain should preserve intermediate geometry`() {
        val pairs = listOf(0 to 1, 1 to 3, 3 to 2, 4 to 5).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 6, right + 6), longArrayOf(), longArrayOf(2L, 2L),
                widthVars = intArrayOf(left + 12, right + 12),
            )
        }
        val problem = Problem(0, 18, Array(18) { IntDomain(0, 50) }, pairs).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(0, 6, 4, 8, 40, 42, 0, 0, 4, 2, 0, 0, 6, 6, 10, 1, 1, 1))

        val pins = DiffnOrderScope(problem).proposals(LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(
            mapOf(3 to 8L, 4 to 40L, 5 to 42L, 9 to 2L, 10 to 0L, 11 to 0L, 15 to 1L, 16 to 1L, 17 to 1L),
            pins.ints,
        )
    }

    @Test
    fun `a shared member should release a rectangle without a unique separation edge`() {
        val pairs = listOf(0 to 1, 2 to 3).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 4, right + 4), longArrayOf(), longArrayOf(2L, 2L),
                widthVars = intArrayOf(left + 8, right + 8),
            )
        }
        val bounds = listOf(0 to 12, 2 to 13).flatMap { (origin, finish) ->
            listOf(
                Linear(intArrayOf(1, 1, -1), intArrayOf(origin, origin + 8, finish), LinearOp.EQ, 0),
                Linear(intArrayOf(1, -1), intArrayOf(origin, 14), LinearOp.LE, -1),
                Linear(intArrayOf(1, -1), intArrayOf(14, finish), LinearOp.LE, -1),
            )
        }
        val problem = Problem(0, 15, Array(15) { IntDomain(0, 30) }, pairs + bounds).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(0, 5, 2, 20, 0, 0, 0, 10, 5, 5, 8, 1, 5, 10, 3))

        val pins = DiffnOrderScope(problem).proposals(LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(mapOf(3 to 20L, 7 to 10L, 11 to 1L), pins.ints)
    }
}
