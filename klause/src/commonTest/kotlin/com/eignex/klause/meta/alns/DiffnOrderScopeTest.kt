package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class DiffnOrderScopeTest {
    @Test
    fun `a shared rectangle requires common origins in distinct variable size factors`() {
        val (repeated, first, separate, shared) = listOf(0 to 0, 0 to 1, 2 to 3, 1 to 4).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 5, right + 5), longArrayOf(), longArrayOf(2L, 2L),
                widthVars = intArrayOf(left + 10, right + 10),
            )
        }
        val cases = listOf(arrayOf(repeated), arrayOf(first, separate), arrayOf(first, shared))

        assertEquals(listOf(false, false, true), cases.map { factors ->
            DiffnOrderScope.sharedRectangleAdmission(factors).asSequence().filterNotNull().single()
        })
    }

    @Test
    fun `rectangle admission should resume a paid scan through disjoint factors`() {
        val disjoint = listOf(0 to 1, 2 to 3).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 4, right + 4), longArrayOf(), longArrayOf(2L, 2L),
                widthVars = intArrayOf(left + 8, right + 8),
            )
        }
        val problem = Problem(0, 12, Array(12) { IntDomain(0, 5) }, disjoint).bake()

        ConnectedDiffnRepair(BacktrackSolver(problem), LinearObjective(), BacktrackParams(), LpConfig.AUTO).use { repair ->
            val charged = List(8) {
                repair.advance(Assumptions.None, ExecutionControl.Never, 1L) {
                    error("disjoint factors do not acquire a repair center")
                }.work
            }

            assertEquals(List(7) { 1L } + 0L, charged)
        }
    }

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

        val pins = DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(
            mapOf(3 to 8L, 4 to 40L, 5 to 42L, 9 to 2L, 10 to 0L, 11 to 0L, 15 to 1L, 16 to 1L, 17 to 1L),
            pins.ints,
        )
    }
}
