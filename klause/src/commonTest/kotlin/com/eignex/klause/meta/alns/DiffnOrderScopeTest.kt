package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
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
    fun `a placement scope should reopen a linked end and hold an unrelated direction`() {
        val rectangles = listOf(0 to 1, 1 to 2).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 3, right + 3), longArrayOf(), longArrayOf(2L, 2L),
                widthVars = intArrayOf(left + 6, right + 6),
            )
        }
        val ends = (0..2).map { start ->
            Linear(intArrayOf(1, 1, -1), intArrayOf(start, start + 6, start + 9), LinearOp.EQ, 0)
        }
        fun direction(id: Int, end: Int, start: Int) =
            ReifiedLinear(id, intArrayOf(1, -1), intArrayOf(end, start), LinearOp.LE, -1)
        val placements = listOf(
            direction(0, 9, 1), direction(1, 1, 9), Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            direction(2, 10, 2), direction(3, 2, 10), Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )
        val problem = Problem(4, 12, Array(12) { IntDomain(0, 50) }, rectangles + ends + placements).bake()
        val center = Sample(booleanArrayOf(true, false, true, false), longArrayOf(0, 9, 15, 0, 0, 0, 8, 5, 4, 8, 14, 19))

        val pins = DiffnPlacementScope.proposal(problem, center).filterNotNull().single()

        assertEquals(mapOf(2 to true), pins.bools)
    }

    @Test
    fun `a placement scope should reopen both borders of the closest nested sides`() {
        val rectangles = (0..2).map { left ->
            Diffn(intArrayOf(left, left + 1), intArrayOf(left + 4, left + 5), longArrayOf(), longArrayOf(2L, 2L),
                widthVars = intArrayOf(left + 8, left + 9))
        }
        val ends = (0..3).map { start ->
            Linear(intArrayOf(1, 1, -1), intArrayOf(start, start + 8, start + 12), LinearOp.EQ, 0)
        }
        fun border(id: Int, first: Int, second: Int) = listOf(
            ReifiedLinear(id, intArrayOf(1, -1), intArrayOf(first, second), LinearOp.LE, -1),
            ReifiedLinear(id + 1, intArrayOf(1, -1), intArrayOf(second, first), LinearOp.LE, -1),
            Clause(intArrayOf(Lit.make(id, true), Lit.make(id + 1, true))),
        )
        val orders = border(0, 1, 12) + border(2, 1, 2) + border(4, 14, 13) + border(6, 3, 1) + border(8, 13, 15)
        val problem = Problem(10, 16, Array(16) { IntDomain(0, 150) }, rectangles + ends + orders).bake()
        val center = Sample(BooleanArray(10) { it % 2 == 0 },
            longArrayOf(100, 10, 12, 1, 0, 3, 6, 9, 40, 14, 10, 32, 140, 24, 22, 33))

        val pins = DiffnPlacementScope.proposal(problem, center).filterNotNull().single()

        assertEquals(mapOf(6 to true, 8 to true), pins.bools)
        assertEquals(listOf(11), pins.deductions.intMaxKeys.toList())
        assertEquals(listOf(40L), pins.deductions.intMaxValues.toList())
    }

    @Test
    fun `a shared rectangle requires common origins in distinct variable size factors`() {
        fun rectangle(left: Int, right: Int) = Diffn(
            intArrayOf(left, right), intArrayOf(left + 5, right + 5), longArrayOf(), longArrayOf(2L, 2L),
            widthVars = intArrayOf(left + 10, right + 10),
        )
        val first = rectangle(0, 1)
        val cases = listOf(arrayOf(rectangle(0, 0)), arrayOf(first, rectangle(2, 3)), arrayOf(first, rectangle(1, 4)))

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
        val solver = BacktrackSolver(problem)

        ConnectedDiffnRepair(solver, LinearObjective(), BacktrackParams(), LpConfig.AUTO).use { repair ->
            val charged = List(8) {
                repair.advance(Assumptions.None, ExecutionControl.Never, 1L) {
                    error("disjoint factors do not acquire a repair center")
                }.work
            }

            assertEquals(List(7) { 1L } + 0L, charged)
        }
    }

    @Test
    fun `a perpendicular boundary box should release only its linked side`() {
        val factors = listOf(0 to 1, 1 to 2).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 3, right + 3), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 6, right + 6), heightVars = intArrayOf(left + 9, right + 9),
            )
        }
        val problem = Problem(0, 12, Array(12) { IntDomain(0, 50) }, factors).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(0, 8, 9, 0, 0, 3, 8, 7, 4, 3, 3, 6))

        val pins = DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(mapOf(2 to 9L, 8 to 4L), pins.ints)
    }

    @Test
    fun `a linked side should keep pins shared with the primary axis`() {
        val heights = intArrayOf(9, 10, 2)
        val factors = listOf(0 to 1, 1 to 2).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 3, right + 3), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 6, right + 6), heightVars = intArrayOf(heights[left], heights[right]),
            )
        }
        val problem = Problem(0, 11, Array(11) { IntDomain(0, 50) }, factors).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(0, 8, 9, 0, 0, 3, 8, 7, 4, 3, 3))

        val pins = DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(mapOf(2 to 9L, 5 to 3L, 8 to 4L), pins.ints)
    }

    @Test
    fun `a linked side should keep a size whose origin borrows an inside order`() {
        val origins = intArrayOf(5, 6, 7, 5, 9)
        val factors = listOf(0 to 1, 2 to 1, 0 to 2, 3 to 4).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(origins[left], origins[right]), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 10, right + 10), heightVars = intArrayOf(left + 15, right + 15),
            )
        }
        val problem = Problem(0, 20, Array(20) { IntDomain(0, 50) }, factors).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(
            0, 8, 0, 18, 22, 0, 1, 3, 0, 1, 8, 8, 8, 4, 4, 3, 5, 3, 4, 3,
        ))

        val pins = DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(4L, pins.intValueOrNull(18))
    }

    @Test
    fun `a linked side should keep pins when the other endpoint is shared with the exterior`() {
        val origins = intArrayOf(5, 6, 7, 6, 9)
        val factors = listOf(0 to 1, 0 to 2, 3 to 4).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(origins[left], origins[right]), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 10, right + 10), heightVars = intArrayOf(left + 15, right + 15),
            )
        }
        val problem = Problem(0, 20, Array(20) { IntDomain(0, 50) }, factors).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(
            0, 8, 30, 9, 9, 0, 0, 0, 0, 3, 8, 7, 5, 2, 2, 3, 3, 3, 3, 6,
        ))

        val pins = DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence().filterNotNull().first()

        assertEquals(6L, pins.intValueOrNull(19))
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
