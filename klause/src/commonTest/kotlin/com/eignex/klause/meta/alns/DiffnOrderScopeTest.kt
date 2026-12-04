package com.eignex.klause.meta.alns

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class DiffnOrderScopeTest {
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
    fun `a realized rectangle separation should connect an exterior end to the span support`() {
        assertEquals(mapOf(3 to 7L, 7 to 5L, 11 to 4L, 15 to 3L), spanSupportPins(foldedEndpoint = false))
    }

    @Test
    fun `matching exact equalities should recover a folded span endpoint`() {
        assertEquals(mapOf(3 to 7L, 7 to 5L, 11 to 4L, 15 to 3L), spanSupportPins(foldedEndpoint = true))
    }

    @Test
    fun `an exterior origin should extend the perpendicular boundary scope`() {
        assertEquals(mapOf(3 to 7L, 11 to 4L), spanSupportPins(
            foldedEndpoint = false, throughOrigin = true,
        ))
    }

    @Test
    fun `each extent alias visited should spend scope work once`() {
        val unused = spanSupportProposals(false, aliasesOn = 9).indexOfFirst { it != null }
        val visited = spanSupportProposals(false, aliasesOn = 8).indexOfFirst { it != null }

        assertEquals(8, visited - unused)
    }

    @Test
    fun `an active path should pass over the box with the perpendicular side`() {
        val pins = spanSupportProposals(false, throughBothEnds = true).filterNotNull().first().ints

        assertEquals(mapOf(3 to 7L, 7 to 5L, 11 to 4L, 15 to 3L), pins)
    }

    private fun spanSupportPins(foldedEndpoint: Boolean, throughOrigin: Boolean = false): Map<Int, Long> =
        spanSupportProposals(foldedEndpoint, throughOrigin).filterNotNull().first().ints

    private fun spanSupportProposals(
        foldedEndpoint: Boolean,
        throughOrigin: Boolean = false,
        aliasesOn: Int? = null,
        throughBothEnds: Boolean = false,
    ): Sequence<Assumptions?> {
        val rectangles = listOf(0 to 1, 1 to 3, 2 to 3).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 4, right + 4), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 8, right + 8), heightVars = intArrayOf(left + 12, right + 12),
            )
        }
        val ends = (1..3).map { box ->
            Linear(longArrayOf(1, 1, -1), intArrayOf(box, box + 8, box + 16), LinearOp.EQ, 0L)
        } + Linear(longArrayOf(1, 1, -1), intArrayOf(7, 15, 20), LinearOp.EQ, 0L)
        val span = when {
            foldedEndpoint -> listOf(
                Linear(longArrayOf(-1, 1, 2), intArrayOf(8, 21, 22), LinearOp.EQ, 0L),
                Linear(longArrayOf(-2, 1, -1, -1), intArrayOf(22, 16, 0, 21), LinearOp.EQ, -2L),
            )
            aliasesOn != null -> (25..32).map { alias ->
                val offset = if (aliasesOn == 8) 0L else -1L
                Linear(longArrayOf(1, -1), intArrayOf(aliasesOn, alias), LinearOp.EQ, offset)
            } + listOf(
                Linear(longArrayOf(1, -1), intArrayOf(8, 24), LinearOp.EQ, 0L),
                Linear(longArrayOf(1, 1, -1), intArrayOf(0, 24, 16), LinearOp.EQ, 0L),
            )
            else -> listOf(Linear(longArrayOf(1, 1, -1), intArrayOf(0, 8, 16), LinearOp.EQ, 0L))
        }
        val endpoint = if (foldedEndpoint) 6L else 8L
        val support = when {
            throughOrigin -> listOf(DifferenceEdge(16, 2, 2L - endpoint), DifferenceEdge(2, 0, -1L))
            throughBothEnds -> listOf(
                DifferenceEdge(16, 18, 0L), DifferenceEdge(18, 19, 3L), DifferenceEdge(19, 0, -10L),
            )
            else -> listOf(
                DifferenceEdge(16, 6, 9L - endpoint), DifferenceEdge(20, 18, 0L), DifferenceEdge(18, 0, -7L),
            )
        }
        val rows = support.map { edge ->
            Linear(longArrayOf(1, -1), intArrayOf(edge.target, edge.source), LinearOp.LE, edge.bound)
        }
        val count = if (aliasesOn == null) 24 else 33
        val problem = Problem(0, count, Array(count) { IntDomain(0, 50) },
            rectangles + ends + span + rows + DifferenceSystem(support)).bake()
        val center = Sample(booleanArrayOf(), longArrayOf(
            0, 8, 2, 7, 0, 0, 9, 5, 8, 7, 6, 4, 3, 3, 3, 3, endpoint, 15, 8, 11, 8, 2, 3, 4,
        ) + LongArray(count - 24) { 8L })

        return DiffnOrderScope.proposals(problem, LinearObjective(), center).asSequence()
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
