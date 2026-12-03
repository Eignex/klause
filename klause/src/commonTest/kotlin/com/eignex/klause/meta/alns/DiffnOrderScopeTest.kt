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
    fun `a perpendicular separation component releases both dimensions of intermediate rectangles`() {
        val scopes = chainScopes(includeUnrelatedPair = true)

        assertEquals(
            mapOf(4 to 40L, 5 to 42L, 10 to 0L, 11 to 0L, 16 to 1L, 17 to 1L, 22 to 2L, 23 to 2L),
            scopes.first().ints,
        )
    }

    @Test
    fun `the endpoint fallback keeps intermediate geometry fixed`() {
        val scopes = chainScopes(includeUnrelatedPair = true)

        assertEquals(
            mapOf(3 to 8L, 4 to 40L, 5 to 42L, 9 to 2L, 10 to 0L, 11 to 0L,
                15 to 1L, 16 to 1L, 17 to 1L, 21 to 2L, 22 to 2L, 23 to 2L),
            scopes.drop(1).first().ints,
        )
    }

    @Test
    fun `a model wide component caps the outside span at the longest primary span`() {
        val scope = chainScopes(includeUnrelatedPair = false).first()

        assertEquals(6L, scope.deductions.intMaxOrNull(14))
    }

    @Test
    fun `a model wide component keeps an incumbent rectangle at the root corner`() {
        val scope = chainScopes(includeUnrelatedPair = false).first()

        assertEquals(mapOf(0 to 0L, 6 to 0L), scope.ints)
    }

    @Test
    fun `the initial endpoint offer widens after shortening the outside span`() {
        val offered = mutableListOf<DiffnOrderScope.SpanTarget?>()

        chainScopes(includeUnrelatedPair = true, preferExpanded = false) { offered.add(it) }.first()

        assertEquals(DiffnOrderScope.SpanTarget(0, 14, 6L), offered.single())
    }

    @Test
    fun `a wider offer first releases the additional rectangle with the most shrinkable span`() {
        val scope = chainScopes(includeUnrelatedPair = true, includeSecondLinkedRectangle = true).first()

        assertEquals(
            mapOf(3 to 8L, 5 to 42L, 9 to 2L, 11 to 0L, 15 to 1L, 17 to 1L, 21 to 2L, 23 to 2L),
            scope.ints,
        )
    }

    @Test
    fun `a wider offer precedes a narrower fallback from a stronger anchor`() {
        val scope = chainScopes(includeUnrelatedPair = true, strongUnrelatedPair = true).first()

        assertEquals(
            mapOf(4 to 30L, 5 to 46L, 10 to 0L, 11 to 0L, 16 to 14L, 17 to 14L, 22 to 2L, 23 to 2L),
            scope.ints,
        )
    }

    @Test
    fun `the wider offer first releases a connected block on the preferred axis`() {
        val pairs = listOf(0 to 1, 1 to 3, 3 to 2, 4 to 5, 5 to 7, 7 to 6).map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 8, right + 8), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 16, right + 16), heightVars = intArrayOf(left + 24, right + 24),
            )
        }
        val problem = Problem(0, 32, Array(32) { IntDomain(0, 50) }, pairs).bake()
        val geometry = longArrayOf(
            0, 8, 4, 10, 0, 0, 4, 2,
            0, 0, 4, 2, 0, 6, 4, 8,
            8, 8, 12, 1, 2, 2, 2, 2,
            2, 2, 2, 2, 6, 6, 10, 1,
        )
        val center = Sample(booleanArrayOf(), geometry)

        val scope = DiffnOrderScope.proposals(problem, LinearObjective(), center, preferredWideningAxis = 1)
            .asSequence().filterNotNull().first()

        assertEquals(listOf(0..3, 8..11, 16..19, 24..27).flatten().associateWith { geometry[it] }, scope.ints)
    }

    private fun chainScopes(
        includeUnrelatedPair: Boolean,
        preferExpanded: Boolean = true,
        includeSecondLinkedRectangle: Boolean = false,
        strongUnrelatedPair: Boolean = false,
        offered: (DiffnOrderScope.SpanTarget?) -> Unit = {},
    ): Sequence<Assumptions> {
        val edges = buildList {
            addAll(listOf(0 to 1, 1 to 3, 3 to 2))
            if (includeUnrelatedPair) add(4 to 5)
            if (includeSecondLinkedRectangle) add(1 to 4)
        }
        val pairs = edges.map { (left, right) ->
            Diffn(
                intArrayOf(left, right), intArrayOf(left + 6, right + 6), longArrayOf(), longArrayOf(),
                widthVars = intArrayOf(left + 12, right + 12),
                heightVars = intArrayOf(left + 18, right + 18),
            )
        }
        val domains = Array(24) { i ->
            if (strongUnrelatedPair && i in 16..17) IntDomain(14, 14) else IntDomain(0, 50)
        }
        val problem = Problem(0, 24, domains, pairs).bake()
        val geometry = longArrayOf(0, 6, 4, 8, 40, 42, 0, 0, 4, 2, 0, 0, 6, 6, 10, 1, 1, 1, 2, 2, 2, 2, 2, 2)
        if (includeSecondLinkedRectangle) {
            geometry[4] = 7L
            geometry[10] = 6L
            geometry[16] = 4L
        }
        if (strongUnrelatedPair) {
            geometry[4] = 30L
            geometry[5] = 46L
            geometry[16] = 14L
            geometry[17] = 14L
        }
        val center = Sample(booleanArrayOf(), geometry)
        val preferredWideningAxis = if (preferExpanded) 0 else null
        return DiffnOrderScope.proposals(problem, LinearObjective(), center, preferredWideningAxis, offered)
            .asSequence().filterNotNull()
    }
}
