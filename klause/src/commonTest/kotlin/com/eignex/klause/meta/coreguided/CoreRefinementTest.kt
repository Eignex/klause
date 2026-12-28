package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CoreRefinementTest {
    @Test
    fun `refinement removes an unrelated pin by a joint refutation`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never) {}

        assertContentEquals(literals.copyOfRange(1, 3), refined)
    }

    @Test
    fun `refinement retains transitive premises of propagated assumptions`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))),
        )).bake()
        val literals = intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never) {}

        assertContentEquals(intArrayOf(literals[0], literals[2]), refined)
    }

    @Test
    fun `refinement checks every trial under caller conditions`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true)))).bake()
        val literals = intArrayOf(Lit.make(1, true), Lit.make(2, true))

        val refined = CoreRefinement.refine(problem, literals, Assumptions(bools = mapOf(0 to false)),
            ExecutionControl.Never) {}

        assertContentEquals(intArrayOf(literals[1]), refined)
    }

    @Test
    fun `interruption before a verified shrink retains the certified input core`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        var probes = 0

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl { probes >= 1 },
            onProbe = { probes++ }) {}

        assertContentEquals(literals, refined)
    }

    @Test
    fun `interruption after a verified shrink retains the reduced core`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        var probes = 0

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl { probes >= 2 },
            onProbe = { probes++ }) {}

        assertContentEquals(literals.copyOfRange(1, 3), refined)
    }

    @Test
    fun `work limit after a verified shrink retains the reduced core`() {
        val literals = IntArray(4) { Lit.make(it, true) }
        val problem = Problem(4, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(2, 4)))).bake()
        var firstProbeWork = 0L
        CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never,
            candidates = intArrayOf(literals[0])) { firstProbeWork += it }

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never,
            workLimit = firstProbeWork + 1L) {}

        assertContentEquals(literals.copyOfRange(1, 4), refined)
    }

    @Test
    fun `refinement charges only the scan when construction cannot be funded`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        val constructionEntries = 6L
        var work = 0L

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never,
            workLimit = constructionEntries + 1L) { work += it }

        assertContentEquals(literals, refined)
        assertTrue(work < constructionEntries)
    }

    @Test
    fun `oll probes a seed refuted by a caller integer pin`() {
        val problem = Problem(3, 1, arrayOf(IntDomain(0, 2)), arrayOf(
            Linear.reified(Lit.make(2, true), longArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
        )).bake()
        val floors = mutableListOf<Double>()
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = mapOf(0 to 1L)),
            objectiveLowerBoundSink = { floors += it })
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 2, 100)), params,
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(100.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(listOf(100.0), floors)
    }

    @Test
    fun `oll consumes a smaller weighted core`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))).bake()
        val floors = mutableListOf<Double>()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 100, 100)),
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { floors += it }),
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(100.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(listOf(100.0), floors)
    }

    @Test
    fun `oll consumes a smaller seed core after propagation conflicts`() {
        val problem = Problem(4, 0, emptyArray(), Array(2) { sign ->
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, sign == 0)))
        }).bake()
        val floors = mutableListOf<Double>()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 7, 7)),
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { floors += it }),
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(7.0, optimal.objective)
        assertEquals(listOf(7.0), floors)
        assertFalse(optimal.sample.boolValue(0))
    }

    @Test
    fun `oll consumes a smaller core from a tree refutation`() {
        val problem = treeConflict().bake()
        val floors = mutableListOf<Double>()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 100, 100)),
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { floors += it }),
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(100.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(listOf(100.0), floors)
    }

    private fun treeConflict(): Problem = Problem(5, 0, emptyArray(), Array(4) { signs ->
        Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true),
            Lit.make(3, signs and 1 == 0), Lit.make(4, signs and 2 == 0)))
    })

    @Test
    fun `caller pins remain attached to projected cores`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true)))).bake()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(0, 1, 1)),
            BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(bools = mapOf(0 to false)),
            ), LpSolveContext.Production,
            coreRefinement = CoreRefinementMode.REASONS)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `standalone refinement shrinks cores larger than previous literal cap when work funded`() {
        val n = 40
        val literals = IntArray(n) { Lit.make(it, true) }
        val problem = Problem(n, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(n - 2, true), Lit.make(n - 1, true))),
        )).bake()

        val refined = CoreRefinement.refine(
            problem, literals, Assumptions.None, ExecutionControl.Never, workLimit = 100_000L,
        ) {}

        assertContentEquals(intArrayOf(literals[n - 2], literals[n - 1]), refined)
    }

    @Test
    fun `oll shrinks a large core via persistent session probes without static size caps`() {
        val n = 50
        val problem = Problem(n, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(n - 3, true), Lit.make(n - 2, true), Lit.make(n - 1, true))),
        )).bake()
        val weights = LongArray(n) { if (it >= n - 3) 100L else 1L }
        val objective = LinearObjective(weights)
        val publishedBounds = mutableListOf<Double>()
        val params = BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { publishedBounds += it })
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(100L, objective.evaluateLong(optimal.sample))
        assertTrue(
            optimal.sample.boolValue(n - 3) || optimal.sample.boolValue(n - 2) || optimal.sample.boolValue(n - 1),
        )
        assertEquals(100.0, publishedBounds.firstOrNull())
    }

    @Test
    fun `oll shrinks a large tree refuted core using the persistent query session`() {
        // Cheap softs 0..139 imply auxiliary `y` through a 141-literal clause (exceeding reason-projection width),
        // while expensive soft 140 also implies `y`. A tree conflict on `(~y v x140 v x141 v +-a v +-b)` leaves
        // all 142 softs unprojected; persistent-session minimization drops the cheap softs to reach bound 100 directly.
        val cheapCount = 140
        val y = cheapCount + 2
        val a = cheapCount + 3
        val b = cheapCount + 4
        val clauses = ArrayList<Clause>(6)
        clauses.add(Clause(IntArray(cheapCount + 1) { if (it < cheapCount) Lit.make(it, true) else Lit.make(y, true) }))
        clauses.add(Clause(intArrayOf(Lit.make(cheapCount, true), Lit.make(y, true))))
        for (signs in 0..3) {
            clauses.add(Clause(intArrayOf(
                Lit.make(y, false),
                Lit.make(cheapCount, true),
                Lit.make(cheapCount + 1, true),
                Lit.make(a, signs and 1 == 0),
                Lit.make(b, signs and 2 == 0),
            )))
        }
        val problem = Problem(cheapCount + 5, 0, emptyArray(), clauses).bake()
        val weights = LongArray(cheapCount + 5) {
            when {
                it in cheapCount..(cheapCount + 1) -> 100L
                it < cheapCount -> 1L
                else -> 0L
            }
        }
        val objective = LinearObjective(weights)
        val publishedBounds = mutableListOf<Double>()
        val params = BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { publishedBounds += it })
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(100L, objective.evaluateLong(optimal.sample))
        assertTrue(optimal.sample.boolValue(cheapCount) || optimal.sample.boolValue(cheapCount + 1))
        assertEquals(100.0, publishedBounds.firstOrNull())
    }
}
