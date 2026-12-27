package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ImplicationGraphTest {
    private fun reduced(problem: Problem, objectiveBoolVars: Set<Int> = emptySet()): Problem =
        Presolver.run(
            problem.bake(),
            PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1),
            PresolveContext(objectiveBoolCoeffs = objectiveBoolVars.associateWith { 1L }),
        ).problem

    @Test
    fun `merging should keep equivalent cardinality literals distinct`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
            Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), min = 0, max = 1),
        )

        val cardinality = reduced(problem).factors.filterIsInstance<Cardinality>().single()
        assertEquals(intArrayOf(0, 1).toList(), cardinality.boolVars.toList())
    }

    @Test
    fun `anti-equivalent clause variables should merge with flipped reconstruction`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )
        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1))

        assertTrue(presolved.problem.factors.none { 1 in it.boolVars })
        val liftedTrue = booleanArrayOf(true, true, true).also { presolved.rebuild.rebuildInto(it) }
        assertEquals(listOf(true, false, true), liftedTrue.toList())
        val liftedFalse = booleanArrayOf(false, false, false).also { presolved.rebuild.rebuildInto(it) }
        assertEquals(listOf(false, true, false), liftedFalse.toList())
    }

    @Test
    fun `anti-equivalent variables in linear rows should stay unmerged`() {
        val problem = openColumnProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
        )
        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1))

        assertTrue(presolved.problem.factors.any { 1 in it.boolVars })
    }

    @Test
    fun `contradictory equivalence between opposite polarities should refute infeasibility`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(0, true))),
        )
        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1))

        assertTrue(presolved.infeasible)
    }

    @Test
    fun `an objective variable should never be merged`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
        )
        assertTrue(reduced(problem, objectiveBoolVars = setOf(1)).factors.any { 1 in it.boolVars })
    }

    @Test
    fun `an unmerged equivalence cycle should keep the binaries that state it`() {
        val pairs = listOf(0 to 1, 1 to 0, 1 to 2, 2 to 1, 0 to 2, 2 to 0)
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = pairs.map { (a, b) -> Clause(intArrayOf(Lit.make(a, false), Lit.make(b, true))) },
        )

        val reduced = reduced(problem, objectiveBoolVars = setOf(0, 1, 2))

        val split = Sample(booleanArrayOf(true, false, false), LongArray(0))
        assertTrue(!isFeasible(reduced, split))
    }

    @Test
    fun `an equivalence a row reads should be renamed on a model with an open column`() {
        val problem = openColumnProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1))

        val reduced = presolved.problem
        assertTrue(reduced.factors.none { 1 in it.boolVars })
        val lifted = booleanArrayOf(true, false).also { presolved.rebuild.rebuildInto(it) }
        assertEquals(listOf(true, true), lifted.toList())
    }

    @Test
    fun `unused and root fixed columns should not starve equivalence harvesting`() {
        val problem = boolProblem(
            8,
            Clause(intArrayOf(Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(7, false), Lit.make(6, true))),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        val result = ImplicationGraph.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = true, finiteProblem = problem,
        )

        assertTrue(result.changed)
        assertFalse(matrix.composedRebuilds().isEmpty)
        assertTrue(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.none { 7 in it.boolVars })
    }

    @Test
    fun `unused columns should cause no implication probe construction`() {
        val problem = Problem(16, 0, emptyArray(), emptyList()).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val result = ImplicationGraph.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = true, finiteProblem = problem,
            control = budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(result.changed)
        assertEquals(0L, budget.rootConstructionEntries)
    }

    @Test
    fun `graph construction and SCC discovery should stop at the next metered visit`() {
        val pairs = listOf(0 to 1, 1 to 0) + (2 until 16).map { 2 to (it + 1) }
        val problem = Problem(
            17, 0, emptyArray(),
            pairs.map { (a, b) -> Clause(intArrayOf(Lit.make(a, false), Lit.make(b, true))) },
        )
        for (allowance in listOf(1L, 31L, 491L, 681L, 1001L)) {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
            val budget = PresolveBudget(allowance)

            val result = ImplicationGraph.reduceOnMatrix(
                matrix, matrix.newCursor(), isFinite = false,
                control = budget.orSpent(ExecutionControl.Never),
            )

            assertFalse(result.changed, "allowance=$allowance")
            assertTrue(result.interrupted, "allowance=$allowance")
            assertTrue(matrix.composedRebuilds().isEmpty)
            assertTrue(budget.spent() in allowance..allowance + 9, "spent=${budget.spent()}")
        }
    }

    @Test
    fun `interrupted reachability should keep the candidate clause and its implications`() {
        val pairs = listOf(0 to 9) + (0 until 8).map { it to (it + 1) }
        val problem = Problem(
            10, 0, emptyArray(),
            pairs.map { (a, b) -> Clause(intArrayOf(Lit.make(a, false), Lit.make(b, true))) },
        )
        for (allowance in listOf(1611L, 1661L, 1711L)) {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
            val budget = PresolveBudget(allowance)

            val result = ImplicationGraph.reduceOnMatrix(
                matrix, matrix.newCursor(), isFinite = false,
                objectiveBoolVars = (0 until 10).toSet(),
                control = budget.orSpent(ExecutionControl.Never),
            )

            assertFalse(result.changed, "allowance=$allowance")
            assertTrue(result.interrupted, "allowance=$allowance")
            assertTrue(budget.spent() in allowance..allowance + 9, "spent=${budget.spent()}")
            val retained = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            val forced = retained.propagate(Assumptions.None.withBool(0, true)) as PropagationResult.Implied
            assertEquals(true, forced.boolValueOrNull(9))
        }
    }

    @Test
    fun `external cancellation during graph analysis should publish no incomplete merges`() {
        val problem = boolProblem(
            128,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        var polls = 0
        val token = ExecutionControl { ++polls == 5 }

        val result = ImplicationGraph.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = false, control = token,
        )

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(matrix.composedRebuilds().isEmpty)
        assertEquals(5, polls)
    }

    @Test
    fun `finite implication graph should merge equivalences beyond 2048 free booleans`() {
        val target = 2060
        val clauses = listOf(
            Clause(IntArray(target) { Lit.make(it, true) }),
            Clause(intArrayOf(Lit.make(target, false), Lit.make(target + 1, true))),
            Clause(intArrayOf(Lit.make(target + 1, false), Lit.make(target, true))),
        )
        val baked = Problem(target + 2, 0, emptyArray(), clauses).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))

        val result = ImplicationGraph.reduceOnMatrix(matrix, matrix.newCursor(), isFinite = true, finiteProblem = baked)

        assertTrue(result.changed)
        assertFalse(result.interrupted)
        assertTrue(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.none { (target + 1) in it.boolVars })
    }

    @Test
    fun `interrupted finite implication graph should resume across slices to merge trailing equivalence`() {
        val clauses = (0 until 16 step 2).map { v ->
            Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, true)))
        } + listOf(
            Clause(intArrayOf(Lit.make(16, false), Lit.make(17, true))),
            Clause(intArrayOf(Lit.make(17, false), Lit.make(16, true))),
        )
        val baked = Problem(18, 0, emptyArray(), clauses).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val resume = ImplicationResumeState()

        val firstBudget = PresolveBudget(600L)
        val first = ImplicationGraph.reduceOnMatrix(
            matrix, cursor, isFinite = true, finiteProblem = baked,
            control = firstBudget.orSpent(ExecutionControl.Never), resume = resume,
        )
        assertTrue(first.interrupted)
        assertFalse(first.changed)

        val secondBudget = PresolveBudget(Long.MAX_VALUE)
        val second = ImplicationGraph.reduceOnMatrix(
            matrix, cursor, isFinite = true, finiteProblem = baked,
            control = secondBudget.orSpent(ExecutionControl.Never), resume = resume,
        )
        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertTrue(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.none { 17 in it.boolVars })
    }
}
