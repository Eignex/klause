package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solver.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ImplicationGraphTest {
    private val cap = 1024

    private fun isFeasible(problem: Problem, sample: Sample): Boolean {
        var a = Assumptions.None
        for (v in 0 until problem.numBoolVars) a = a.withBool(v, sample.bools[v])
        for (v in 0 until problem.numIntVars) a = a.withInt(v, sample.ints[v])
        return problem.propagate(a) !is PropagationResult.Unsat
    }

    private fun reduced(problem: Problem, objectiveBoolVars: Set<Int> = emptySet()): Problem =
        Presolver.run(
            problem.bake(),
            PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1),
            PresolveContext(objectiveBoolCoeffs = objectiveBoolVars.associateWith { 1L }),
        ).problem

    @Test
    fun `merging should keep equivalent cardinality literals distinct`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
                Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), min = 0, max = 1),
            ),
        )

        val cardinality = reduced(problem).factors.filterIsInstance<Cardinality>().single()
        assertEquals(intArrayOf(0, 1).toList(), cardinality.boolVars.toList())
    }

    @Test
    fun `anti-equivalent variables should not be merged`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
        )
        assertTrue(reduced(problem).factors.any { 1 in it.boolVars })
    }

    @Test
    fun `an objective variable should never be merged`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
            ),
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
        val open = Bits(1).also { it.set(0) }
        val problem = Problem(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, open),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            ),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+impl-graph").withEffort(maxRounds = 1))

        val reduced = presolved.problem
        assertTrue(reduced.factors.none { 1 in it.boolVars })
        val lifted = booleanArrayOf(true, false).also { presolved.rebuild.rebuildInto(it) }
        assertEquals(listOf(true, true), lifted.toList())
    }

    @Test
    fun `unused and root fixed columns should not starve equivalence harvesting`() {
        val problem = Problem(
            8, 0, emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(4, true))),
                Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true))),
                Clause(intArrayOf(Lit.make(6, false), Lit.make(7, true))),
                Clause(intArrayOf(Lit.make(7, false), Lit.make(6, true))),
            ),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        val result = ImplicationGraph.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = true, maxCandidates = 2, finiteProblem = problem,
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
            matrix, matrix.newCursor(), isFinite = true, maxCandidates = 4, finiteProblem = problem,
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
                matrix, matrix.newCursor(), isFinite = false, maxCandidates = cap,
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
                matrix, matrix.newCursor(), isFinite = false, maxCandidates = cap,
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
        val problem = Problem(
            128, 0, emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        var polls = 0
        val token = ExecutionControl { ++polls == 5 }

        val result = ImplicationGraph.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = false, maxCandidates = cap, control = token,
        )

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(matrix.composedRebuilds().isEmpty)
        assertEquals(5, polls)
    }
}
