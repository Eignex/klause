package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NodeBudgetTest {

    private fun php(pigeons: Int, holes: Int): Problem {
        fun x(p: Int, h: Int) = p * holes + h
        val factors = ArrayList<Factor>()
        for (p in 0 until pigeons) {
            factors.add(Cardinality(IntArray(holes) { h -> Lit.make(x(p, h), true) }, min = 1, max = holes))
        }
        for (h in 0 until holes) {
            factors.add(Cardinality(IntArray(pigeons) { p -> Lit.make(x(p, h), true) }, min = 0, max = 1))
        }
        return Problem(pigeons * holes, 0, emptyArray(), factors.toTypedArray())
    }

    private fun params(budget: NodeBudget) = BacktrackParams(randomSeed = 1L, pbLearning = false, nodeBudget = budget)

    @Test
    fun `a spent allowance should stop the search short of a verdict`() {
        val budget = NodeBudget(limit = 1)
        val result = BacktrackSolver(php(pigeons = 8, holes = 7).bake()).solve(params(budget))
        assertIs<SolveResult.Unknown>(result, "the first decision exhausts the allowance before the refutation")
        assertTrue(budget.exhausted(), "the allowance is what stopped it, spent=${budget.spent}")
    }

    @Test
    fun `the allowance should not be renewed for a second search`() {
        val budget = NodeBudget(limit = 200)
        val problem = php(pigeons = 8, holes = 7).bake()
        BacktrackSolver(problem).solve(params(budget))
        val afterFirst = budget.spent
        BacktrackSolver(problem).solve(params(budget))
        assertTrue(
            budget.spent - afterFirst < budget.limit,
            "a re-entered search must not get a fresh allowance; it spent ${budget.spent - afterFirst} more",
        )
    }

    @Test
    fun `a local-search run should stop at the move its allowance covers`() {
        val budget = NodeBudget(limit = 100)
        val objective = LinearObjective(boolWeights = LongArray(8 * 7) { 1L })

        val result = LocalSearchSolver(php(pigeons = 8, holes = 7).bake())
            .minimize(objective, LocalSearchParams(randomSeed = 1L, nodeBudget = budget))

        assertEquals((100 * LS_INSTRUCTIONS_PER_WORK).toLong().toDouble(), result.stats.ls.moves.sum)
        assertTrue(budget.exhausted(), "spent=${budget.spent}")
    }

    @Test
    fun `a search that finishes inside its allowance should be unaffected`() {
        val budget = NodeBudget(limit = 1_000_000)
        val result = BacktrackSolver(php(pigeons = 5, holes = 4).bake()).solve(params(budget))
        assertIs<SolveResult.Unsat>(result, "a cap it never reaches must not change the verdict")
    }

    @Test
    fun `a spent allowance should stop an optimize short of a verdict`() {
        val budget = NodeBudget(limit = 1)
        val problem = php(pigeons = 8, holes = 7).bake()
        val objective = LinearObjective(boolWeights = LongArray(8 * 7) { 1L })
        val result = BacktrackSolver(problem).minimize(objective, params(budget))
        assertIs<MinimizeResult.Unknown>(result, "the first decision exhausts the allowance before the refutation")
        assertTrue(budget.exhausted(), "the allowance is what stopped it, spent=${budget.spent}")
    }

    @Test
    fun `an optimize should charge the allowance rather than only its per-slice limit`() {
        val problem = php(pigeons = 8, holes = 7).bake()
        val objective = LinearObjective(boolWeights = LongArray(8 * 7) { 1L })
        val spent = listOf(16L, 64L).map { limit ->
            val budget = NodeBudget(limit = limit)
            BacktrackSolver(problem).minimize(objective, params(budget))
            budget.spent
        }
        assertTrue(
            spent[0] < spent[1],
            "raising the cap must raise the work an optimize does; both caps spent $spent",
        )
    }

    @Test
    fun `a zero allowance should be exhausted before any charge`() {
        val budget = NodeBudget(0L)

        assertTrue(budget.exhausted())
        assertEquals(0L, budget.movesLeft())
        assertEquals(0L, budget.spent)
    }

    @Test
    fun `fractional move prices should carry across segments`() {
        val budget = NodeBudget(5L)
        repeat(3) { budget.spendMoves(1L) }
        assertEquals(3L, budget.spent)

        budget.spendMoves(1L)

        assertEquals(5L, budget.spent)
        assertTrue(budget.exhausted())
    }

    @Test
    fun `remaining instructions should include every move covered by the integer charge`() {
        for (limit in 1L..9L) {
            val budget = NodeBudget(limit)
            val instructions = budget.movesLeft()

            budget.spendMoves(instructions)

            assertTrue(budget.spent <= limit)
            assertEquals(0L, budget.movesLeft())
            budget.spendMoves(1L)
            assertTrue(budget.spent > limit)
        }
    }

    @Test
    fun `remaining instructions should retain fractional capacity after decisions`() {
        val budget = NodeBudget(3L)
        budget.spendMoves(1L)
        budget.spend()

        assertEquals(1L, budget.movesLeft())
        budget.spendMoves(1L)
        assertEquals(3L, budget.spent)
    }

    @Test
    fun `large charges should saturate without restoring an allowance`() {
        val budget = NodeBudget(Long.MAX_VALUE)

        budget.spendMoves(Long.MAX_VALUE)
        budget.spend()

        assertEquals(Long.MAX_VALUE, budget.spent)
        assertEquals(0L, budget.movesLeft())
        assertTrue(budget.exhausted())
    }

    @Test
    fun `a zero solve allowance should permit no backtrack decisions`() {
        val budget = NodeBudget(0L)

        val result = BacktrackSolver(php(5, 4).bake()).solve(params(budget))

        assertIs<SolveResult.Unknown>(result)
        assertEquals(0L, budget.spent)
        assertEquals(0.0, result.stats.search.nodes.sum)
    }

    @Test
    fun `a parallel worker should spend what a cancelled worker leaves`() {
        val budget = NodeBudget(6L)
        val scenario = PortfolioScenario(
            cores = 2,
            arms = 2,
            kind = Kind.CSP,
            engine = EngineMix.BACKTRACK,
            nodeBudget = budget,
            btPool = listOf({ BacktrackRecipe("bounded") { _, _ -> params(budget) } }),
        )
        val workers = PortfolioBuilder.build(php(5, 4).bake(), scenario)

        val result = try {
            assertIs<SolveResult.Unknown>(workers[0].solve(ExecutionControl { true }))
            workers[1].solve(ExecutionControl.Never)
        } finally {
            workers.forEach { it.close() }
        }

        assertEquals(6.0, result.stats.search.nodes.sum)
        assertEquals(6L, budget.spent)
    }
}
