package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.IndomainRandom
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.RandomVariable
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.VarRef
import com.eignex.kumulant.bandit.univariate.MultiArmedBandit
import com.eignex.kumulant.bandit.univariate.UCB1
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SelectorPortfolioTest {

    private fun simpleAllDifferent(n: Int) = intProblem(
        Array(n) { IntDomain(0, (n - 1).toLong()) },
        AllDifferent(IntArray(n) { it }),
    )

    @Test
    fun `portfolio should solve with the default Bernoulli reward`() {
        val portfolio = SelectorPortfolio.ucb1(
            listOf(
                SelectorPortfolio.Arm("input+min", InputOrder, IndomainMin),
                SelectorPortfolio.Arm("smallest+random", SmallestDomain, IndomainRandom),
            ),
        )
        val r = BacktrackSolver(simpleAllDifferent(5).bake()).solve(
            BacktrackParams(
                variableSelector = portfolio.variableSelector,
                valueSelector = portfolio.valueSelector,
                randomSeed = 0L,
            ),
        )
        val sat = assertIs<SolveResult.Sat>(r)
        assertEquals((0L..4L).toSet(), sat.assignment.ints.toSet())
    }

    @Test
    fun `portfolio should switch arms across restarts`() {
        val portfolio = SelectorPortfolio.ucb1(
            listOf(
                SelectorPortfolio.Arm("a", InputOrder, IndomainMin),
                SelectorPortfolio.Arm("b", SmallestDomain, IndomainMax),
                SelectorPortfolio.Arm("c", RandomVariable, IndomainRandom),
            ),
        )
        val visited = HashSet<SelectorPortfolio.Arm>()
        visited.add(portfolio.current)
        repeat(20) {
            portfolio.variableSelector.onRestart()
            portfolio.valueSelector.onRestart()
            visited.add(portfolio.current)
        }
        assertTrue(
            visited.size >= 2,
            "UCB1 should have explored at least 2 arms across 20 restarts; got ${visited.size}",
        )
    }

    @Test
    fun `portfolio should reject mismatched arm count and bandit size`() {
        val ex = runCatching {
            SelectorPortfolio(
                arms = listOf(SelectorPortfolio.Arm("a", InputOrder, IndomainMin)),
                bandit = MultiArmedBandit(nbrArms = 3, policy = UCB1()),
            )
        }.exceptionOrNull()
        assertTrue(ex is IllegalArgumentException, "expected IllegalArgumentException; got $ex")
    }

    @Test
    fun `portfolio should forward run stats to a custom reward`() {
        var lastStats: SelectorPortfolio.RunStats? = null
        val portfolio = SelectorPortfolio(
            arms = listOf(
                SelectorPortfolio.Arm("a", InputOrder, IndomainMin),
                SelectorPortfolio.Arm("b", InputOrder, IndomainMax),
            ),
            bandit = MultiArmedBandit(nbrArms = 2, policy = UCB1()),
            rewardFn = { stats ->
                lastStats = stats
                if (stats.solutionsFound > 0) 1.0 else 0.0
            },
        )
        portfolio.variableSelector.onConflict(VarRef.IntVar(0))
        portfolio.variableSelector.onConflict(VarRef.IntVar(1))
        portfolio.variableSelector.onSolution(
            Sample(BooleanArray(0), longArrayOf(0)),
        )
        portfolio.variableSelector.onRestart()
        val firstStats = requireNotNull(lastStats)
        assertEquals(2, firstStats.conflicts)
        assertEquals(1, firstStats.solutionsFound)
        portfolio.variableSelector.onRestart()
        val resetStats = requireNotNull(lastStats)
        assertEquals(0, resetStats.conflicts)
        assertEquals(0, resetStats.solutionsFound)
    }

    @Test
    fun `portfolio should restore a high-activity variable to a heap arm after backtrack`() {
        val session = PropagationSession(Problem(4, 0, emptyArray(), emptyArray()))
        val rng = Random(0)
        val portfolio = SelectorPortfolio(
            arms = listOf(
                SelectorPortfolio.Arm("input", InputOrder, IndomainMin),
                SelectorPortfolio.Arm("vsids", Vsids(), IndomainMin),
            ),
            bandit = MultiArmedBandit(nbrArms = 2, policy = UCB1()),
        )
        assertTrue(portfolio.variableSelector.tracksUnassign)
        BacktrackBrancher(
            session = session,
            params = BacktrackParams(
                variableSelector = portfolio.variableSelector,
                valueSelector = portfolio.valueSelector,
                randomSeed = 0L,
            ),
            sink = null,
        )
        if (portfolio.current.label != "vsids") {
            portfolio.variableSelector.onRestart()
            portfolio.valueSelector.onRestart()
        }
        assertEquals("vsids", portfolio.current.label)
        val first = assertNotNull(portfolio.variableSelector.pick(session, rng))
        val target = VarRef.Bool(if (first == VarRef.Bool(0)) 1 else 0)
        portfolio.variableSelector.onConflict(target, PropagationResult.Unsat())
        session.pinBool(target.varId, true)
        val second = assertNotNull(portfolio.variableSelector.pick(session, rng))
        assertNotEquals(target, second)

        session.popLast()

        assertEquals(target, portfolio.variableSelector.pick(session, rng))
    }
}
