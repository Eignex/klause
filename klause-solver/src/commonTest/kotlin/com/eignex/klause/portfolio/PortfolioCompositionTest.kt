package com.eignex.klause.portfolio

import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.ProblemClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PortfolioCompositionTest {
    @Test
    fun `a repeated local search slot should draw a fresh recipe from the supplied pool`() {
        val choices = listOf("cbls/fixed", "probsat/plain").iterator()
        val scenario = PortfolioScenario.sequential(Kind.CSP, EngineMix.LOCAL_SEARCH, arms = 3).copy(
            lsPool = listOf({ LocalSearchCatalog.byLabel(choices.next()) }, LocalSearchCatalog.factory("fjump/fixed")),
        )

        val arms = PortfolioComposition.compose(scenario)

        assertEquals(listOf("cbls/fixed", "fjump/fixed", "probsat/plain"), arms.map { it.label })
    }

    @Test
    fun `the node allowance should reach every arm that runs a backtrack engine`() {
        val budget = NodeBudget(limit = 100)
        val arms = PortfolioComposition.compose(
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.MIXED, arms = 6).copy(nodeBudget = budget),
        )

        for (arm in arms) {
            when (arm) {
                is BacktrackWorkerConfig ->
                    assertSame(budget, arm.recipe.build(1L, null).nodeBudget, "backtrack arm ${arm.label}")

                is AlnsWorkerConfig -> assertSame(budget, arm.nodeBudget, "hybrid-ALNS arm ${arm.label}")

                else -> Unit
            }
        }
        assertTrue(arms.any { it is AlnsWorkerConfig })
    }

    @Test
    fun `selector diversity should be a finite model need`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val profile = ProblemFacts.assumed(Kind.COP).profile
        for (problemClass in ProblemClass.entries.filter { it != ProblemClass.FiniteCp }) {
            val facts = ProblemFacts(profile.copy(problemClass = problemClass)) { false }

            val plan = PortfolioComposition.plan(scenario, facts)

            assertFalse(ArmRole.SelectorDiversity in plan.roles, "$problemClass")
        }
    }

    @Test
    fun `a Boolean objective should seat the core worker`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile, booleanObjective = true) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        val core = plan.arms.indexOfFirst { it is CoreGuidedWorkerConfig }
        assertEquals(1, plan.arms.count { it is CoreGuidedWorkerConfig })
        assertEquals(ArmRole.ObjectiveCores, plan.roles[core])
        assertEquals(scenario.arms, plan.arms.size)
    }

    @Test
    fun `a smaller roster should be a prefix of a larger one among pools with more arms than cores`() {
        val cases = listOf(
            Kind.COP to ProblemFacts.assumed(Kind.COP),
            Kind.COP to ProblemFacts(ProblemFacts.assumed(Kind.COP).profile, booleanObjective = true) { false },
            Kind.COP to ProblemFacts.assumed(Kind.COP, ProblemClass.MixedInteger),
            Kind.CSP to ProblemFacts.assumed(Kind.CSP),
            Kind.CSP to ProblemFacts.assumed(Kind.CSP, ProblemClass.Sat),
        )
        for ((kind, facts) in cases) {
            val small = PortfolioComposition.compose(PortfolioScenario.sequential(kind), facts).map { it.label }
            for ((cores, arms) in listOf(1 to 12, 4 to 8, 1 to 80)) {
                val scenario = PortfolioScenario.parallel(cores, kind, arms = arms)

                val large = PortfolioComposition.compose(scenario, facts).map { it.label }

                assertEquals(arms, large.size)
                assertEquals(small, large.take(small.size), "$kind cores=$cores arms=$arms")
            }
        }
    }

    @Test
    fun `a pool with a core per arm should keep its cores from the neighbourhood arm`() {
        val scenario = PortfolioScenario.parallel(4, Kind.COP)

        val arms = PortfolioComposition.compose(scenario)

        assertEquals(4, arms.size)
        assertFalse(arms.any { it is AlnsWorkerConfig })
    }

    @Test
    fun `continuous local search should seat one default worker across core counts`() {
        for (kind in listOf(Kind.CSP, Kind.COP)) {
            val facts = ProblemFacts.assumed(kind, ProblemClass.Continuous)
            for (scenario in listOf(
                PortfolioScenario.sequential(kind, EngineMix.LOCAL_SEARCH),
                PortfolioScenario.parallel(4, kind, EngineMix.LOCAL_SEARCH),
            )) {
                val arms = PortfolioComposition.compose(scenario, facts)

                assertTrue(arms.single() is LocalSearchWorkerConfig)
            }
        }
    }

    @Test
    fun `pseudo Boolean satisfaction should seat a pure CDCL arm alongside cutting planes`() {
        val facts = ProblemFacts.assumed(Kind.CSP, ProblemClass.PseudoBoolean)
        val scenario = PortfolioScenario.sequential(Kind.CSP)

        val btArms = PortfolioComposition.compose(scenario, facts).filterIsInstance<BacktrackWorkerConfig>()
        val pureCdcl = btArms.single { it.label == "clausal-balanced" }

        assertEquals(false, pureCdcl.recipe.build(1L, null).pbLearning)
        assertTrue(btArms.any { it.label == "satOptimized" && it.recipe.build(1L, null).pbLearning == null })
    }
}
