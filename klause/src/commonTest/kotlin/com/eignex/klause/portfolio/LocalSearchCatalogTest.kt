package com.eignex.klause.portfolio

import com.eignex.klause.stats.ProblemClass
import kotlin.test.Test
import kotlin.test.assertEquals

class LocalSearchCatalogTest {

    @Test
    fun `clausal satisfaction should start with the fixed break walk`() {
        val recipes = LocalSearchCatalog.diverse(Kind.CSP, 1, ProblemClass.Sat)

        assertEquals("probsat/plain", recipes.single().label)
    }

    @Test
    fun `clausal optimization should lead with Boolean local search recipes`() {
        val recipes = LocalSearchCatalog.diverse(Kind.COP, 2, ProblemClass.Sat)

        assertEquals(listOf("probsat/plain", "probsat-bandit/fixed"), recipes.map { it.label })
    }

    @Test
    fun `mixed integer models should pair CBLS with adaptive break walk and jump moves`() {
        for (kind in Kind.entries) {
            val recipes = LocalSearchCatalog.diverse(kind, 3, ProblemClass.MixedInteger)

            assertEquals(
                listOf("cbls/fixed", "probsat-bandit/fixed", "fjump/fixed"),
                recipes.map { it.label },
            )
        }
    }

    @Test
    fun `mixed integer portfolio should seat CBLS beside the adaptive break walk`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val facts = ProblemFacts.assumed(Kind.COP, ProblemClass.MixedInteger)

        val local = PortfolioComposition.compose(scenario, facts).filterIsInstance<LocalSearchWorkerConfig>()

        assertEquals(listOf("cbls/fixed", "probsat-bandit/fixed"), local.map { it.label })
    }

    @Test
    fun `scored mixed integer portfolio should retain CBLS variants when linear ratchet is absent`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val facts = ProblemFacts.assumed(Kind.COP, ProblemClass.MixedInteger, linearObjective = false)

        val local = PortfolioComposition.compose(scenario, facts).filterIsInstance<LocalSearchWorkerConfig>()

        assertEquals(listOf("cbls/fixed", "cbls-plateau/ils-basin"), local.map { it.label })
    }
}
