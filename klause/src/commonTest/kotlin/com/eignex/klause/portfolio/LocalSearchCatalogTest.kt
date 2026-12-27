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
}
