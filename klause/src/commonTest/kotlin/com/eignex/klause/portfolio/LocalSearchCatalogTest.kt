package com.eignex.klause.portfolio

import com.eignex.klause.stats.ProblemClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LocalSearchCatalogTest {

    @Test
    fun `clausal satisfaction should start with the fixed break walk`() {
        val recipes = LocalSearchCatalog.diverse(Kind.CSP, 1, ProblemClass.Sat)

        assertEquals("probsat/plain", recipes.single().label)
    }

    @Test
    fun `clausal optimization should retain its general local search leader`() {
        val recipes = LocalSearchCatalog.diverse(Kind.COP, 1, ProblemClass.Sat)

        assertEquals("cbls/fixed", recipes.single().label)
    }

    @Test
    fun `catalog should pair implicit seeded cbls with unconstrained cbls`() {
        assertFalse(LocalSearchCatalog.byLabel("cbls/fixed").seedImplicitOnRestart)
        assertTrue(LocalSearchCatalog.byLabel("cbls-smooth/ils-basin").seedImplicitOnRestart)
    }
}
