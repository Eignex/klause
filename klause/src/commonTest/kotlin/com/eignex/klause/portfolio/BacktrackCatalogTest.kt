package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.selector.MaxSd
import com.eignex.klause.stats.ProblemClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs

class BacktrackCatalogTest {
    @Test
    fun `small table satisfaction should admit support ordering beside ordinary recipes`() {
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.CSP).profile, extensionalSupports = true) { false }

        val recipes = BacktrackCatalog.ranked(Kind.CSP, facts)

        assertEquals(listOf("satOptimized", "conflictDriven", "support-aware"), recipes.take(3).map { it.label })
        assertIs<MaxSd>(recipes[2].build(3L, null).valueSelector)
        assertEquals("propagation-guided", recipes[3].label)
        assertIs<MaxSd>(recipes[3].build(3L, null).valueSelector)
    }

    @Test
    fun `support ordering should require finite satisfaction with admitted tables`() {
        for ((kind, problemClass, tables) in listOf(
            Triple(Kind.CSP, ProblemClass.FiniteCp, false),
            Triple(Kind.COP, ProblemClass.FiniteCp, true),
            Triple(Kind.CSP, ProblemClass.Sat, true),
            Triple(Kind.CSP, ProblemClass.MixedInteger, true),
        )) {
            val facts = ProblemFacts(
                ProblemFacts.assumed(kind, problemClass).profile, extensionalSupports = tables,
            ) { false }

            val recipes = BacktrackCatalog.ranked(kind, facts)

            assertFalse(recipes.any { it.label == "support-aware" })
            assertFalse(recipes.any { it.label == "propagation-guided" })
        }
    }

    @Test
    fun `clausal satisfaction should lead with its clause only proof recipe`() {
        val facts = ProblemFacts.assumed(Kind.CSP, ProblemClass.Sat)

        val recipes = BacktrackCatalog.ranked(Kind.CSP, facts)

        assertEquals("clausal-balanced", recipes.first().label)
    }

    @Test
    fun `clausal optimization should keep the SAT guard first`() {
        val facts = ProblemFacts.assumed(Kind.COP, ProblemClass.Sat)

        val recipes = BacktrackCatalog.ranked(Kind.COP, facts)

        assertEquals("satOptimized", recipes.first().label)
    }

    @Test
    fun `pseudo Boolean models should rank a pure CDCL recipe behind the SAT guard`() {
        for (kind in Kind.entries) {
            val facts = ProblemFacts.assumed(kind, ProblemClass.PseudoBoolean)

            val recipes = BacktrackCatalog.ranked(kind, facts)

            assertEquals(listOf("satOptimized", "clausal-balanced"), recipes.take(2).map { it.label }, "$kind")
            assertEquals(false, recipes[1].build(1L, null).pbLearning, "$kind")
        }
    }

    @Test
    fun `non Boolean models should exclude pure Boolean clausal recipes`() {
        for (problemClass in listOf(
            ProblemClass.FiniteCp, ProblemClass.MixedInteger, ProblemClass.Continuous, ProblemClass.Open,
        )) {
            val facts = ProblemFacts.assumed(Kind.CSP, problemClass)

            val recipes = BacktrackCatalog.ranked(Kind.CSP, facts)

            assertFalse(recipes.any { it.label.startsWith("clausal-") }, "$problemClass")
        }
    }

    @Test
    fun `byLabel should reject an unknown arm`() {
        assertFailsWith<IllegalStateException> { BacktrackCatalog.byLabel("no-such-arm") }
    }
}
