package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CardinalitySearchComponentTest {

    private fun sessionOf(vararg cardinalities: Cardinality) =
        SearchSession(listOf(CardinalitySearchComponent(cardinalities.toList())))

    @Test
    fun `a lower bound equal to the literal count should fix every literal at the root`() {
        val session = sessionOf(Cardinality(intArrayOf(0, 2), min = 2, max = 2))

        assertIs<ComponentResult.Consistent>(session.initialize())

        assertEquals(true, session.boolValue(0))
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `an upper bound of zero should falsify every literal at the root`() {
        val session = sessionOf(Cardinality(intArrayOf(0, 2), min = 0, max = 0))

        assertIs<ComponentResult.Consistent>(session.initialize())

        assertEquals(false, session.boolValue(0))
        assertEquals(false, session.boolValue(1))
    }

    @Test
    fun `at most one should falsify the remaining literals once one is true`() {
        val session = sessionOf(Cardinality.atMostOne(intArrayOf(0, 2, 4)))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        assertEquals(false, session.boolValue(1))
        assertEquals(false, session.boolValue(2))
    }

    @Test
    fun `a lower bound should imply its last literal once the others are falsified`() {
        val session = sessionOf(Cardinality(intArrayOf(0, 2, 4), min = 1, max = 3))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))

        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `a literal fixed by one cardinality should propagate the cardinalities it wakes`() {
        val session = sessionOf(
            Cardinality.atMostOne(intArrayOf(0, 2)),
            Cardinality(intArrayOf(2, 4), min = 1, max = 2),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        assertEquals(false, session.boolValue(1))
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `a refuted lower bound should explain itself with the falsified literals`() {
        val session = sessionOf(
            Cardinality.atMostOne(intArrayOf(0, 2, 4)),
            Cardinality(intArrayOf(2, 4), min = 1, max = 2),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())

        val result = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(0)))

        assertEquals(setOf(2, 4), result.explanation?.literals?.toSet())
    }

    @Test
    fun `a cardinality should imply again after its literals are refalsified in another order`() {
        val session = sessionOf(Cardinality(intArrayOf(0, 2, 4), min = 1, max = 3))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        session.popTo(0)

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(5)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))

        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `a negated literal should count its own truth rather than its variable's`() {
        val session = sessionOf(Cardinality(intArrayOf(1, 3), min = 2, max = 2))

        assertIs<ComponentResult.Consistent>(session.initialize())

        assertEquals(false, session.boolValue(0))
        assertEquals(false, session.boolValue(1))
    }

    @Test
    fun `solver should refute bounds no count over the same literals can meet`() {
        val session = sessionOf(
            Cardinality(intArrayOf(0, 2, 4), min = 2, max = 3),
            Cardinality(intArrayOf(0, 2, 4), min = 0, max = 1),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<BooleanSearchResult.Exhausted>(session.solveBoolean(3))
    }

    @Test
    fun `forcing many literals from one cardinality should explain lazily without eager quadratic retention`() {
        val total = 20_000
        val bound = 10_000
        val component = CardinalitySearchComponent(
            listOf(Cardinality(IntArray(total) { Lit.make(it, true) }, min = 0, max = bound)),
        )
        val session = SearchSession(listOf(component))
        assertIs<ComponentResult.Consistent>(session.initialize())

        for (v in 0 until bound) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(v, true))))
        }

        assertEquals(false, session.boolValue(bound))
        assertEquals(false, session.boolValue(total - 1))
        assertNull(session.reasonFor(bound))
        val explanation = assertNotNull(component.reasonFor(Lit.make(bound, false)))
        assertEquals(bound + 1, explanation.literals.size)
        assertTrue(Lit.make(bound, false) in explanation.literals)
        assertTrue(Lit.make(0, false) in explanation.literals)
        assertTrue(Lit.make(bound - 1, false) in explanation.literals)
    }

    @Test
    fun `incremental counting should avoid rescanning a large cardinality row before its bound fires`() {
        val total = 20_000
        val bound = 10_000
        val session = sessionOf(Cardinality(IntArray(total) { Lit.make(it, true) }, min = 0, max = bound))
        assertIs<ComponentResult.Consistent>(session.initialize())

        for (v in 0 until bound - 1) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(v, true))))
        }
        assertNull(session.boolValue(total - 1))

        session.popTo(0)
        for (v in total - bound + 1 until total) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(v, true))))
        }
        assertNull(session.boolValue(0))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertEquals(false, session.boolValue(1))
    }

    @Test
    fun `lazy cardinality explanations should resolve through assumption core extraction`() {
        val component = CardinalitySearchComponent(
            listOf(Cardinality.atMostOne(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))),
        )
        val session = SearchSession(listOf(component))
        assertIs<ComponentResult.Consistent>(session.initialize())

        val unsat = assertIs<AssumptionSearchResult.Unsatisfiable>(
            session.solveWithAssumptions(intArrayOf(Lit.make(3, true), Lit.make(0, true), Lit.make(1, true))),
        )

        assertEquals(setOf(Lit.make(0, true), Lit.make(1, true)), unsat.unsatCore.toSet())
        assertEquals(0, session.decisionLevel)
    }
}
