package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SearchClauseResolutionTest {
    @Test
    fun `resolution should remove a complementary pivot and deduplicate remaining literals`() {
        assertContentEquals(intArrayOf(2, 4), resolveSearchClauses(intArrayOf(0, 2), intArrayOf(1, 2, 4), 0))
    }

    @Test
    fun `resolution should decline a tautological result or a missing complementary pivot`() {
        assertNull(resolveSearchClauses(intArrayOf(0, 2), intArrayOf(1, 3), 0))
        assertNull(resolveSearchClauses(intArrayOf(0, 2), intArrayOf(4), 0))
    }

    @Test
    fun `first UIP analysis should recursively drop redundant lower level literals and tighten backjump`() {
        // Level 1: decide b0=true -> implies b1=true via (~b0 v b1) -> implies b2=true via (~b1 v b2).
        // Level 2: decide b3=true (unrelated decision), then component implies b4=true from b2 alone via (~b2 v b4).
        // Level 3: decide b5=true -> implies b6=true via (~b5 v b6), conflict on (~b0 v ~b4 v ~b5 v ~b6).
        // 1UIP yields (~b0 v ~b4 v ~b5); recursive minimization proves ~b4 -> ~b2 -> ~b1 -> ~b0 is redundant,
        // leaving (~b0 v ~b5) and tightening backjump from level 2 to level 1.
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(5, false), Lit.make(6, true))),
            ),
        )
        val lateImplier = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision == SearchDecision.Bool(Lit.make(3, true)) && context.boolValue(2) == true) {
                    context.imply(
                        Lit.make(4, true),
                        SearchExplanation(intArrayOf(Lit.make(2, false), Lit.make(4, true))),
                    )
                } else {
                    ComponentResult.Consistent
                }
        }
        val session = SearchSession(listOf(clauses, lateImplier))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(5, true))))
        assertEquals(2, session.levelOf(Lit.make(4, true)))

        val resolution = session.explainedConflict(
            SearchExplanation(
                intArrayOf(Lit.make(0, false), Lit.make(4, false), Lit.make(5, false), Lit.make(6, false)),
            ),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(setOf(Lit.make(0, false), Lit.make(5, false)), backjump.conflict.guardLiterals.toSet())
        assertEquals(1, backjump.conflict.decisionLevel)
        assertEquals(2, backjump.conflict.lbd)
    }

    @Test
    fun `first UIP analysis should drop root false literals and retain non redundant decisions`() {
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
            ),
        )
        val session = SearchSession(listOf(clauses))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertEquals(true, session.boolValue(0))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

        val resolution = session.explainedConflict(
            SearchExplanation(
                intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, false)),
            ),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(setOf(Lit.make(1, false), Lit.make(3, false)), backjump.conflict.guardLiterals.toSet())
        assertEquals(1, backjump.conflict.decisionLevel)
    }

    @Test
    fun `minimization should decline circular lazy component reasons and stay sound`() {
        val circular = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) == true && context.boolValue(1) == null) {
                    return context.publish(Lit.make(1, true))
                }
                if (context.boolValue(1) == true && context.boolValue(2) == null) {
                    return context.publish(Lit.make(2, true))
                }
                return ComponentResult.Consistent
            }

            override fun reasonFor(literal: Int): SearchExplanation? = when (literal) {
                // Intentionally cites later trail variable b2 as reason for earlier variable b1.
                Lit.make(1, true) -> SearchExplanation(intArrayOf(Lit.make(1, true), Lit.make(2, false)))
                Lit.make(2, true) -> SearchExplanation(intArrayOf(Lit.make(2, true), Lit.make(1, false)))
                else -> null
            }
        }
        val session = SearchSession(listOf(circular))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

        val resolution = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(1, false), Lit.make(2, false), Lit.make(3, false))),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        // Forward-in-trail reason for b1 is declined, so b1 must stay while b2 (implied by b1) may drop.
        assertTrue(Lit.make(1, false) in backjump.conflict.guardLiterals)
        assertTrue(Lit.make(3, false) in backjump.conflict.guardLiterals)
    }
}
