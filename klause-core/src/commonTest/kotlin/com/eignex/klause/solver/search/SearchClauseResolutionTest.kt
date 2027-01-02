package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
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

    @Test
    fun `first UIP analysis should stop early on cancellation and charge resolution work without partial learning`() {
        val chainLength = 2_048
        var reasonsRead = 0
        var polls = 0
        var charged = 0L
        var cancelled = false
        val chain = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) != true) return ComponentResult.Consistent
                for (i in 1..chainLength) {
                    if (context.boolValue(i) == null) context.publish(Lit.make(i, true))
                }
                return ComponentResult.Consistent
            }

            override fun reasonFor(literal: Int): SearchExplanation? {
                val variable = literal ushr 1
                if (variable !in 1..chainLength || literal != Lit.make(variable, true)) return null
                reasonsRead++
                cancelled = true
                return SearchExplanation(intArrayOf(Lit.make(variable - 1, false), literal))
            }
        }
        val control = ExecutionControl({
            polls++
            cancelled
        }, WorkMeter { charged += it })
        val session = SearchSession(listOf(chain), cancellation = control)
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        val pollsBefore = polls
        val chargedBefore = charged

        val stopped = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
        )

        assertNull(stopped)
        assertTrue(polls > pollsBefore)
        assertTrue(charged > chargedBefore)
        assertTrue(reasonsRead in 1 until chainLength)
        assertEquals(0, session.learnedClauseCount)
    }

    @Test
    fun `first UIP analysis should stop on work exhaustion and succeed once resumed`() {
        val chainLength = 2_048
        var reasonsRead = 0
        var spent = 0L
        var limit = Long.MAX_VALUE
        val chain = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) != true) return ComponentResult.Consistent
                for (i in 1..chainLength) {
                    if (context.boolValue(i) == null) context.publish(Lit.make(i, true))
                }
                return ComponentResult.Consistent
            }

            override fun reasonFor(literal: Int): SearchExplanation? {
                val variable = literal ushr 1
                if (variable !in 1..chainLength || literal != Lit.make(variable, true)) return null
                reasonsRead++
                return SearchExplanation(intArrayOf(Lit.make(variable - 1, false), literal))
            }
        }
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })
        val session = SearchSession(listOf(chain), cancellation = control)
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        limit = spent + 500L

        val stopped = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
        )

        assertNull(stopped)
        assertTrue(spent >= limit)
        assertTrue(reasonsRead in 1 until chainLength)
        assertEquals(0, session.learnedClauseCount)

        limit = Long.MAX_VALUE
        val resumed = assertIs<SearchConflictResolution.Backjump>(
            session.explainedConflict(
                SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
            ),
        )
        assertEquals(setOf(Lit.make(0, false)), resumed.conflict.guardLiterals.toSet())
        assertEquals(0, resumed.conflict.decisionLevel)
    }

    @Test
    fun `first UIP minimization should drop redundant sparse variables above dense limit`() {
        val anchor = TRAIL_DENSE_BOOL_LIMIT + 10
        val mid = TRAIL_DENSE_BOOL_LIMIT + 11
        val leaf = TRAIL_DENSE_BOOL_LIMIT + 12
        val conflictDec = TRAIL_DENSE_BOOL_LIMIT + 13
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(anchor, false), Lit.make(mid, true))),
                Clause(intArrayOf(Lit.make(mid, false), Lit.make(leaf, true))),
            ),
        )
        val session = SearchSession(listOf(clauses))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(anchor, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(conflictDec, true))))

        val resolution = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(anchor, false), Lit.make(leaf, false), Lit.make(conflictDec, false))),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(
            setOf(Lit.make(anchor, false), Lit.make(conflictDec, false)),
            backjump.conflict.guardLiterals.toSet(),
        )
        assertEquals(1, backjump.conflict.decisionLevel)
    }
}
