package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SearchSessionLearningTest {
    @Test
    fun `conflict retention should depend on whether the component keeps its own explanations`() {
        listOf(true to 0, false to 1).forEach { (retains, expectedCount) ->
            val session = SearchSession(listOf(ConflictingComponent(retains = retains)))

            drainToExhaustion(session.openRun(numBoolVars = 1))

            assertEquals(expectedCount, session.learnedClauseCount, "retains=$retains")
        }
    }

    private fun drainToExhaustion(run: SearchRun) {
        repeat(DRAIN_LIMIT) {
            if (run.next() is SearchRunEvent.Exhausted) return
        }
        error("traversal did not exhaust a single-variable space")
    }

    // The shared analyzer defers to a native resolver, so retention is the only way the conflict is kept.
    private class ConflictingComponent(private val retains: Boolean) : SearchConflictResolver {
        override val retainsOwnExplanations: Boolean get() = retains

        override fun propagate(context: SearchContext): ComponentResult = if (context.boolValue(0) == true) {
            ComponentResult.Conflict(SearchExplanation(intArrayOf(1)))
        } else {
            ComponentResult.Consistent
        }

        override fun resolveConflict(context: SearchContext): SearchConflictResolution =
            SearchConflictResolution.Chronological
    }

    @Test
    fun `Boolean driver should retain a sound leaf explanation as a learned clause`() {
        val session = SearchSession(listOf(leafCheck { context ->
            if (context.boolValue(0) == false) ComponentCheck.Infeasible(SearchExplanation(intArrayOf(0)))
            else ComponentCheck.Feasible
        }))

        assertIs<BooleanSearchResult.Satisfied>(session.solveBoolean(1))

        assertEquals(1, session.learnedClauseCount)
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `shared analysis should resolve a nonasserting theory conflict to first UIP`() {
        val theory = object : SearchConflictResolver {
            override val prefersNativeConflictAnalysis: Boolean get() = false

            override fun propagate(context: SearchContext): ComponentResult = if (
                context.boolValue(3) == true && context.boolValue(4) == true
            ) {
                ComponentResult.Conflict(SearchExplanation(intArrayOf(3, 7, 9)))
            } else {
                ComponentResult.Consistent
            }

            override fun resolveConflict(context: SearchContext): SearchConflictResolution =
                error("mixed conflicts use shared analysis")
        }
        val session = SearchSession(
            listOf(
                ClauseSearchComponent(
                    listOf(
                        Clause(intArrayOf(0, 2)),
                        Clause(intArrayOf(4, 6)),
                        Clause(intArrayOf(4, 8)),
                    ),
                ),
                theory,
            ),
        )
        var learned: SearchLearnedConflict? = null
        val run = session.openRun(
            numBoolVars = 5,
            observer = object : SearchRunObserver {
                override fun onLearnedConflict(conflict: SearchLearnedConflict) {
                    learned = conflict
                }
            },
        )

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(1, session.learnedClauseCount)
        assertEquals(1, learned?.decisionLevel)
        assertTrue(learned?.guardLiterals?.contentEquals(intArrayOf(3, 4)) == true)
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `a learned conflict whose propagation is indeterminate should leave the run unknown`() {
        // Not b0 and not b1 conflict, so the learned b0 or b1 backjumps into not b0, b1, which the theory cannot
        // decide; b0 is refuted without a learned clause. Nothing refutes that undecided region.
        val theory = object : SearchConflictResolver {
            override val prefersNativeConflictAnalysis: Boolean get() = false

            override fun propagate(context: SearchContext): ComponentResult = when {
                context.boolValue(0) == true -> ComponentResult.Conflict()

                context.boolValue(0) == false && context.boolValue(1) == false -> ComponentResult.Conflict(
                    SearchExplanation(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                )

                context.boolValue(0) == false && context.boolValue(1) == true -> ComponentResult.Indeterminate

                else -> ComponentResult.Consistent
            }

            override fun resolveConflict(context: SearchContext): SearchConflictResolution =
                SearchConflictResolution.Chronological
        }
        val session = SearchSession(listOf(theory))
        val run = session.openRun(numBoolVars = 2)

        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<SearchRunEvent.Indeterminate>(run.next())
    }

    @Test
    fun `shared analysis should identify a root explanation as exhausted`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0)))

        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(
            SearchConflictResolution.Exhausted,
            session.explainedConflict(SearchExplanation(intArrayOf(1))),
        )
        assertEquals(0L, session.learnedClauseStats().assertingConflicts)
        assertEquals(0L, session.learnedClauseStats().nonAssertingConflicts)
    }

    @Test
    fun `node policy should learn at its asserting backjump level`() {
        var appliedAt: Int? = null
        var learnedBackjumps = 0
        val observer = object : SearchRunObserver {
            override fun onLearnedNodeBackjump() {
                learnedBackjumps++
            }
        }
        val session = SearchSession(emptyList())
        val run = session.openRun(
            numBoolVars = 2,
            nodePolicy = backjumpOnceAtLevelTwo(conflictLbd = 1, levels = intArrayOf(1)) {
                appliedAt = it.decisionLevel
            },
            observer = observer,
        )

        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(1, appliedAt)
        assertEquals(1, learnedBackjumps)
    }

    @Test
    fun `learned conflicts should feed restart quality and observer metadata before backjumping`() {
        var recorded: Pair<Int, Int>? = null
        var observedLevels: IntArray? = null
        val restart = object : SearchRestartPolicy {
            override fun recordConflict(lbd: Int, trailSize: Int) {
                recorded = lbd to trailSize
            }

            override fun shouldRestart(decisionsThisRun: Long): Boolean = false
        }
        val session = SearchSession(emptyList())
        val run = session.openRun(
            numBoolVars = 2,
            params = SearchSolveParams(restart = restart),
            nodePolicy = backjumpOnceAtLevelTwo(conflictLbd = 7, levels = intArrayOf(1, 4)),
            observer = object : SearchRunObserver {
                override fun onLearnedConflict(conflict: SearchLearnedConflict) {
                    observedLevels = conflict.decisionLevels
                }
            },
        )

        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(7 to 2, recorded)
        assertTrue(observedLevels!!.contentEquals(intArrayOf(1, 4)))
    }

    @Test
    fun `a trail size restart policy should restart when propagated facts deepen the trail`() {
        var restartRequested = false
        val restart = object : SearchRestartPolicy {
            override fun recordConflict(lbd: Int, trailSize: Int) {
                restartRequested = trailSize > 2
            }

            override fun shouldRestart(decisionsThisRun: Long): Boolean = restartRequested

            override fun onRestart() {
                restartRequested = false
            }
        }
        var restarts = 0
        val publisher = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision !is SearchDecision.Bool || Lit.variable(decision.literal) != 0) {
                    return ComponentResult.Consistent
                }
                val published = context.publish(Lit.make(2, true))
                if (published !is ComponentResult.Consistent) return published
                return context.publish(SearchDecision.IntAtMost(7, 4))
            }

            override fun onRestart(context: SearchContext) {
                restarts++
            }
        }
        val session = SearchSession(listOf(publisher))
        val run = session.openRun(
            numBoolVars = 3,
            params = SearchSolveParams(restart = restart),
            nodePolicy = backjumpOnceAtLevelTwo(conflictLbd = 3, levels = intArrayOf(1)),
        )

        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertTrue(restarts > 0)
    }

    private fun backjumpOnceAtLevelTwo(
        conflictLbd: Int,
        levels: IntArray,
        onApply: (SearchSession) -> Unit = {},
    ): SearchNodePolicy {
        var pending = true
        return object : SearchNodePolicy {
            override fun beforeBranch(context: SearchContext): SearchNodeDisposition = if (
                pending && context.decisionLevel == 2
            ) {
                SearchNodeDisposition.Backjump(object : SearchLearnedConflict {
                    override val decisionLevel: Int = 1
                    override val asserting: Boolean = true
                    override val lbd: Int = conflictLbd
                    override val guardLiterals: IntArray = intArrayOf(0)
                    override val decisionLevels: IntArray = levels

                    override fun apply(session: SearchSession): SearchLearnedConflictResult {
                        onApply(session)
                        pending = false
                        return SearchLearnedConflictResult.Resume
                    }
                })
            } else {
                SearchNodeDisposition.Expand
            }
        }
    }

    @Test
    fun `a sole component's publications should reach a fixpoint`() {
        val session = SearchSession(listOf(ExplainingPublisher(explains = false)))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))

        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `shared analysis should resolve through a literal its publisher explains`() {
        val session = SearchSession(listOf(ExplainingPublisher(explains = true)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))

        val resolution = session.explainedConflict(SearchExplanation(intArrayOf(5, 7, 1)))

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(1, backjump.conflict.decisionLevel)
    }

    @Test
    fun `shared analysis should stay chronological when no publisher explains the literal`() {
        val session = SearchSession(listOf(ExplainingPublisher(explains = false)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))

        val resolution = session.explainedConflict(SearchExplanation(intArrayOf(5, 7, 1)))

        assertEquals(SearchConflictResolution.Chronological, resolution)
        assertEquals(1, session.learnedClauseCount)
    }

    private class ExplainingPublisher(private val explains: Boolean) : SearchComponent {
        override fun propagate(context: SearchContext): ComponentResult {
            if (context.boolValue(1) != true) return ComponentResult.Consistent
            if (context.boolValue(2) == null) return context.publish(4)
            if (context.boolValue(3) == null) return context.publish(6)
            return ComponentResult.Consistent
        }

        override fun reasonFor(literal: Int): SearchExplanation? =
            if (explains && literal == 6) SearchExplanation(intArrayOf(6, 5)) else null
    }

    private companion object {
        const val DRAIN_LIMIT = 8
    }

    @Test
    fun `addLemma should immediately propagate units and survive learned clause database reductions`() {
        val registry = SearchAtomRegistry(sourceBooleanCount = 2)
        val session = SearchSession(
            emptyList(),
            learnedDb = SearchLearnedDbParams(maxClauses = 0, glueLbd = 0),
            atoms = registry,
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(Lit.make(0, true), Lit.make(1, true)))),
        )
        session.learn(SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(1, true))))
        assertIs<ComponentResult.Consistent>(session.restart())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `addLemma added while satisfied above a false watch should still propagate after backtracking`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(sourceBooleanCount = 3))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

        // At level 3: literal 0 is false at level 1, literal 1 is true at level 3.
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(Lit.make(0, true), Lit.make(1, true)))),
        )

        session.popTo(2)
        assertNull(session.boolValue(1))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `addLemma during leaf check should trigger branching over new dynamic atoms`() {
        data class Tag(val name: String) : SearchTheoryDecision
        var splitAtom: SearchTheoryAtom? = null
        val component = leafCheck { context ->
            val existing = splitAtom
            if (existing == null) {
                val created = assertNotNull(context.registerAtom(Tag("a"), Tag("not a")))
                val second = assertNotNull(context.registerAtom(Tag("b"), Tag("not b")))
                splitAtom = created
                // Require a or b, and forbid a so only b holds.
                assertIs<ComponentResult.Consistent>(
                    context.addLemma(
                        SearchExplanation(intArrayOf(created.positive.literal, second.positive.literal)),
                    ),
                )
                assertIs<ComponentResult.Consistent>(
                    context.addLemma(SearchExplanation(intArrayOf(created.negative.literal))),
                )
                return@leafCheck ComponentCheck.Feasible
            }
            val aVal = context.boolValue(existing.positive.literal ushr 1)
            if (aVal == false) ComponentCheck.Feasible else ComponentCheck.Infeasible()
        }
        val registry = SearchAtomRegistry(sourceBooleanCount = 1)
        val session = SearchSession(listOf(component), atoms = registry)
        assertIs<ComponentResult.Consistent>(session.initialize())

        val result = session.solve(numBoolVars = 1)

        val satisfied = assertIs<SearchResult.Satisfied>(result)
        val created = assertNotNull(splitAtom)
        assertEquals(false, satisfied.model.valueOf(SearchBoolValue(created.positive.literal ushr 1)))
        assertEquals(true, satisfied.model.valueOf(SearchBoolValue((created.positive.literal ushr 1) + 1)))
    }

    @Test
    fun `addLemma during leaf check should refute an inconsistent dynamic split`() {
        var injected = false
        val component = leafCheck { context ->
            if (!injected) {
                injected = true
                val aux = assertNotNull(context.allocateBoolean())
                val pos = aux shl 1
                val neg = pos xor 1
                // Inject (aux) and (~aux) as two non-unit lemmas with literal 0 to force a contradiction.
                assertIs<ComponentResult.Consistent>(
                    context.addLemma(SearchExplanation(intArrayOf(Lit.make(0, false), pos))),
                )
                val second = context.addLemma(SearchExplanation(intArrayOf(Lit.make(0, false), neg)))
                if (second is ComponentResult.Conflict) return@leafCheck ComponentCheck.Infeasible(second.explanation)
                val third = context.addLemma(SearchExplanation(intArrayOf(Lit.make(0, true))))
                if (third is ComponentResult.Conflict) return@leafCheck ComponentCheck.Infeasible(third.explanation)
                return@leafCheck ComponentCheck.Feasible
            }
            ComponentCheck.Feasible
        }
        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(sourceBooleanCount = 1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<SearchResult.Exhausted>(session.solve(numBoolVars = 1))
    }

    @Test
    fun `repeating an already satisfied lemma during leaf check should produce a model`() {
        var checks = 0
        val component = leafCheck { context ->
            checks++
            if (checks > 4) return@leafCheck ComponentCheck.Indeterminate
            val result = context.addLemma(SearchExplanation(intArrayOf(Lit.make(0, true))))
            if (result is ComponentResult.Conflict) ComponentCheck.Infeasible(result.explanation)
            else ComponentCheck.Feasible
        }
        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(sourceBooleanCount = 1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        val satisfied = assertIs<SearchResult.Satisfied>(session.solve(numBoolVars = 1))
        assertEquals(true, satisfied.model.valueOf(SearchBoolValue(0)))
        assertTrue(checks <= 2)
    }

    @Test
    fun `permanent lemma added during a repair binding should survive ending the binding`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(sourceBooleanCount = 2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        session.beginBindingScope()
        val aux = assertNotNull(session.allocateBoolean())
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(aux, true)))),
        )
        session.popTo(0)
        session.endBindingScope()

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(aux))
    }

    @Test
    fun `shared analysis should resolve a multi step chain to the first unique implication point`() {
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))),
                Clause(intArrayOf(Lit.make(2, false), Lit.make(4, true))),
            ),
        )
        val session = SearchSession(listOf(clauses))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
        assertEquals(true, session.boolValue(4))

        val resolution = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(0, false))),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(1, backjump.conflict.decisionLevel)
        assertEquals(setOf(Lit.make(2, false), Lit.make(0, false)), backjump.conflict.guardLiterals.toSet())
        assertEquals(2, backjump.conflict.lbd)
        assertEquals(listOf(1, 2), backjump.conflict.decisionLevels.toList())
    }

    @Test
    fun `shared analysis should drop binding facts and refute a conflict below the binding level`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        session.beginBindingScope()
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

        val backjump = assertIs<SearchConflictResolution.Backjump>(
            session.explainedConflict(SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(1, false)))),
        )
        assertEquals(0, backjump.conflict.decisionLevel)
        assertEquals(listOf(Lit.make(1, false)), backjump.conflict.guardLiterals.toList())

        val exhausted = session.explainedConflict(SearchExplanation(intArrayOf(Lit.make(0, false))))
        assertEquals(SearchConflictResolution.Exhausted, exhausted)
    }
}
