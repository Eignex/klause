package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solver.pipeline.bindOpenTheoryWork
import com.eignex.klause.solver.result.OpenTheoryWorkSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SearchSessionTest {

    @Test
    fun `an interrupted publication should resume at its first unfinished peer`() {
        var blocked = true
        var accepted = 0
        var attempts = 0
        val publisher = object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult = context.publish(0)
        }
        val first = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                assertEquals(SearchDecision.Bool(0), decision)
                accepted++
                return ComponentResult.Consistent
            }
        }
        val last = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                assertEquals(SearchDecision.Bool(0), decision)
                attempts++
                return if (blocked) ComponentResult.Indeterminate else ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(publisher, first, last))
        assertIs<ComponentResult.Indeterminate>(session.initialize())

        blocked = false
        val result = session.propagate()

        assertIs<ComponentResult.Consistent>(result)
        assertEquals(1, accepted)
        assertEquals(2, attempts)
        assertEquals(true, session.boolValue(0))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `retraction should discard an interrupted publication from the abandoned level`() {
        var attempts = 0
        val publisher = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision == SearchDecision.Bool(0)) context.publish(2) else ComponentResult.Consistent
        }
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision != SearchDecision.Bool(2)) return ComponentResult.Consistent
                attempts++
                return ComponentResult.Indeterminate
            }
        }
        val session = SearchSession(listOf(publisher, peer))
        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(0)))

        session.popTo(0)
        val result = session.propagate()

        assertIs<ComponentResult.Consistent>(result)
        assertEquals(1, attempts)
        assertEquals(null, session.boolValue(1))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `open work should count each committed public decision kind`() {
        val decisions = listOf(
            SearchDecision.Bool(0) to Triple(1L, 0L, 0L),
            SearchDecision.IntAtMost(0, 1) to Triple(0L, 1L, 0L),
            SearchDecision.IntAtLeast(0, 0) to Triple(0L, 1L, 0L),
            SearchDecision.IntEqual(0, 0) to Triple(0L, 1L, 0L),
            SearchDecision.Theory(object : SearchTheoryDecision {}) to Triple(0L, 0L, 1L),
        )

        for ((decision, expected) in decisions) {
            val work = OpenTheoryWorkSink()
            val brancher = object : SearchBrancher {
                override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                    if (context.decisionLevel == 0) listOf(decision) else null
            }
            val component = object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
            }
            val session = SearchComponentSet(listOf(component), listOf(brancher)).session()
            session.bindOpenTheoryWork(work)

            assertIs<SearchResult.Satisfied>(session.solve(numBoolVars = 0))
            val stats = work.snapshot()
            assertEquals(expected, Triple(stats.openBoolDecisions, stats.openIntDecisions, stats.openTheoryDecisions))
            assertEquals(1L, stats.openWork)
        }
    }

    @Test
    fun `a refused sibling after fixed work exhaustion should be indeterminate`() {
        val work = OpenTheoryWorkSink(limit = 1)
        val session = SearchSession(
            listOf(object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Infeasible()
            }),
        )
        session.bindOpenTheoryWork(work)

        val result = session.solve(numBoolVars = 1)

        assertIs<SearchResult.Indeterminate>(result)
        assertEquals(true, work.exhausted)
        assertEquals(1L, work.snapshot().openBoolDecisions)
        assertEquals(0L, work.snapshot().openTheoryChecks)
        assertEquals(1L, work.snapshot().openWork)
    }

    @Test
    fun `shared session should retract every component to the same decision level`() {
        val first = RecordingComponent()
        val second = RecordingComponent()
        val session = SearchSession(listOf(first, second))

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(4)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(7)))
        session.popTo(1)

        assertEquals(1, session.decisionLevel)
        assertEquals(listOf(1), first.retractions)
        assertEquals(listOf(1), second.retractions)
    }

    @Test
    fun `complete check should clear a resolver from an earlier conflict`() {
        val resolver = object : SearchConflictResolver {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                ComponentResult.Conflict()

            override fun resolveConflict(context: SearchContext): SearchConflictResolution =
                SearchConflictResolution.Chronological
        }
        val session = SearchSession(listOf(resolver))

        assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(0)))
        assertTrue(session.hasNativeConflictResolver)
        session.popTo(0)
        assertIs<ComponentCheck.Feasible>(session.check())

        assertEquals(false, session.hasNativeConflictResolver)
    }

    @Test
    fun `component implication should reach peers and retract with its decision level`() {
        var observed: Boolean? = null
        val source = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                context.imply(2, SearchExplanation(intArrayOf(decision.let { (it as SearchDecision.Bool).literal })))
        }
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if ((decision as SearchDecision.Bool).literal == 2) observed = context.boolValue(1)
                return ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(source, peer))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertEquals(true, observed)
        session.popTo(0)

        assertEquals(null, session.boolValue(1))
    }

    @Test
    fun `component integer bounds should be shared semantically and retract with the trail`() {
        var observed: Long? = null
        val source = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                context.publish(SearchDecision.IntAtMost(7, 4))
        }
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision is SearchDecision.IntAtMost) observed = context.intUpperBound(7)
                return ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(source, peer))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        assertEquals(4L, observed)
        assertEquals(4L, session.intUpperBound(7))
        session.popTo(0)
        assertEquals(null, session.intUpperBound(7))
    }

    @Test
    fun `native component import should reach peers without reasserting the source`() {
        var sourceAssertions = 0
        var peerAssertions = 0
        val source = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                sourceAssertions++
                return ComponentResult.Consistent
            }
        }
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                peerAssertions++
                return ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(source, peer))

        assertIs<ComponentResult.Consistent>(session.publishFrom(source, SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(0, sourceAssertions)
        assertEquals(1, peerAssertions)
    }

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
    fun `Boolean driver should backtrack a component-refuted clause-consistent leaf`() {
        val refuter = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck = if (context.boolValue(0) == false) {
                ComponentCheck.Infeasible()
            } else {
                ComponentCheck.Feasible
            }
        }
        val session = SearchSession(listOf(ClauseSearchComponent(listOf(Clause(intArrayOf(0, 2)))), refuter))

        assertIs<ComponentResult.Consistent>(session.initialize())
        val result = session.solveBoolean(2)

        assertIs<BooleanSearchResult.Satisfied>(result)
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `Boolean driver should retain a sound leaf explanation as a learned clause`() {
        val session = SearchSession(
            listOf(object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck = if (context.boolValue(0) == false) {
                    ComponentCheck.Infeasible(SearchExplanation(intArrayOf(0)))
                } else {
                    ComponentCheck.Feasible
                }
            }),
        )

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
    fun `generic driver should backtrack component branches through the shared trail`() {
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (context.intLowerBound(0) == null) {
                    listOf(SearchDecision.IntEqual(0, 0), SearchDecision.IntEqual(0, 1))
                } else {
                    null
                }
        }
        val refuter = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck = if (context.intLowerBound(0) == 0L) {
                ComponentCheck.Infeasible()
            } else {
                ComponentCheck.Feasible
            }
        }
        val session = SearchSession(listOf(brancher, refuter))

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<SearchResult.Satisfied>(session.solve(0))

        assertEquals(1L, session.intLowerBound(0))
    }

    @Test
    fun `generic driver should dispatch a typed theory branch through the shared trail`() {
        data class Choose(val symbol: String) : SearchTheoryDecision
        var chosen: String? = null
        val brancher = object : SearchBrancher {
            private var asserted = false

            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (asserted) null else listOf(SearchDecision.Theory(Choose("array-a")))

            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                chosen = (decision as? SearchDecision.Theory)?.decision.let { it as? Choose }?.symbol
                asserted = chosen != null
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                if (decisionLevel == 0) {
                    asserted = false
                    chosen = null
                }
            }
        }
        val session = SearchSession(listOf(brancher))

        assertIs<SearchResult.Satisfied>(session.solve(0))

        assertEquals("array-a", chosen)
        assertEquals(1, session.decisionLevel)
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

        assertEquals(1, restarts)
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
    fun `restart should retract shared state before notifying components`() {
        var restartedAt = -1
        val component = object : SearchComponent {
            override fun onRestart(context: SearchContext) {
                restartedAt = context.decisionLevel
            }
        }
        val session = SearchSession(listOf(component))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        session.restart()

        assertEquals(0, restartedAt)
        assertEquals(null, session.boolValue(0))
    }

    @Test
    fun `generic driver should restart at a decision boundary and retain learned clauses`() {
        var restarts = 0
        val refuter = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck = when (context.boolValue(0)) {
                false -> ComponentCheck.Infeasible(SearchExplanation(intArrayOf(0)))
                true -> ComponentCheck.Feasible
                null -> ComponentCheck.Indeterminate
            }

            override fun onRestart(context: SearchContext) {
                restarts++
            }
        }
        val session = SearchSession(listOf(refuter))

        val result = session.solve(
            1,
            SearchSolveParams(maxDecisions = 3, restart = SearchRestart.Every(1)),
        )

        assertIs<SearchResult.Satisfied>(result)
        assertEquals(1, restarts)
        assertEquals(1L, session.learnedClauseStats().restarts)
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `a brancher that sees the deadline should stop the run before its branch is committed`() {
        var fired = false
        var asserted = 0
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? {
                fired = true
                context.requestCancellationPoll()
                return listOf(SearchDecision.IntEqual(0, 0))
            }
        }
        val component = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                asserted++
                return ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(brancher, component), cancellation = ExecutionControl { fired })

        val event = session.openRun(numBoolVars = 0).next()

        assertIs<SearchRunEvent.Indeterminate>(event)
        assertEquals(0, asserted)
    }

    @Test
    fun `rejected alternatives should not spend the committed decision allowance`() {
        val rejected = object : SearchTheoryDecision {}
        val accepted = object : SearchTheoryDecision {}
        val work = OpenTheoryWorkSink()
        val component = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if ((decision as SearchDecision.Theory).decision === rejected) {
                    ComponentResult.Conflict()
                } else {
                    ComponentResult.Consistent
                }
        }
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? = if (context.decisionLevel == 0) {
                listOf(SearchDecision.Theory(rejected), SearchDecision.Theory(accepted))
            } else {
                null
            }
        }
        val session = SearchComponentSet(listOf(component), listOf(brancher)).session()
        session.bindOpenTheoryWork(work)

        val result = session.solve(numBoolVars = 0, SearchSolveParams(maxDecisions = 1))

        assertIs<SearchResult.Satisfied>(result)
        assertEquals(1L, work.snapshot().openTheoryDecisions)
    }

    @Test
    fun `model policy should continue through a non-reportable model`() {
        var seen = 0
        val session = SearchSession(emptyList())
        val run = session.openRun(
            numBoolVars = 1,
            modelPolicy = object : SearchModelPolicy {
                override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition =
                    if (++seen == 1) SearchModelDisposition.Continue else SearchModelDisposition.Surface
            },
        )

        val result = assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(2, seen)
        assertEquals(true, result.model.valueOf(SearchBoolValue(0)))
    }

    @Test
    fun `a skipped model should stop the run once the deadline has passed`() {
        var skipped = 0
        val session = SearchSession(emptyList(), cancellation = ExecutionControl { skipped > 0 })
        val run = session.openRun(
            numBoolVars = 10,
            modelPolicy = object : SearchModelPolicy {
                override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition {
                    skipped++
                    return SearchModelDisposition.Skip
                }
            },
        )

        assertIs<SearchRunEvent.Indeterminate>(run.next())
        assertEquals(1, skipped)
    }

    @Test
    fun `a skipped root model should be exhausted after a cancellation pause`() {
        var cancelled = false
        var checked = 0
        val session = SearchSession(emptyList(), cancellation = ExecutionControl { cancelled })
        val run = session.openRun(
            numBoolVars = 0,
            modelPolicy = object : SearchModelPolicy {
                override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition {
                    checked++
                    cancelled = true
                    return SearchModelDisposition.Skip
                }
            },
            lifecycle = object : SearchRunLifecycle {
                override fun onCancellation(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Pause
            },
        )
        assertIs<SearchRunEvent.Paused>(run.next())

        cancelled = false
        val result = run.next()

        assertIs<SearchRunEvent.Exhausted>(result)
        assertEquals(1, checked)
    }

    @Test
    fun `a skipped model should resume at its sibling after a cancellation pause`() {
        var cancelled = false
        var checked = 0
        val session = SearchSession(emptyList(), cancellation = ExecutionControl { cancelled })
        val run = session.openRun(
            numBoolVars = 1,
            modelPolicy = object : SearchModelPolicy {
                override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition {
                    checked++
                    if (checked > 1) return SearchModelDisposition.Surface
                    cancelled = true
                    return SearchModelDisposition.Skip
                }
            },
            lifecycle = object : SearchRunLifecycle {
                override fun onCancellation(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Pause
            },
        )
        assertIs<SearchRunEvent.Paused>(run.next())

        cancelled = false
        val result = assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(true, result.model.valueOf(SearchBoolValue(0)))
        assertEquals(2, checked)
    }

    @Test
    fun `node policy should prune through the shared frame stack`() {
        var calls = 0
        val session = SearchSession(emptyList())
        val run = session.openRun(
            numBoolVars = 1,
            nodePolicy = object : SearchNodePolicy {
                override fun beforeBranch(context: SearchContext): SearchNodeDisposition =
                    if (++calls >= 2) SearchNodeDisposition.Prune else SearchNodeDisposition.Expand
            },
        )

        assertIs<SearchRunEvent.Exhausted>(run.next())
        assertEquals(3, calls)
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
        assertEquals(1L, session.learnedClauseStats().assertingConflicts)
        assertEquals(0L, session.learnedClauseStats().nonAssertingConflicts)
    }

    @Test
    fun `shared analysis should stay chronological when no publisher explains the literal`() {
        val session = SearchSession(listOf(ExplainingPublisher(explains = false)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))

        val resolution = session.explainedConflict(SearchExplanation(intArrayOf(5, 7, 1)))

        assertEquals(SearchConflictResolution.Chronological, resolution)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(0L, session.learnedClauseStats().assertingConflicts)
        assertEquals(1L, session.learnedClauseStats().nonAssertingConflicts)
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

    private class RecordingComponent : SearchComponent {
        val retractions = ArrayList<Int>()

        override fun retract(decisionLevel: Int) {
            retractions.add(decisionLevel)
        }
    }

    @Test
    fun `pausing between failed siblings should retain the untried alternative`() {
        val attempted = ArrayList<Long>()
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (context.intLowerBound(0) == null) {
                    listOf(SearchDecision.IntEqual(0, 0), SearchDecision.IntEqual(0, 1))
                } else {
                    null
                }
        }
        val refuter = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                val value = (decision as SearchDecision.IntEqual).value
                attempted += value
                return if (value == 0L) ComponentResult.Conflict() else ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(brancher, refuter))
        val run = session.openRun(numBoolVars = 0)
        run.pauseBeforeDecision = { attempted.size == 1 }
        session.initialize()

        assertIs<SearchRunEvent.Paused>(run.next())
        assertEquals(listOf(0L), attempted)
        run.pauseBeforeDecision = { false }

        assertIs<SearchRunEvent.Satisfied>(run.next())
        assertEquals(listOf(0L, 1L), attempted)
    }

    @Test
    fun `a spent slice after the last rejected leaf should not replay the exhausted root`() {
        var checked = false
        val component = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck {
                checked = true
                return ComponentCheck.Infeasible()
            }
        }
        val session = SearchSession(listOf(component), cancellation = ExecutionControl { checked })
        val run = session.openRun(numBoolVars = 0)
        session.initialize()

        assertIs<SearchRunEvent.Exhausted>(run.next())
    }

    @Test
    fun `reset should discard a pending decision from a paused traversal`() {
        val session = SearchSession(emptyList())
        val run = session.openRun(numBoolVars = 1)
        run.pauseBeforeDecision = { true }
        session.initialize()
        assertIs<SearchRunEvent.Paused>(run.next())

        session.popTo(0)
        run.reset()
        run.pauseBeforeDecision = { false }

        assertIs<SearchRunEvent.Satisfied>(run.next())
    }

    @Test
    fun `propagate should drain learned clauses and earlier components before running later ones`() {
        val earlier = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult = if (
                context.boolValue(0) == true && context.boolValue(1) == null
            ) {
                context.imply(Lit.make(1, true), SearchExplanation(intArrayOf(Lit.make(0, false))))
            } else {
                ComponentResult.Consistent
            }
        }
        val middle = object : SearchComponent {
            var sawOne = false
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision == SearchDecision.Bool(Lit.make(1, true))) sawOne = true
                return ComponentResult.Consistent
            }

            override fun propagate(context: SearchContext): ComponentResult =
                if (sawOne) ComponentResult.Conflict() else ComponentResult.Consistent
        }
        val later = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult = if (context.boolValue(0) == true) {
                ComponentResult.Indeterminate
            } else {
                ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(earlier, middle, later))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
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
        val component = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck {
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
                    return ComponentCheck.Feasible
                }
                val aVal = context.boolValue(existing.positive.literal ushr 1)
                return if (aVal == false) ComponentCheck.Feasible else ComponentCheck.Infeasible()
            }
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
        val component = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck {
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
                    if (second is ComponentResult.Conflict) return ComponentCheck.Infeasible(second.explanation)
                    val third = context.addLemma(SearchExplanation(intArrayOf(Lit.make(0, true))))
                    if (third is ComponentResult.Conflict) return ComponentCheck.Infeasible(third.explanation)
                    return ComponentCheck.Feasible
                }
                return ComponentCheck.Feasible
            }
        }
        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(sourceBooleanCount = 1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<SearchResult.Exhausted>(session.solve(numBoolVars = 1))
    }

    @Test
    fun `repeating an already satisfied lemma during leaf check should produce a model`() {
        var checks = 0
        val component = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck {
                checks++
                if (checks > 4) return ComponentCheck.Indeterminate
                val result = context.addLemma(SearchExplanation(intArrayOf(Lit.make(0, true))))
                return if (result is ComponentResult.Conflict) {
                    ComponentCheck.Infeasible(result.explanation)
                } else {
                    ComponentCheck.Feasible
                }
            }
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
}
