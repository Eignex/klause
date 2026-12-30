package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.open.bindOpenTheoryWork
import com.eignex.klause.stats.OpenTheoryWorkSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SearchSessionTest {
    @Test
    fun `a watch registered after publication should receive the queued assertion across a pause`() {
        val received = mutableListOf<SearchDecision>()
        val peer = onAssertion { decision, _ ->
            received.add(decision)
            if (received.size == 1) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        val session = SearchSession(listOf(peer))
        val watches = session.indexBooleanWatches(
            BooleanWatch(peer) { literal, context -> peer.assert(SearchDecision.Bool(literal), context) },
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        session.publish(0)
        session.publish(131)
        session.publish(132)
        session.publish(135)

        watches.set(65)
        assertIs<ComponentResult.Indeterminate>(session.propagate())
        watches.set(67)
        assertIs<ComponentResult.Consistent>(session.propagate())

        val expected = listOf<SearchDecision>(
            SearchDecision.Bool(131), SearchDecision.Bool(131), SearchDecision.Bool(135),
        )
        assertEquals(expected, received)
    }

    @Test
    fun `an interrupted publication should resume at its first unfinished peer`() {
        var blocked = true
        var accepted = 0
        var attempts = 0
        val publisher = object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult = context.publish(0)
        }
        val first = onAssertion { decision, _ ->
            assertEquals(SearchDecision.Bool(0), decision)
            accepted++
            ComponentResult.Consistent
        }
        val last = onAssertion { decision, _ ->
            assertEquals(SearchDecision.Bool(0), decision)
            attempts++
            if (blocked) ComponentResult.Indeterminate else ComponentResult.Consistent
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
    fun `interrupted delivery should survive queue growth and re-queued ranges across waves`() {
        var blocked = true
        val firstReceived = mutableListOf<SearchDecision>()
        val secondReceived = mutableListOf<SearchDecision>()
        val first = onAssertion { decision, context ->
            firstReceived.add(decision)
            if (decision == SearchDecision.Bool(2)) {
                repeat(10) { offset ->
                    context.publish(SearchDecision.IntAtLeast(variable = offset, lower = offset.toLong()))
                }
            }
            ComponentResult.Consistent
        }
        val second = onAssertion { decision, _ ->
            secondReceived.add(decision)
            if (blocked && decision == SearchDecision.Bool(2)) {
                ComponentResult.Indeterminate
            } else {
                ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(first, second))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.publish(0))
        assertIs<ComponentResult.Consistent>(session.publish(2))
        assertIs<ComponentResult.Consistent>(session.publish(4))
        assertIs<ComponentResult.Indeterminate>(session.propagate())

        blocked = false
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.publish(6))
        assertIs<ComponentResult.Consistent>(session.publish(8))
        assertIs<ComponentResult.Consistent>(session.propagate())

        val expectedFirst = listOf<SearchDecision>(
            SearchDecision.Bool(0),
            SearchDecision.Bool(2),
            SearchDecision.Bool(4),
            SearchDecision.Bool(6),
            SearchDecision.Bool(8),
        )
        val expectedSecond = listOf<SearchDecision>(
            SearchDecision.Bool(0),
            SearchDecision.Bool(2),
            SearchDecision.Bool(2),
            SearchDecision.Bool(4),
        ) + List<SearchDecision>(10) { offset ->
            SearchDecision.IntAtLeast(variable = offset, lower = offset.toLong())
        } + listOf<SearchDecision>(
            SearchDecision.Bool(6),
            SearchDecision.Bool(8),
        )
        assertEquals(expectedFirst, firstReceived)
        assertEquals(expectedSecond, secondReceived)
    }

    @Test
    fun `retraction should discard an interrupted publication from the abandoned level`() {
        var attempts = 0
        val publisher = onAssertion { decision, context ->
            if (decision == SearchDecision.Bool(0)) context.publish(2) else ComponentResult.Consistent
        }
        val peer = onAssertion { decision, _ ->
            if (decision != SearchDecision.Bool(2)) return@onAssertion ComponentResult.Consistent
            attempts++
            ComponentResult.Indeterminate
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
            val brancher = branchWith { context -> if (context.decisionLevel == 0) listOf(decision) else null }
            val component = leafCheck { ComponentCheck.Feasible }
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
        val session = SearchSession(listOf(leafCheck { ComponentCheck.Infeasible() }))
        session.bindOpenTheoryWork(work)

        val result = session.solve(numBoolVars = 1)

        assertIs<SearchResult.Indeterminate>(result)
        assertEquals(true, work.exhausted)
        assertEquals(0L, work.snapshot().openTheoryChecks)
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
        val source = onAssertion { decision, context ->
            context.imply(2, SearchExplanation(intArrayOf(decision.let { (it as SearchDecision.Bool).literal })))
        }
        val peer = onAssertion { decision, context ->
            if ((decision as SearchDecision.Bool).literal == 2) observed = context.boolValue(1)
            ComponentResult.Consistent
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
        val source = onAssertion { _, context -> context.publish(SearchDecision.IntAtMost(7, 4)) }
        val peer = onAssertion { decision, context ->
            if (decision is SearchDecision.IntAtMost) observed = context.intUpperBound(7)
            ComponentResult.Consistent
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
        val source = onAssertion { _, _ ->
            sourceAssertions++
            ComponentResult.Consistent
        }
        val peer = onAssertion { _, _ ->
            peerAssertions++
            ComponentResult.Consistent
        }
        val session = SearchSession(listOf(source, peer))

        assertIs<ComponentResult.Consistent>(session.publishFrom(source, SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(0, sourceAssertions)
        assertEquals(1, peerAssertions)
    }

    @Test
    fun `Boolean driver should backtrack a component-refuted clause-consistent leaf`() {
        val refuter = leafCheck { context ->
            if (context.boolValue(0) == false) ComponentCheck.Infeasible() else ComponentCheck.Feasible
        }
        val session = SearchSession(listOf(ClauseSearchComponent(listOf(Clause(intArrayOf(0, 2)))), refuter))

        assertIs<ComponentResult.Consistent>(session.initialize())
        val result = session.solveBoolean(2)

        assertIs<BooleanSearchResult.Satisfied>(result)
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `generic driver should backtrack component branches through the shared trail`() {
        val brancher = branchWith { context ->
            if (context.intLowerBound(0) == null) listOf(SearchDecision.IntEqual(0, 0), SearchDecision.IntEqual(0, 1))
            else null
        }
        val refuter = leafCheck { context ->
            if (context.intLowerBound(0) == 0L) ComponentCheck.Infeasible() else ComponentCheck.Feasible
        }
        val session = SearchSession(listOf(brancher, refuter))

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<SearchResult.Satisfied>(session.solve(0))

        assertEquals(1L, session.intLowerBound(0))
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
        assertTrue(restarts > 0)
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `a brancher that sees the deadline should stop the run before its branch is committed`() {
        var fired = false
        var asserted = 0
        val brancher = branchWith { context ->
            fired = true
            context.requestCancellationPoll()
            listOf(SearchDecision.IntEqual(0, 0))
        }
        val component = onAssertion { _, _ ->
            asserted++
            ComponentResult.Consistent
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
        val component = onAssertion { decision, _ ->
            if ((decision as SearchDecision.Theory).decision === rejected) ComponentResult.Conflict()
            else ComponentResult.Consistent
        }
        val brancher = branchWith { context ->
            if (context.decisionLevel == 0) listOf(SearchDecision.Theory(rejected), SearchDecision.Theory(accepted))
            else null
        }
        val session = SearchComponentSet(listOf(component), listOf(brancher)).session()

        val result = session.solve(numBoolVars = 0, SearchSolveParams(maxDecisions = 1))

        assertIs<SearchResult.Satisfied>(result)
    }

    @Test
    fun `model policy should continue through a non-reportable model`() {
        var seen = 0
        val session = SearchSession(emptyList())
        val run = session.openRun(
            numBoolVars = 1,
            modelPolicy = decideModels {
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
            modelPolicy = decideModels {
                skipped++
                SearchModelDisposition.Skip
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
            modelPolicy = decideModels {
                checked++
                cancelled = true
                SearchModelDisposition.Skip
            },
            lifecycle = pauseOnCancellation,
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
            modelPolicy = decideModels {
                checked++
                if (checked > 1) return@decideModels SearchModelDisposition.Surface
                cancelled = true
                SearchModelDisposition.Skip
            },
            lifecycle = pauseOnCancellation,
        )
        assertIs<SearchRunEvent.Paused>(run.next())

        cancelled = false
        val result = assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(true, result.model.valueOf(SearchBoolValue(0)))
        assertEquals(2, checked)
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
        val brancher = branchWith { context ->
            if (context.intLowerBound(0) == null) listOf(SearchDecision.IntEqual(0, 0), SearchDecision.IntEqual(0, 1))
            else null
        }
        val refuter = onAssertion { decision, _ ->
            val value = (decision as SearchDecision.IntEqual).value
            attempted += value
            if (value == 0L) ComponentResult.Conflict() else ComponentResult.Consistent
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
        val component = leafCheck {
            checked = true
            ComponentCheck.Infeasible()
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
    fun `work owed after a retraction should hold at the level returned to`() {
        val owing = object : SearchComponent {
            var owed: SearchContext? = null
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (context.decisionLevel == 2 && context.boolValue(3) == null) owed = context
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                owed?.requestPropagation()
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (owed == null || context.boolValue(1) != null) return ComponentResult.Consistent
                owed = null
                return context.publish(Lit.make(3, true))
            }
        }
        val session = SearchSession(listOf(owing))
        session.push(SearchDecision.Bool(Lit.make(0, true)))
        session.push(SearchDecision.Bool(Lit.make(1, true)))

        session.popTo(1)
        session.push(SearchDecision.Bool(Lit.make(2, true)))
        session.popTo(1)

        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `a decision that owed work already made true should still open a level`() {
        val owing = object : SearchComponent {
            var owed: SearchContext? = null
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (context.decisionLevel == 2) owed = context
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                owed?.requestPropagation()
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (owed == null || context.decisionLevel == 2) return ComponentResult.Consistent
                owed = null
                return context.publish(Lit.make(2, true))
            }
        }
        val session = SearchSession(listOf(owing))
        session.push(SearchDecision.Bool(Lit.make(0, true)))
        session.push(SearchDecision.Bool(Lit.make(1, true)))
        session.popTo(1)

        val result = session.push(SearchDecision.Bool(Lit.make(2, true)))

        assertIs<ComponentResult.Consistent>(result)
        assertEquals(2, session.decisionLevel)
    }

    @Test
    fun `a conflict in owed work should refute every decision until the next retraction`() {
        val owing = object : SearchComponent {
            var owed: SearchContext? = null
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (context.decisionLevel == 2) owed = context
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                owed?.requestPropagation()
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (owed == null || context.decisionLevel == 2) return ComponentResult.Consistent
                owed = null
                return ComponentResult.Conflict()
            }
        }
        val session = SearchSession(listOf(owing))
        session.push(SearchDecision.Bool(Lit.make(0, true)))
        session.push(SearchDecision.Bool(Lit.make(1, true)))
        session.popTo(1)

        val first = session.push(SearchDecision.Bool(Lit.make(2, true)))
        val second = session.push(SearchDecision.Bool(Lit.make(2, false)))

        assertIs<ComponentResult.Conflict>(first)
        assertIs<ComponentResult.Conflict>(second)
    }

    @Test
    fun `root lemmas added before solve should hold across backtracking`() {
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, false))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            ),
        )
        val session = SearchSession(listOf(clauses))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(Lit.make(2, true)))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(Lit.make(0, false)))))

        val result = session.solve(numBoolVars = 3)

        assertIs<SearchResult.Exhausted>(result)
    }

    @Test
    fun `a satisfiable root lemma added before solve should remain enforced after backtracking`() {
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, false))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(0, false))),
            ),
        )
        val session = SearchSession(listOf(clauses))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(Lit.make(2, true)))))

        val result = assertIs<SearchResult.Satisfied>(session.solve(numBoolVars = 3))

        assertEquals(true, result.model.valueOf(SearchBoolValue(0)))
        assertEquals(true, result.model.valueOf(SearchBoolValue(1)))
        assertEquals(true, result.model.valueOf(SearchBoolValue(2)))
    }
}
