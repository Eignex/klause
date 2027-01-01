package com.eignex.klause.solver.search

import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SearchRunCancellationTest {
    @Test
    fun `a paused component check should resume before lifecycle or node work`() {
        var checks = 0
        var resumes = 0
        var nodes = 0
        val session = initializedSession(leafCheck {
            if (++checks < 3) ComponentCheck.Paused else ComponentCheck.Feasible
        })
        val run = session.openRun(0,
            lifecycle = object : SearchRunLifecycle {
                override fun onResume(context: SearchContext): SearchRunDisposition {
                    resumes++
                    return SearchRunDisposition.Continue
                }
            },
            nodePolicy = beforeBranch {
                nodes++
                SearchNodeDisposition.Expand
            })

        repeat(2) {
            assertIs<SearchRunEvent.Paused>(run.next())
            assertNull(session.executionControls.stopCause)
        }
        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(3, checks)
        assertEquals(1, resumes)
        assertEquals(1, nodes)
    }

    @Test
    fun `a resumed component decline should prevent exhaustion from proving infeasibility`() {
        var checks = 0
        val session = initializedSession(leafCheck {
            if (++checks == 1) ComponentCheck.Paused else ComponentCheck.Indeterminate
        })
        val run = session.openRun(0)

        assertIs<SearchRunEvent.Paused>(run.next())
        assertIs<SearchRunEvent.Indeterminate.Component>(run.next())

        assertEquals(SearchStopCause.RepresentationDecline, session.executionControls.stopCause)
    }

    @Test
    fun `a cancelled assertion should retry its unrefuted alternative after a pause`() {
        for (cancelAfterConflict in listOf(false, true)) {
            var cancelled = false
            var interrupted = false
            val assertions = ArrayList<SearchDecision>()
            val component = object : SearchComponent {
                override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                    assertions += decision
                    if (cancelAfterConflict && assertions.size == 1) return ComponentResult.Conflict()
                    if (!interrupted) {
                        interrupted = true
                        cancelled = true
                        return ComponentResult.Indeterminate
                    }
                    return ComponentResult.Consistent
                }
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
            }
            val session = initializedSession(component, cancellation = ExecutionControl { cancelled })
            val run = session.openRun(1, lifecycle = pauseOnCancellation)

            assertIs<SearchRunEvent.Paused>(run.next())
            assertEquals(0, session.decisionLevel)
            val pending = assertions.last()
            cancelled = false
            val result = run.next()

            assertIs<SearchRunEvent.Satisfied>(result)
            assertEquals(pending, assertions.last())
            assertEquals(if (cancelAfterConflict) 3 else 2, assertions.size)
        }
    }

    @Test
    fun `an alternative decided by interrupted owed work should still be searched after a pause`() {
        var cancelled = false
        val component = object : SearchComponent {
            var owed: SearchContext? = null
            var refuted: SearchDecision.Bool? = null
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (refuted != null) return ComponentResult.Consistent
                refuted = decision as SearchDecision.Bool
                owed = context
                return ComponentResult.Conflict()
            }

            override fun retract(decisionLevel: Int) {
                owed?.requestPropagation()
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (owed == null) return ComponentResult.Consistent
                owed = null
                context.publish(checkNotNull(refuted).literal xor 1)
                cancelled = true
                return ComponentResult.Indeterminate
            }
        }
        val session = initializedSession(component, cancellation = ExecutionControl { cancelled })
        val run = session.openRun(1, lifecycle = pauseOnCancellation)
        assertIs<SearchRunEvent.Paused>(run.next())

        cancelled = false

        assertIs<SearchRunEvent.Satisfied>(run.next())
    }

    @Test
    fun `a cancelled leaf check should retry before exhausting completed coverage`() {
        for (continuation in listOf(SearchModelContinuation.Chronological, SearchModelContinuation.BlockAtRoot)) {
            var cancelled = false
            var interrupted = false
            val checks = ArrayList<Boolean>()
            val cp = freeBooleans(1)
            val component = leafCheck { context ->
                checks += checkNotNull(context.boolValue(0))
                if (!interrupted) {
                    interrupted = true
                    cancelled = true
                    return@leafCheck ComponentCheck.Indeterminate
                }
                ComponentCheck.Feasible
            }
            val session = initializedSession(cp, component, cancellation = ExecutionControl { cancelled })
            val run = session.openRun(1, modelContinuation = continuation, lifecycle = pauseOnCancellation)

            assertIs<SearchRunEvent.Paused>(run.next())
            assertEquals(listOf(false), checks)
            cancelled = false

            assertEquals(false, assertIs<SearchRunEvent.Satisfied>(run.next()).model.valueOf(SearchBoolValue(0)))
            assertEquals(true, assertIs<SearchRunEvent.Satisfied>(run.next()).model.valueOf(SearchBoolValue(0)))
            assertEquals(SearchRunEvent.Exhausted, run.next())
            assertEquals(listOf(false, false, true), checks)
        }
    }

    @Test
    fun `a cancellation pause should preserve genuinely unresolved sibling coverage`() {
        for (continuation in listOf(SearchModelContinuation.Chronological, SearchModelContinuation.BlockAtRoot)) {
            for (unresolvedBeforePause in listOf(false, true)) {
                var cancelled = false
                var interrupted = false
                val cp = freeBooleans(1)
                val component = leafCheck { context ->
                    val value = checkNotNull(context.boolValue(0))
                    if (!interrupted && value == unresolvedBeforePause) {
                        interrupted = true
                        cancelled = true
                        return@leafCheck ComponentCheck.Indeterminate
                    }
                    if (value) ComponentCheck.Feasible else ComponentCheck.Indeterminate
                }
                val session = initializedSession(cp, component, cancellation = ExecutionControl { cancelled })
                val run = session.openRun(1, modelContinuation = continuation, lifecycle = pauseOnCancellation)

                assertIs<SearchRunEvent.Paused>(run.next())
                cancelled = false

                assertEquals(true, assertIs<SearchRunEvent.Satisfied>(run.next()).model.valueOf(SearchBoolValue(0)))
                assertEquals(SearchRunEvent.Indeterminate.Component, run.next())
            }
        }
    }

    @Test
    fun `cancelled model blocking should retain a completed model across slices`() {
        for (disposition in listOf(SearchModelDisposition.Surface, SearchModelDisposition.Continue)) {
            var cancelled = false
            val models = ArrayList<Boolean>()
            val cp = freeBooleans(1)
            LpPropagator(object : LpSearchPolicy {
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
            }).use { lp ->
                val session = initializedSession(cp, lp, cancellation = ExecutionControl { cancelled })
                val run = session.openRun(
                    1,
                    modelContinuation = SearchModelContinuation.BlockAtRoot,
                    modelPolicy = decideModels { model ->
                        models += checkNotNull(model.valueOf(SearchBoolValue(0)))
                        if (models.size == 1) cancelled = true
                        disposition
                    },
                    lifecycle = pauseOnCancellation,
                )

                val first = run.next()
                if (disposition == SearchModelDisposition.Surface) {
                    assertEquals(false, assertIs<SearchRunEvent.Satisfied>(first).model.valueOf(SearchBoolValue(0)))
                    assertIs<SearchRunEvent.Paused>(run.next())
                } else {
                    assertIs<SearchRunEvent.Paused>(first)
                }
                assertEquals(listOf(false), models)
                assertEquals(false, session.boolValue(0))
                assertEquals(1, session.decisionLevel)
                cancelled = false

                val resumed = run.next()
                if (disposition == SearchModelDisposition.Surface) {
                    assertEquals(true, assertIs<SearchRunEvent.Satisfied>(resumed).model.valueOf(SearchBoolValue(0)))
                    assertEquals(SearchRunEvent.Exhausted, run.next())
                } else {
                    assertEquals(SearchRunEvent.Exhausted, resumed)
                }
                assertEquals(listOf(false, true), models)
                assertNull(session.executionControls.stopCause)
            }
        }
    }

    @Test
    fun `a hard cancellation before model blocking should remain terminal after rearming`() {
        var cancelled = false
        val cp = freeBooleans(1)
        LpPropagator(object : LpSearchPolicy {
            override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
        }).use { lp ->
            val session = initializedSession(cp, lp, cancellation = ExecutionControl { cancelled })
            val run = session.openRun(1, modelContinuation = SearchModelContinuation.BlockAtRoot)
            assertIs<SearchRunEvent.Satisfied>(run.next())
            cancelled = true

            val result = run.next()

            assertEquals(SearchRunEvent.Indeterminate.Component, result)
            assertEquals(SearchStopCause.Cancelled, session.executionControls.stopCause)
            cancelled = false
            assertSame(result, run.next())
        }
    }

    @Test
    fun `a noncancelled model block decline should preserve incomplete coverage`() {
        val cp = freeBooleans(1)
        LpPropagator(object : LpSearchPolicy {
            override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
        }).use { lp ->
            val session = initializedSession(cp, lp)
            val run = session.openRun(1, modelContinuation = SearchModelContinuation.BlockAtRoot)
            assertIs<SearchRunEvent.Satisfied>(run.next())
            lp.close()

            val result = run.next()

            assertEquals(SearchRunEvent.Indeterminate.Component, result)
            assertSame(result, run.next())
        }
    }

    @Test
    fun `component stop snapshots should survive cached consumption after cancellation is rearmed`() {
        for (record in listOf(false, true)) {
            var interruptBlock = false
            var cancelled = false
            val cp = freeBooleans(1)
            LpPropagator(object : LpSearchPolicy {
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
                override fun propagate(context: SearchContext): ComponentResult {
                    if (!interruptBlock) return ComponentResult.Consistent
                    cancelled = true
                    return ComponentResult.Indeterminate
                }
            }).use { lp ->
                val session = initializedSession(cp, lp, cancellation = ExecutionControl { cancelled })
                val run = session.openRun(1, modelContinuation = SearchModelContinuation.BlockAtRoot).also {
                    it.recordComponentStops = record
                }
                assertIs<SearchRunEvent.Satisfied>(run.next())
                interruptBlock = true

                val terminal = run.next()
                val stop = run.componentStop

                assertEquals(SearchRunEvent.Indeterminate.Component, terminal)
                if (record) {
                    assertEquals(
                        SearchComponentStop(SearchComponentStop.Site.ModelBlock, SearchStopCause.Cancelled,
                            cancelled = true, unresolvedCoverage = false, decisionLevel = 0),
                        stop,
                    )
                } else {
                    assertNull(stop)
                }
                assertFalse(run.componentStopReplayed)
                cancelled = false
                assertSame(terminal, run.next())
                assertEquals(record, run.componentStopReplayed)
                assertSame(stop, run.componentStop)
                assertNull(session.executionControls.stopCause)
            }
        }
    }

    @Test
    fun `component stop snapshots should reset with their traversal`() {
        var decline = true
        val session = initializedSession(leafCheck { ComponentCheck.Feasible })
        val run = session.openRun(0, nodePolicy = beforeBranch {
            if (decline) SearchNodeDisposition.Indeterminate else SearchNodeDisposition.Expand
        }).also { it.recordComponentStops = true }
        assertEquals(SearchRunEvent.Indeterminate.Component, run.next())
        assertEquals(SearchComponentStop.Site.NodePolicy, run.componentStop?.site)
        run.next()
        assertTrue(run.componentStopReplayed)

        run.reset()
        decline = false

        assertNull(run.componentStop)
        assertFalse(run.componentStopReplayed)
        assertNull(session.executionControls.stopCause)
        assertIs<SearchRunEvent.Satisfied>(run.next())
        assertEquals(SearchRunEvent.Exhausted, run.next())
        assertNull(run.componentStop)
    }

    @Test
    fun `component stop sites should distinguish model and lifecycle boundaries`() {
        val sites = listOf(SearchComponentStop.Site.Start, SearchComponentStop.Site.Resume,
            SearchComponentStop.Site.ModelBlocked,
            SearchComponentStop.Site.ModelPolicy, SearchComponentStop.Site.ExecutionControl)
        for (site in sites) {
            var cancelled = false
            val session = initializedSession(freeBooleans(1), cancellation = ExecutionControl { cancelled })
            val run = session.openRun(
                1,
                modelContinuation = SearchModelContinuation.BlockAtRoot,
                modelPolicy = decideModels {
                    if (site == SearchComponentStop.Site.ModelPolicy) SearchModelDisposition.Indeterminate
                    else SearchModelDisposition.Surface
                },
                lifecycle = object : SearchRunLifecycle {
                    override fun onStart(context: SearchContext): SearchRunDisposition =
                        if (site == SearchComponentStop.Site.Start) SearchRunDisposition.Indeterminate
                        else SearchRunDisposition.Continue
                    override fun onResume(context: SearchContext): SearchRunDisposition =
                        if (site == SearchComponentStop.Site.Resume) SearchRunDisposition.Indeterminate
                        else SearchRunDisposition.Continue
                    override fun onModelBlocked(context: SearchContext): SearchRunDisposition =
                        if (site == SearchComponentStop.Site.ModelBlocked) SearchRunDisposition.Indeterminate
                        else SearchRunDisposition.Continue
                },
            ).also { it.recordComponentStops = true }

            var result = run.next()
            if (result is SearchRunEvent.Satisfied) {
                cancelled = site == SearchComponentStop.Site.ExecutionControl
                result = run.next()
            }

            assertEquals(SearchRunEvent.Indeterminate.Component, result)
            val stop = assertIs<SearchComponentStop>(run.componentStop)
            assertEquals(site, stop.site)
            assertEquals(site == SearchComponentStop.Site.ExecutionControl, stop.cancelled)
            assertFalse(stop.unresolvedCoverage)
            val retainedModel = site == SearchComponentStop.Site.ModelPolicy ||
                site == SearchComponentStop.Site.ExecutionControl
            assertEquals(
                if (retainedModel) 1 else 0,
                stop.decisionLevel,
            )
        }
    }

    @Test
    fun `paused completion should retry the same model before traversing siblings`() {
        for (continuation in listOf(SearchModelContinuation.Chronological, SearchModelContinuation.BlockAtRoot)) {
            var checks = 0
            var observations = 0
            var nodes = 0
            val models = ArrayList<AssembledSearchModel>()
            val session = initializedSession(freeBooleans(1), leafCheck {
                checks++
                ComponentCheck.Feasible
            })
            val run = session.openRun(
                1,
                modelContinuation = continuation,
                observer = object : SearchRunObserver {
                    override fun onModel(model: AssembledSearchModel) {
                        observations++
                    }
                },
                nodePolicy = beforeBranch {
                    nodes++
                    SearchNodeDisposition.Expand
                },
                modelPolicy = decideModels { model ->
                    models += model
                    if (models.size < 3) SearchModelDisposition.Pause else SearchModelDisposition.Surface
                },
            )

            assertIs<SearchRunEvent.Paused>(run.next())
            val pendingLevel = session.decisionLevel
            val pendingNodes = nodes
            assertIs<SearchRunEvent.Paused>(run.next())
            val first = assertIs<SearchRunEvent.Satisfied>(run.next())

            assertSame(models.first(), first.model)
            models.forEach { assertSame(first.model, it) }
            assertEquals(pendingLevel, session.decisionLevel)
            assertEquals(pendingNodes, nodes)
            assertEquals(1, checks)
            assertEquals(1, observations)
            val second = assertIs<SearchRunEvent.Satisfied>(run.next())
            assertEquals(false, first.model.valueOf(SearchBoolValue(0)))
            assertEquals(true, second.model.valueOf(SearchBoolValue(0)))
            assertIs<SearchRunEvent.Exhausted>(run.next())
        }
    }

    @Test
    fun `cancellation should stop pending completion before retrying the policy`() {
        var cancelled = false
        var retries = 0
        val session = initializedSession(cancellation = ExecutionControl { cancelled })
        val run = session.openRun(
            0,
            modelPolicy = decideModels {
                retries++
                SearchModelDisposition.Pause
            },
        )
        assertIs<SearchRunEvent.Paused>(run.next())

        cancelled = true
        val result = run.next()

        assertIs<SearchRunEvent.Indeterminate>(result)
        assertEquals(SearchStopCause.Cancelled, session.executionControls.stopCause)
        assertEquals(1, retries)
    }

    @Test
    fun `root reset should discard a pending model`() {
        var checks = 0
        val session = initializedSession(leafCheck {
            checks++
            ComponentCheck.Feasible
        })
        val run = session.openRun(
            0,
            modelPolicy = decideModels { SearchModelDisposition.Pause },
        )
        assertIs<SearchRunEvent.Paused>(run.next())

        run.reset()
        assertIs<SearchRunEvent.Paused>(run.next())

        assertEquals(2, checks)
    }

    @Test
    fun `cancelled conflict analysis should pause without partial learning and finish on resume`() {
        val chainLength = 512
        for (leafConflict in listOf(false, true)) {
            var cancelled = false
            var interrupted = false
            val component = object : SearchComponent {
                override fun propagate(context: SearchContext): ComponentResult {
                    if (context.boolValue(0) != true) return ComponentResult.Consistent
                    for (i in 1..chainLength) {
                        if (context.boolValue(i) == null) context.publish(Lit.make(i, true))
                    }
                    return if (leafConflict) {
                        ComponentResult.Consistent
                    } else {
                        ComponentResult.Conflict(
                            SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
                        )
                    }
                }

                override fun check(context: SearchContext): ComponentCheck =
                    if (leafConflict && context.boolValue(0) == true && context.boolValue(chainLength) == true) {
                        ComponentCheck.Infeasible(
                            SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
                        )
                    } else {
                        ComponentCheck.Feasible
                    }

                override fun reasonFor(literal: Int): SearchExplanation? {
                    val variable = literal ushr 1
                    if (variable !in 1..chainLength || literal != Lit.make(variable, true)) return null
                    if (!interrupted) {
                        interrupted = true
                        cancelled = true
                    }
                    return SearchExplanation(intArrayOf(Lit.make(variable - 1, false), literal))
                }
            }
            val session = initializedSession(component, cancellation = ExecutionControl { cancelled })
            val run = session.openRun(
                numBoolVars = 1,
                candidateHints = SearchCandidateHints { true },
                lifecycle = pauseOnCancellation,
            )

            assertIs<SearchRunEvent.Paused>(run.next())
            assertEquals(0, session.learnedClauseCount)
            cancelled = false

            val satisfied = assertIs<SearchRunEvent.Satisfied>(run.next())
            assertEquals(false, satisfied.model.valueOf(SearchBoolValue(0)))
            assertEquals(1, session.learnedClauseCount)
            assertEquals(SearchRunEvent.Exhausted, run.next())
        }
    }

    @Test
    fun `short leaf conflict exhausting budget on final batch should pause cleanly`() {
        var spent = 0L
        var limit = Long.MAX_VALUE
        val component = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) == true && context.boolValue(1) == null) {
                    context.publish(Lit.make(1, true))
                }
                return ComponentResult.Consistent
            }

            override fun check(context: SearchContext): ComponentCheck {
                if (context.boolValue(0) == true && context.boolValue(1) == true) {
                    if (limit == Long.MAX_VALUE) limit = spent + 1L
                    return ComponentCheck.Infeasible(
                        SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
                    )
                }
                return ComponentCheck.Feasible
            }

            override fun reasonFor(literal: Int): SearchExplanation? =
                if (literal == Lit.make(1, true)) {
                    SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
                } else {
                    null
                }
        }
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })
        val session = initializedSession(component, cancellation = control)
        val run = session.openRun(
            numBoolVars = 1,
            candidateHints = SearchCandidateHints { true },
            lifecycle = pauseOnCancellation,
        )

        assertIs<SearchRunEvent.Paused>(run.next())
        assertEquals(0, session.learnedClauseCount)

        limit = Long.MAX_VALUE
        val satisfied = assertIs<SearchRunEvent.Satisfied>(run.next())
        assertEquals(false, satisfied.model.valueOf(SearchBoolValue(0)))
        assertEquals(1, session.learnedClauseCount)
        assertEquals(SearchRunEvent.Exhausted, run.next())
    }

    @Test
    fun `a slice pause during root model exclusion should resume propagation and exhaust cleanly`() {
        for (disposition in listOf(SearchModelDisposition.Surface, SearchModelDisposition.Continue)) {
            var interruptBlock = false
            var cancelled = false
            val models = ArrayList<Boolean>()
            val cp = freeBooleans(1)
            LpPropagator(object : LpSearchPolicy {
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
                override fun propagate(context: SearchContext): ComponentResult {
                    if (!interruptBlock) return ComponentResult.Consistent
                    interruptBlock = false
                    cancelled = true
                    return ComponentResult.Indeterminate
                }
            }).use { lp ->
                val session = initializedSession(cp, lp, cancellation = ExecutionControl { cancelled })
                val run = session.openRun(
                    1,
                    modelContinuation = SearchModelContinuation.BlockAtRoot,
                    modelPolicy = decideModels { model ->
                        models += checkNotNull(model.valueOf(SearchBoolValue(0)))
                        if (models.size == 1) interruptBlock = true
                        disposition
                    },
                    lifecycle = pauseOnCancellation,
                )

                val first = run.next()
                if (disposition == SearchModelDisposition.Surface) {
                    assertEquals(false, assertIs<SearchRunEvent.Satisfied>(first).model.valueOf(SearchBoolValue(0)))
                    assertIs<SearchRunEvent.Paused>(run.next())
                } else {
                    assertIs<SearchRunEvent.Paused>(first)
                }
                assertEquals(0, session.decisionLevel)
                cancelled = false

                val resumed = run.next()
                if (disposition == SearchModelDisposition.Surface) {
                    assertEquals(true, assertIs<SearchRunEvent.Satisfied>(resumed).model.valueOf(SearchBoolValue(0)))
                    assertEquals(SearchRunEvent.Exhausted, run.next())
                } else {
                    assertEquals(SearchRunEvent.Exhausted, resumed)
                }
                assertEquals(listOf(false, true), models)
                assertNull(session.executionControls.stopCause)
            }
        }
    }

    @Test
    fun `an alternative made true by owed work before a slice pause should still be searched`() {
        var cancelled = false
        var interrupted = false
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (context.decisionLevel == 0) {
                    listOf(SearchDecision.IntEqual(0, 0L), SearchDecision.IntEqual(0, 1L))
                } else {
                    null
                }
        }
        val first = object : SearchComponent {
            var owed: SearchContext? = null
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision == SearchDecision.IntEqual(0, 0L)) {
                    owed = context
                    return ComponentResult.Conflict()
                }
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                owed?.requestPropagation()
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (owed == null) return ComponentResult.Consistent
                owed = null
                return context.publish(SearchDecision.IntEqual(0, 1L))
            }
        }
        val second = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (context.decisionLevel == 1 && decision == SearchDecision.IntEqual(0, 1L) && !interrupted) {
                    interrupted = true
                    cancelled = true
                    return ComponentResult.Indeterminate
                }
                return ComponentResult.Consistent
            }
        }
        val session = SearchSession(
            listOf(first, second),
            cancellation = ExecutionControl { cancelled },
            branchers = listOf(brancher),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        val run = session.openRun(0, booleanBranching = BooleanBranching.None, lifecycle = pauseOnCancellation)

        assertIs<SearchRunEvent.Paused>(run.next())
        assertFalse(session.owesPropagation)
        assertEquals(1L, session.intLowerBound(0))
        assertEquals(1L, session.intUpperBound(0))
        cancelled = false

        assertIs<SearchRunEvent.Satisfied>(run.next())
        assertEquals(SearchRunEvent.Exhausted, run.next())
    }
}
