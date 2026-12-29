package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class CoreGuidedSearchInterruptTest {
    @Test
    fun `a session opening longer than every slice still reaches the optimum`() {
        val clock = TestTimeSource()
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this

            override fun onSessionCreated(session: PropagationSession) {
                clock += 2.seconds
            }
        }
        val problem = boolProblem(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))).bake()
        val objective = LinearObjective(longArrayOf(2, 1))
        val search = CoreGuidedSearch(
            problem, objective, inputOrderParams(selector), LpSolveContext.Production, timeSource = clock,
        )
        var result: MinimizeResult? = null

        search.use {
            repeat(12) {
                if (result == null) result = search.runSlice(ExecutionControl.Never, 1_000L, 1L) {}
            }
        }

        assertEquals(1L, objective.evaluateLong(assertIs<MinimizeResult.Optimal>(result).sample))
    }

    @Test
    fun `a binding longer than every slice still proves the first core`() {
        val clock = TestTimeSource()
        val hard = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))
        val source = Problem(3, 0, emptyArray(), arrayOf(hard))
        val providers = observingHard(hard) { state ->
            if (state.numDecisions > 0) clock += 2.seconds
        }
        val search = CoreGuidedSearch(
            source.bake(providers.prepare(source)), LinearObjective(longArrayOf(1, 1, 1)),
            inputOrderParams().copy(objectiveBoundSupplier = { 1.0 }), LpSolveContext.Production,
            timeSource = clock, coreRefinement = CoreRefinementMode.REASONS,
        )

        search.use {
            repeat(8) {
                if (!search.isDone) search.runSlice(ExecutionControl.Never, 1_000L, 1L) {}
            }
        }

        assertEquals(BigFraction.ONE, search.lowerBound)
    }

    @Test
    fun `a disjoint query can search while a core waits for relaxation`() {
        val problem = boolProblem(
            8,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(6, true), Lit.make(7, true))),
        ).bake()
        val search = CoreGuidedSearch(
            problem, LinearObjective(longArrayOf(2, 2, 2, 1)), inputOrderParams(), LpSolveContext.Production,
            coreRefinement = CoreRefinementMode.REASONS,
        )

        search.use {
            assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {})
            assertEquals(BigFraction.ofLong(2L), it.lowerBound)
            assertTrue(it.stats.search.nodes.sum > 0)
            assertFalse(it.preparationPending)
        }
    }

    @Test
    fun `a slice ending during a propagation probe preserves the stronger first bound`() {
        val clock = TestTimeSource()
        val hard = Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true)))
        val source = Problem(4, 0, emptyArray(), arrayOf(hard))
        var paused = false
        val providers = observingHard(hard) { state ->
            if (!paused && state.boolAssignedAt(2) && !state.boolAssignedAt(0)) {
                paused = true
                clock += 2.seconds
            }
        }
        val bounds = mutableListOf<Double>()
        val search = CoreGuidedSearch(
            source.bake(providers.prepare(source)),
            LinearObjective(longArrayOf(1, 1, 7, 7)),
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { bounds += it }),
            LpSolveContext.Production, stratify = false, timeSource = clock,
        )

        search.use {
            assertNull(it.runSlice(ExecutionControl.Never, 1_000L, -1L) {})
            assertTrue(paused)
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }

        assertEquals(7.0, bounds.first())
    }

    @Test
    fun `cancelled bound publication should defer continuation funding until resume`() {
        val source = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )).bake()
        val clock = TestTimeSource()
        var cancelled = false
        val search = CoreGuidedSearch(source, LinearObjective(longArrayOf(1, 1, 1)),
            BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 2.0 },
                objectiveLowerBoundSink = { if (it == 1.0) cancelled = true }), LpSolveContext.Production,
            maximumMillis = 2_000L, timeSource = clock, continueProductive = true)
        val caller = ExecutionControl.until(clock.markNow() + 60.seconds) or ExecutionControl { cancelled }

        val paused = search.runSlice(caller, Long.MAX_VALUE, -1L) {}

        assertNull(paused)
        assertEquals(0L, search.stats.coreGuided.continuationGrants)
        cancelled = false
        val result = search.runSlice(caller, Long.MAX_VALUE, -1L) {}
        val exhausted = assertIs<MinimizeResult.Unknown>(result)
        assertEquals(TerminationReason.SearchExhausted, exhausted.reason)
        assertEquals("2", exhausted.stats.coreGuided.lowerBound.toString())
        assertTrue(search.stats.coreGuided.continuationGrants > 0)
        search.close()
    }

    @Test
    fun `cancelled prepared delegate construction should retain its query for retry`() {
        var cancelled = false
        var interrupted = false
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, componentFactory = {
            if (!interrupted) {
                interrupted = true
                cancelled = true
            }
            emptyList()
        })
        val objective = LinearObjective(longArrayOf(1))
        val search = CoreGuidedSearch(Problem(1, 0, emptyArray(), emptyArray()).bake(), objective, params,
            LpSolveContext.Production)

        val paused = search.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1L) {
            error("cancelled construction")
        }
        val charged = search.preparationWork
        cancelled = false
        val resumed = search.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1L) {}

        assertNull(paused)
        assertTrue(interrupted)
        assertEquals(0L, objective.evaluateLong(assertIs<MinimizeResult.Optimal>(resumed).sample))
        assertTrue(search.preparationWork > charged)
    }

    @Test
    fun `native segment interruption after a decision should pause the core query`() {
        val clock = TestTimeSource()
        val interrupter = ClockJumpOnDecision(clock)
        var openings = 0
        val params = BacktrackParams(
            randomSeed = 0L,
            nativeSat = false,
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            componentFactory = {
                openings++
                listOf(interrupter)
            },
        )
        val problem = boolProblem(
            40,
            *Array<Factor>(19) { Clause(intArrayOf(Lit.make(2 * it + 1, true), Lit.make(2 * it + 2, true))) },
        ).bake()
        val objective = LinearObjective(longArrayOf(1))
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, timeSource = clock)

        val paused = search.runSlice(ExecutionControl.Never, 1_000L, -1L) { error("interrupted query") }

        assertTrue(interrupter.interrupted)
        assertNull(paused)
        assertFalse(search.isDone)
        val resumed = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, 1_000L, -1L) {})
        assertEquals(0L, objective.evaluateLong(resumed.sample))
        assertEquals(1, openings)
        search.close()
    }

    @Test
    fun `an undecided native component without cancellation should retire the core query`() {
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, componentFactory = {
            listOf(object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Indeterminate
            })
        })
        val search = CoreGuidedSearch(
            Problem(2, 0, emptyArray(), emptyArray()).bake(),
            LinearObjective(longArrayOf(1)),
            params,
            LpSolveContext.Production,
        )

        val stopped = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { error("unchecked candidate") }

        assertEquals(TerminationReason.RepresentationDeclined, assertIs<MinimizeResult.Unknown>(stopped).reason)
        search.assertStaysStopped(stopped)
        assertTrue(search.isDone)
        search.close()
    }

    @Test
    fun `native segment interruption should pause before its containing allowance is exhausted`() {
        val clock = TestTimeSource()
        var interrupted = false
        val params = BacktrackParams(randomSeed = 0L, componentFactory = {
            listOf(object : PreparingSearchComponent {
                override fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?> = sequence {
                    if (!interrupted) {
                        interrupted = true
                        clock += 2.seconds
                    }
                    yield(ComponentResult.Consistent)
                }.iterator()
            })
        })
        val objective = LinearObjective(longArrayOf(1))
        val search = CoreGuidedSearch(
            Problem(1, 0, emptyArray(), emptyArray()).bake(),
            objective,
            params,
            LpSolveContext.Production,
            timeSource = clock,
        )

        val paused = search.runSlice(ExecutionControl.Never, 1_000L, -1L) { error("interrupted query") }

        assertNull(paused)
        assertTrue(interrupted)
        assertFalse(search.isDone)
        val resumed = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, 1_000L, -1L) {})
        assertEquals(0L, objective.evaluateLong(resumed.sample))
        search.close()
    }

    @Test
    fun `an interrupted first core query should resume with native clause watches`() {
        var openingCount = 0
        var cancelled = false
        val params = BacktrackParams(randomSeed = 0L, componentFactory = {
            if (++openingCount == 1) cancelled = true
            emptyList()
        })
        val clause = Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))
        val source = Problem(3, 0, emptyArray(), listOf(clause)).bake()
        val objective = LinearObjective(longArrayOf(1))
        val stop = ExecutionControl { cancelled }
        val search = CoreGuidedSearch(source, objective, params, LpSolveContext.Production)

        search.use {
            assertNull(it.runSlice(stop, Long.MAX_VALUE, -1L) { error("interrupted opening") })
            assertEquals(0L, it.queryCount)
            cancelled = false
            val result = assertIs<MinimizeResult.Optimal>(it.runSlice(stop, Long.MAX_VALUE, -1L) {})
            assertEquals(0L, objective.evaluateLong(result.sample))
            assertTrue(it.queryCount > 0)
            assertTrue((it.stats.search.learning["propagationMixedClauseSessions"] ?: 0L) > 0L)
        }
    }

    // Boolean 0 excludes both others.
    private fun overlappingExclusions() = boolProblem(
        3,
        Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
        Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
    ).bake()

    @Test
    fun `cancelled slice should publish no incomplete proof and resume`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(longArrayOf(Long.MIN_VALUE), constant = 4)
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val paused = search.runSlice(ExecutionControl { true }, Long.MAX_VALUE, 1) { error("cancelled publication") }
        val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {}

        assertNull(paused)
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertTrue(optimal.sample.boolValue(0))
        assertEquals(objective.evaluateExact(optimal.sample), search.lowerBound)
    }

    @Test
    fun `cancellation after a core bound should retain the checked incumbent and residual weights`() {
        val problem = overlappingExclusions()
        val objective = LinearObjective(longArrayOf(-6, -1, -1), constant = 8)
        var cancelled = false
        val incumbents = mutableListOf<Long>()
        val search = CoreGuidedSearch(
            problem,
            objective,
            BacktrackParams(
                randomSeed = 0L,
                objectiveLowerBoundSink = { if (it == 1.0) cancelled = true },
            ), LpSolveContext.Production,
            stratify = true,
        )

        val paused = search.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) {
            incumbents += objective.evaluateLong(it.sample)
        }
        val retainedBound = search.lowerBound
        cancelled = false
        val result = search.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) {
            incumbents += objective.evaluateLong(it.sample)
        }

        assertNull(paused)
        assertEquals(BigFraction.ONE, retainedBound)
        assertEquals(listOf(2L), incumbents)
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(2L, objective.evaluateLong(optimal.sample))
        assertEquals(objective.evaluateExact(optimal.sample), search.lowerBound)
    }

    @Test
    fun `local slice timeout during assumption rebinding should pause and resume to optimum`() {
        val clock = TestTimeSource()
        val firstClause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))
        val source = Problem(7, 0, emptyArray(), arrayOf<Factor>(
            firstClause,
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(5, true), Lit.make(6, true))),
        ))
        var jumped = false
        val providers = observingHard(firstClause) { state ->
            if (!jumped && state.numDecisions > 0) {
                jumped = true
                clock += 200.milliseconds
            }
        }
        val objective = LinearObjective(LongArray(7) { 1L })
        val search = CoreGuidedSearch(
            source.bake(providers.prepare(source)),
            objective,
            BacktrackParams(randomSeed = 0L),
            LpSolveContext.Production,
            stratify = false,
            timeSource = clock,
        )
        val caller = ExecutionControl.until(clock.markNow() + 10.seconds)

        val paused = search.runSlice(caller, 100L, -1L) { error("paused rebind") }

        assertTrue(jumped)
        assertNull(paused)
        assertFalse(search.isDone)
        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(caller, 100L, -1L) {} },
        )
        assertEquals(3L, objective.evaluateLong(optimal.sample))
        assertEquals(BigFraction.ofLong(3L), search.lowerBound)
        assertFalse(optimal.stats.run.timedOut)
    }

    @Test
    fun `local slice timeout from sat query execution should pause and resume to optimum`() {
        val clock = TestTimeSource()
        var interrupted = false
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, componentFactory = {
            listOf(object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    if (!interrupted) {
                        interrupted = true
                        clock += 200.milliseconds
                        return ComponentCheck.Indeterminate
                    }
                    return ComponentCheck.Feasible
                }
            })
        })
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(longArrayOf(1))
        val search = CoreGuidedSearch(
            problem,
            objective,
            params,
            LpSolveContext.Production,
            timeSource = clock,
        )
        val caller = ExecutionControl.until(clock.markNow() + 10.seconds)

        val paused = search.runSlice(caller, 100L, -1L) { error("paused query") }

        assertTrue(interrupted)
        assertNull(paused)
        assertFalse(search.isDone)
        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(caller, 100L, -1L) {} },
        )
        assertEquals(0L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `outer deadline expiry during assumption rebinding should terminate with timeout`() {
        val clock = TestTimeSource()
        val firstClause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))
        val source = Problem(7, 0, emptyArray(), arrayOf<Factor>(
            firstClause,
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(5, true), Lit.make(6, true))),
        ))
        var jumped = false
        val providers = observingHard(firstClause) { state ->
            if (!jumped && state.numDecisions > 0) {
                jumped = true
                clock += 200.milliseconds
            }
        }
        val objective = LinearObjective(LongArray(7) { 1L })
        val search = CoreGuidedSearch(
            source.bake(providers.prepare(source)),
            objective,
            BacktrackParams(randomSeed = 0L),
            LpSolveContext.Production,
            stratify = false,
            timeSource = clock,
        )
        val caller = ExecutionControl.until(clock.markNow() + 150.milliseconds)

        val stopped = search.runSlice(caller, 100L, -1L) { error("expired outer deadline") }

        assertTrue(jumped)
        assertEquals(TerminationReason.Timeout, assertIs<MinimizeResult.Unknown>(stopped).reason)
        assertTrue(search.isDone)
        search.assertStaysStopped(stopped, caller)
        search.close()
    }
}
