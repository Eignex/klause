package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.selector.DomWdeg
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.RegressionVariableSelector
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.intProblem
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.microseconds
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class CoreGuidedSearchTest {
    // Branches in input order from the lowest value.
    private fun inputOrderParams(variableSelector: VariableSelector = InputOrder) = BacktrackParams(
        randomSeed = 0L,
        variableSelector = variableSelector, valueSelector = IndomainMin, pbLearning = false,
    )

    private fun solveToOptimum(
        problem: BakedProblem,
        objective: LinearObjective,
        params: BacktrackParams = BacktrackParams(randomSeed = 0L),
    ): MinimizeResult.Optimal = assertIs<MinimizeResult.Optimal>(
        CoreGuidedSolver(problem, LpSolveContext.Production).minimize(objective, params),
    )

    // Another slice repeats the terminal `stopped` and charges nothing.
    private fun CoreGuidedSearch.assertStaysStopped(
        stopped: MinimizeResult?,
        caller: ExecutionControl = ExecutionControl.Never,
    ) {
        val charged = work
        val resumed = runSlice(caller, Long.MAX_VALUE, -1L) { error("published after stopping") }
        assertEquals(stopped, resumed)
        assertEquals(charged, work)
    }

    @Test
    fun `the next objective query consumes an incidental clause after extension`() {
        val source = repeatedQueryProblem()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        val params = inputOrderParams().copy(nativeSat = false)
        val retained = CoreGuidedSearch(source, objective, params, LpSolveContext.Production, stratify = false)
        val control = CoreGuidedSearch(source, objective, params,
            LpSolveContext.Production, stratify = false, retainQueryLearning = false)

        val withLearning = retained.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }
        val withoutLearning = control.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(withLearning).objective)
        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(withoutLearning).objective)
        assertTrue(retained.stats.search.nodes.sum < control.stats.search.nodes.sum)
    }

    @Test
    fun `retained clauses keep the premise of a released objective pin`() {
        val source = repeatedQueryProblem(conditional = true)
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        val search = CoreGuidedSearch(
            source, objective, inputOrderParams().copy(nativeSat = false), LpSolveContext.Production, stratify = false,
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1.0, optimum.objective)
        assertFalse(optimum.sample.boolValue(0))
        assertTrue(optimum.sample.boolValue(3))
        assertTrue(checkNotNull(search.stats.search.learning["coreQueryLearningRetained"]) > 0L)
    }

    @Test
    fun `a retained clause resolves an earlier threshold after another extension`() {
        val factors = buildList<Factor> {
            add(Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true))))
            for (signs in 0..3) {
                for (term in 3..4) {
                    add(Clause(intArrayOf(Lit.make(0, true), Lit.make(term, true),
                        Lit.make(1, signs and 1 == 0), Lit.make(2, signs and 2 == 0))))
                    add(Clause(intArrayOf(Lit.make(5, true), Lit.make(term, true),
                        Lit.make(6, signs and 1 == 0), Lit.make(7, signs and 2 == 0))))
                }
            }
        }
        val source = Problem(8, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 10, 10, 1))
        val rootValues = mutableListOf<Boolean?>()
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this

            override fun onSessionCreated(session: PropagationSession) {
                rootValues += session.boolValue(0)
            }
        }
        val search = CoreGuidedSearch(source, objective, inputOrderParams(selector).copy(nativeSat = false),
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(11.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(listOf(null, null, true), rootValues)
    }

    @Test
    fun `cancellation between queries preserves reusable clauses and caller pins`() {
        val source = repeatedQueryProblem()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2, 0, 0, 1))
        var stopped = false
        val params = inputOrderParams().copy(
            nativeSat = false,
            assumptions = Assumptions(bools = mapOf(7 to false)), objectiveLowerBoundSink = { stopped = true },
        )
        val search = CoreGuidedSearch(source, objective, params, LpSolveContext.Production, stratify = false)
        val cancellation = ExecutionControl { stopped }

        val paused = search.runSlice(cancellation, Long.MAX_VALUE, -1L) {}
        val beforeResume = search.work
        stopped = false
        val result = search.use { it.runSlice(cancellation, Long.MAX_VALUE, -1L) {} }

        assertNull(paused)
        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1.0, optimum.objective)
        assertFalse(optimum.sample.boolValue(7))
        assertTrue(search.work >= beforeResume)
        assertTrue(checkNotNull(search.stats.search.learning["coreQueryLearningConsumed"]) > 0L)
    }

    @Test
    fun `persistent native session survives totalizer extensions and retains learned clauses`() {
        val source = repeatedQueryProblem()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        var sessionsOpened = 0
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this
            override fun onSessionCreated(session: PropagationSession) {
                sessionsOpened++
            }
        }
        val persistent = CoreGuidedSearch(
            source, objective, inputOrderParams(selector), LpSolveContext.Production, stratify = false,
        )
        val control = CoreGuidedSearch(
            source, objective, inputOrderParams().copy(nativeSat = false), LpSolveContext.Production,
            stratify = false, retainQueryLearning = false,
        )

        val persistentResult = persistent.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }
        val controlResult = control.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(persistentResult)
        assertEquals(1.0, optimum.objective)
        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(controlResult).objective)
        assertEquals(1, sessionsOpened)
        assertTrue(persistent.stats.search.nodes.sum < control.stats.search.nodes.sum)
    }

    @Test
    fun `persistent native session grows across page boundaries and totalizer tails to exact optimum`() {
        // 8 cliques of 6 variables where at least 3 variables per clique must be true (exact optimum = 24),
        // allocating > 260 totalizer auxiliary Booleans across watch and column page boundaries under a tight cap.
        val cliques = 8
        val cliqueSize = 6
        val numVars = cliques * cliqueSize
        val clauses = ArrayList<Factor>()
        for (c in 0 until cliques) {
            val base = c * cliqueSize
            for (i in 0 until cliqueSize) {
                for (j in i + 1 until cliqueSize) {
                    for (k in j + 1 until cliqueSize) {
                        for (l in k + 1 until cliqueSize) {
                            clauses.add(Clause(intArrayOf(
                                Lit.make(base + i, true),
                                Lit.make(base + j, true),
                                Lit.make(base + k, true),
                                Lit.make(base + l, true),
                            )))
                        }
                    }
                }
            }
        }
        val problem = Problem(numVars, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(LongArray(numVars) { 1L })
        var sessionsOpened = 0
        val defaultSelector = BacktrackParams(randomSeed = 0L).variableSelector
        val countingSelector = object : VariableSelector by defaultSelector {
            override fun fresh(): VariableSelector = this
            override fun onSessionCreated(session: PropagationSession) {
                sessionsOpened++
                defaultSelector.onSessionCreated(session)
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = countingSelector,
            maxLearnedClauses = 8,
            phaseSaving = true,
            targetPhasing = true,
        )
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(24L, objective.evaluateLong(optimum.sample))
        assertEquals(BigFraction.ofLong(24L), search.lowerBound)
        assertEquals(1, sessionsOpened)
    }

    @Test
    fun `persistent native session preserves caller pins across incremental totalizer additions`() {
        val clauses = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))),
        )
        val problem = Problem(4, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(longArrayOf(1, 2, 3, 4))
        var sessionsOpened = 0
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this
            override fun onSessionCreated(session: PropagationSession) {
                sessionsOpened++
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = selector,
            assumptions = Assumptions(bools = mapOf(0 to false)),
        )
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertFalse(optimum.sample.boolValue(0))
        assertEquals(5L, objective.evaluateLong(optimum.sample))
        assertEquals(1, sessionsOpened)
    }

    private fun repeatedQueryProblem(conditional: Boolean = false) =
        Problem(8, 0, emptyArray(), buildList<Factor> {
            val guard = if (conditional) intArrayOf(Lit.make(0, true), Lit.make(3, true))
            else intArrayOf(Lit.make(0, true))
            for (signs in 0..3) {
                add(Clause(guard + intArrayOf(Lit.make(1, signs and 1 == 0), Lit.make(2, signs and 2 == 0))))
                add(Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true),
                    Lit.make(5, signs and 1 == 0), Lit.make(6, signs and 2 == 0))))
            }
            if (conditional) add(Clause(intArrayOf(Lit.make(3, false), Lit.make(0, false))))
        }).bake()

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
    fun `wide integer cost frontiers should exhaust their allowance without claiming attainment`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1_000_000_000L) }, arrayOf(
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1_000_000_000L),
        )).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE))
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(nativeSat = false, randomSeed = 3L),
            LpSolveContext.Production, maximumWork = 2L)

        val stopped = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { error("unattained objective") }

        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(stopped).reason)
        search.assertStaysStopped(stopped)
        assertTrue(search.lowerBound > BigFraction.ZERO)
        assertTrue(search.lowerBound < BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(1_000_000_000L))
    }

    @Test
    fun `work scheduled queries should retain policy through preparation and ignore the slice clock`() {
        val clock = TestTimeSource()
        var marked = false
        val token = object : ExecutionControl() {
            override val workScheduled: Boolean = true
            override fun isCancelled(): Boolean = false
        }
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, componentFactory = {
            listOf(object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    marked = context.executionControls.cancellation.workScheduled()
                    clock += 2.seconds
                    return ComponentCheck.Feasible
                }
            })
        })
        val objective = LinearObjective(longArrayOf(1))
        val search = CoreGuidedSearch(Problem(1, 0, emptyArray(), emptyArray()).bake(), objective,
            params, LpSolveContext.Production, timeSource = clock)

        val result = search.runSlice(token, 1_000L, -1L) {}

        assertTrue(marked)
        assertEquals(0L, objective.evaluateLong(assertIs<MinimizeResult.Optimal>(result).sample))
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

    // Boolean 0 is forced, and each of the pairs 1, 2 and 3, 4 needs a decision.
    private fun forcedCostAndPairs() = boolProblem(
        5,
        Clause(intArrayOf(Lit.make(0, true))),
        Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true))),
    ).bake()

    @Test
    fun `native decision allowance exhaustion should not reopen a core query`() {
        val problem = forcedCostAndPairs()
        val objective = LinearObjective(longArrayOf(1))
        for (params in listOf(
            BacktrackParams(randomSeed = 0L, nativeSat = false, maxDecisions = 1L),
            BacktrackParams(randomSeed = 0L, nativeSat = false, maxInstructions = 1L),
            BacktrackParams(randomSeed = 0L, nativeSat = false, nodeBudget = NodeBudget(1L)),
        )) {
            val clock = TestTimeSource()
            val interrupter = ClockJumpOnDecision(clock)
            val bounded = params.copy(componentFactory = { listOf(interrupter) })
            val search = CoreGuidedSearch(problem, objective, bounded, LpSolveContext.Production, timeSource = clock)

            val stopped = search.runSlice(ExecutionControl.Never, 1_000L, -1L) {}

            assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(stopped).reason)
            search.assertStaysStopped(stopped)
            assertTrue(search.isDone)
            search.close()
        }
    }

    @Test
    fun `private assumption traversal should resume across decision work pauses`() {
        val problem = forcedCostAndPairs()
        val objective = LinearObjective(longArrayOf(1))
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(
            randomSeed = 0L,
            nativeSat = false,
        ), LpSolveContext.Production)
        var result: MinimizeResult? = null

        repeat(10) {
            if (result == null) result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) {}
        }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1L, objective.evaluateLong(optimal.sample))
        assertTrue(optimal.sample.boolValue(1) || optimal.sample.boolValue(2))
        assertTrue(optimal.sample.boolValue(3) || optimal.sample.boolValue(4))
        search.close()
    }

    @Test
    fun `near attainment continuation should preserve its paid query beyond the initial active limit`() {
        val clock = TestTimeSource()
        val hard = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val source = Problem(3, 0, emptyArray(), arrayOf(hard,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        ))
        var advanced = false
        val providers = observingHard(hard) { state ->
            if (!advanced && state.problem.numBoolVars > source.numBoolVars) {
                advanced = true
                clock += 3.seconds
            }
        }
        val search = CoreGuidedSearch(source.bake(providers.prepare(source)),
            LinearObjective(longArrayOf(1, 1, 1)),
            BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 2.0 }), LpSolveContext.Production,
            maximumMillis = 2_000L, timeSource = clock, continueProductive = true)
        val caller = ExecutionControl.after(60.seconds)

        val paused = search.runSlice(caller, 2_000L, -1L) {}
        val result = paused ?: search.runSlice(caller, 2_000L, -1L) {}

        val exhausted = assertIs<MinimizeResult.Unknown>(result)
        assertEquals(TerminationReason.SearchExhausted, exhausted.reason)
        assertTrue(advanced)
        assertEquals("2", exhausted.stats.coreGuided.lowerBound.toString())
        search.close()
    }

    @Test
    fun `active preparation time should not renew after an interrupted opening`() {
        for ((productive, caller) in listOf(false to ExecutionControl.Never, true to ExecutionControl.Never,
            true to ExecutionControl.until(TestTimeSource().markNow() + kotlin.time.Duration.INFINITE))) {
            val clock = TestTimeSource()
            val hard = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
            val source = Problem(2, 0, emptyArray(), arrayOf(hard))
            val providers = observingHard(hard) { state ->
                if (state.problem.numBoolVars > source.numBoolVars) clock += 3.seconds
            }
            val search = CoreGuidedSearch(
                source.bake(providers.prepare(source)),
                LinearObjective(longArrayOf(1, 1)),
                BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 2.0 }), LpSolveContext.Production,
                maximumMillis = 2_000L,
                timeSource = clock,
                continueProductive = productive,
            )

            val stopped = search.runSlice(caller, Long.MAX_VALUE, -1) { error("expired preparation") }

            assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(stopped).reason)
            search.assertStaysStopped(stopped, caller)
            search.close()
        }
    }

    @Test
    fun `a submillisecond active remainder should retire instead of pausing`() {
        val clock = TestTimeSource()
        val params = BacktrackParams(randomSeed = 0L, componentFactory = {
            listOf(object : PreparingSearchComponent {
                override fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?> = sequence {
                    clock += 1_999_500.microseconds
                    yield(ComponentResult.Consistent)
                }.iterator()
            })
        })
        val search = CoreGuidedSearch(
            Problem(1, 0, emptyArray(), emptyArray()).bake(),
            LinearObjective(longArrayOf(1)),
            params,
            LpSolveContext.Production,
            maximumMillis = 2_000L,
            timeSource = clock,
        )
        assertNull(search.runSlice(ExecutionControl.Never, 1_000L, -1L) { error("paused query") })

        val result = search.use {
            it.runSlice(ExecutionControl.Never, 1_000L, -1L) { error("expired active allowance") }
        }

        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `core work allowance should include preparation and not renew on resume`() {
        val problem = Problem(8192, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(LongArray(8192) { 1L })
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L),
            LpSolveContext.Production, maximumWork = 1L)

        val stopped = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { error("unprepared witness") }

        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(stopped).reason)
        search.assertStaysStopped(stopped)
        assertTrue(search.work >= 1L)
        search.close()
    }

    @Test
    fun `exhausted preparation slice should pause before decisions and resume the same objective`() {
        val problem = Problem(1024, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(LongArray(1024) { 1L })
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val paused = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { error("unfinished preparation") }
        val charged = search.work
        val exhausted = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0) { error("exhausted slice") }

        assertNull(paused)
        assertNull(exhausted)
        assertTrue(search.preparationPending)
        assertTrue(charged > 0L)
        assertEquals(charged, search.work)
        val optimal = assertIs<MinimizeResult.Optimal>(
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {},
        )
        assertEquals(0L, objective.evaluateLong(optimal.sample))
        search.close()
    }

    @Test
    fun `caller pins should remain hard for either objective polarity`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        for (weight in listOf(-5L, 5L)) {
            for (pin in listOf(false, true)) {
                val objective = LinearObjective(longArrayOf(weight))
                val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(0 to pin)))

                val optimal = solveToOptimum(problem, objective, params)

                assertEquals(pin, optimal.sample.boolValue(0))
                assertEquals(if (pin) weight else 0L, objective.evaluateLong(optimal.sample))
            }
        }
    }

    @Test
    fun `interrupted query opening should retain its baked model and charge preparation`() {
        val hard = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val source = Problem(2, 0, emptyArray(), arrayOf(hard))
        val augmentedModels = mutableListOf<Problem>()
        var cancelled = false
        var interrupted = false
        val providers = observingHard(hard) { state ->
            if (state.problem.numBoolVars > source.numBoolVars) {
                augmentedModels += state.problem
                if (!interrupted) {
                    interrupted = true
                    cancelled = true
                }
            }
        }
        val objective = LinearObjective(longArrayOf(1, 1))
        val search = CoreGuidedSearch(source.bake(providers.prepare(source)), objective,
            BacktrackParams(randomSeed = 0L),
            LpSolveContext.Production)
        val initialPreparation = search.preparationWork

        val paused = search.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE,
            -1) { error("interrupted opening") }
        val charged = search.work
        val chargedPreparation = search.preparationWork
        cancelled = false
        val result = search.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) {}

        assertNull(paused)
        assertTrue(interrupted)
        assertTrue(augmentedModels.isNotEmpty())
        assertTrue(augmentedModels.all { it === augmentedModels.first() })
        assertTrue(chargedPreparation > initialPreparation)
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1L, objective.evaluateLong(optimal.sample))
        assertTrue(search.work >= charged)
        search.close()
    }

    @Test
    fun `rebuilt core queries should retain captured propagation in engine views`() {
        val hard = Clause(intArrayOf(Lit.make(3, false), Lit.make(5, false)))
        val source = Problem(6, 0, emptyArray(), arrayOf(hard))
        val engineView = boolProblem(2, Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))))
        var augmentedChecks = 0
        val providers = observingHard(hard) { state ->
            if (state.problem.numBoolVars > engineView.numBoolVars) augmentedChecks++
        }
        val objective = LinearObjective(longArrayOf(-5, -3), constant = 8)

        val selection = providers.prepare(source).projected(engineView, intArrayOf(0))

        val search = CoreGuidedSearch(
            engineView.bake(selection), objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production,
            stratify = false,
        )
        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(3L, objective.evaluateLong(optimal.sample))
        assertTrue(augmentedChecks > 0)
    }

    @Test
    fun `an objective known only by its score should be rejected`() {
        val solver = CoreGuidedSolver(repeatedQueryProblem(), LpSolveContext.Production)
        val score = Objective { 0.0 }
        val params = BacktrackParams(randomSeed = 0L)

        assertFailsWith<IllegalArgumentException> { solver.minimize(score, params) }
        assertFailsWith<IllegalArgumentException> { solver.session().resumable(score, params) }
    }

    @Test
    fun `propagated core premises should preserve the cheaper original violation`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
        ).bake()
        val objective = LinearObjective(longArrayOf(-1, -10, 0, -10), constant = 21)

        val optimal = solveToOptimum(problem, objective)

        assertEquals(1L, objective.evaluateLong(optimal.sample))
        assertFalse(optimal.sample.boolValue(0))
    }

    @Test
    fun `partially split threshold costs should preserve later violations`() {
        val literals = IntArray(5) { Lit.make(it, true) }
        val factors: List<Factor> = listOf(Cardinality(literals, min = 3, max = 5)) + List(5) {
            Clause(intArrayOf(Lit.make(it, false), Lit.make((it + 1) % 5, true), Lit.make(5, true)))
        }
        val problem = Problem(6, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(3, 3, 3, 3, 3, 1))

        val optimal = solveToOptimum(problem, objective)

        assertEquals(10L, objective.evaluateLong(optimal.sample))
        assertTrue(optimal.sample.boolValue(5))
    }

    @Test
    fun `decision quota should be retained when the objective stratum changes`() {
        val reader = Cardinality(IntArray(4) { Lit.make(it, true) }, min = 0, max = 4)
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(reader)).bake()
        val objective = LinearObjective(longArrayOf(-5, -1, -1, 0), constant = 7)
        val search = CoreGuidedSearch(
            problem,
            objective,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = InputOrder, valueSelector = IndomainMin, maxDecisions = 3,
            ),
            LpSolveContext.Production,
            stratify = true,
        )

        val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {}

        val retained = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(2L, objective.evaluateLong(retained.sample))
        assertEquals(TerminationReason.BudgetExhausted, retained.reason)
    }

    // Boolean 0 excludes both others.
    private fun overlappingExclusions() = boolProblem(
        3,
        Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
        Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
    ).bake()

    @Test
    fun `weighted WCNF should preserve hard clauses and fixed cost`() {
        val doc = Dimacs.parseWcnf("p wcnf 2 4 20\n20 -1 -2 0\n5 1 0\n3 2 0\n2 0\n")
        val shape = com.eignex.klause.solver.source.SourceSetup.prepare(
            com.eignex.klause.solver.source.SourceSetupRequest(
                com.eignex.klause.solver.source.SourceAttachment(doc),
                com.eignex.klause.solver.plan.ExecutionOperation.OPTIMIZE,
                com.eignex.klause.solver.plan.FiniteEngine.BACKTRACK,
            ),
        ).finiteShape()
        val objective = requireNotNull(shape.linearObjective)

        val optimal = solveToOptimum(shape.problem.bake(), objective)

        assertTrue(optimal.sample.boolValue(0))
        assertFalse(optimal.sample.boolValue(1))
        assertEquals(5L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `normalized OPB should preserve complemented objective constants`() {
        val doc = Opb.parse("min: +5 ~x1 +3 ~x2 ;\n+1 x1 +1 x2 <= 1 ;\n")
        val ready = assertIs<com.eignex.klause.solver.source.DeferredSourceOutcome.Ready>(
            doc.prepare(com.eignex.klause.config.KlauseConfig.current.problemSettings()),
        )
        val problem = assertIs<Problem>(ready.attachment.originalSource)
        val objective = requireNotNull(ready.objective)

        val optimal = solveToOptimum(problem.bake(), objective)

        assertTrue(optimal.sample.boolValue(0))
        assertFalse(optimal.sample.boolValue(1))
        assertEquals(3L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `wide objective equality should retain exact weights`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
        ).bake()
        val objective = LinearObjective(longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE))
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {}

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals("18446744073709551614", objective.evaluateExact(optimal.sample).num.toString())
        assertEquals(objective.evaluateExact(optimal.sample), search.lowerBound)
    }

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
    fun `hard infeasibility should not be relaxed as an objective core`() {
        val problem = boolProblem(
            1,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, false))),
        ).bake()

        val result = CoreGuidedSolver(problem, LpSolveContext.Production)
            .minimize(LinearObjective(longArrayOf(5)), BacktrackParams(randomSeed = 0L))

        assertIs<MinimizeResult.Infeasible>(result)
    }

    // Collects every published lower bound in `floors`.
    private fun recordingSearch(problem: BakedProblem, objective: LinearObjective, floors: MutableList<Double>) =
        CoreGuidedSearch(
            problem,
            objective,
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { floors += it }),
            LpSolveContext.Production,
        )

    @Test
    fun `integer costs should charge overlapping pair cores once to the attained floor`() {
        val floors = mutableListOf<Double>()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val search = recordingSearch(pairCover().bake(), objective, floors)

        val result = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        assertEquals(listOf(3.0, 6.0), floors)
        assertEquals(6L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `negative integer costs should charge signed value gaps from the root maximum`() {
        val problem = intProblem(
            Linear(longArrayOf(1, 6), intArrayOf(0, 1), LinearOp.LE, 9),
            intDomainFromSurvivors(longArrayOf(0, 3, 8)), IntDomain(0, 1),
        ).bake()
        val floors = mutableListOf<Double>()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2, -7), constant = 4)
        val search = recordingSearch(problem, objective, floors)

        val result = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        assertEquals(listOf(-12.0), floors)
        assertEquals(8L, result.sample.intValue(0))
        assertEquals(-12L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `caller integer pins should scope the integer cost optimum`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = mapOf(0 to 8L)))
        val search = CoreGuidedSearch(pairCover().bake(), objective, params, LpSolveContext.Production)

        val result = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        assertEquals(8L, result.sample.intValue(0))
        assertEquals(11L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `infeasibility found by search should not end as an integer cost bound`() {
        val problem = intProblem(
            Array(3) { intDomainFromSurvivors(longArrayOf(0, 3)) },
            Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0),
            Linear(longArrayOf(1, -1), intArrayOf(0, 2), LinearOp.NE, 0),
            Linear(longArrayOf(1, -1), intArrayOf(1, 2), LinearOp.NE, 0),
        ).bake()

        val result = CoreGuidedSolver(problem, LpSolveContext.Production).minimize(
            LinearObjective(intCoefficients = longArrayOf(1, 1, 1)),
            BacktrackParams(randomSeed = 0L),
        )

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `integer costs should be admitted only on exact models and stay out of curated eligibility`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val approximate = pairCover().withSourceSemantics(
            SourceSemantics(
                SourceFormat.IR,
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ofLong(1)),
            ).resolve(),
        )

        assertTrue(CoreGuidedSearch.admits(pairCover().bake(), objective))
        assertFalse(CoreGuidedSearch.eligible(pairCover().bake(), objective))
        assertFalse(CoreGuidedSearch.admits(approximate.bake(), objective))
    }

    @Test
    fun `scalar proofs should count integer cost magnitude`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(-3, 2)), emptyList()).bake()

        assertTrue(CoreGuidedSearch.scalarProofs(problem, LinearObjective(intCoefficients = longArrayOf(1L shl 51))))
        assertFalse(CoreGuidedSearch.scalarProofs(problem, LinearObjective(intCoefficients = longArrayOf(1L shl 52))))
    }

    @Test
    fun `scalar proofs should count Boolean cost magnitude without overflow`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        val limit = 1L shl 53

        assertTrue(CoreGuidedSearch.scalarProofs(problem, LinearObjective(longArrayOf(-limit))))
        assertFalse(CoreGuidedSearch.scalarProofs(problem, LinearObjective(longArrayOf(-limit), constant = 1)))
        assertFalse(CoreGuidedSearch.scalarProofs(problem, LinearObjective(longArrayOf(Long.MIN_VALUE))))
    }

    @Test
    fun `core search should still find a strictly better optimum below an external objective bound`() {
        val source = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )).bake()
        val objective = LinearObjective(longArrayOf(1, 1, 1))
        val search = CoreGuidedSearch(
            source,
            objective,
            BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 3.0 }),
            LpSolveContext.Production,
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(2L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `projected SAT candidates should publish to improvedSolutionSink with original coordinates`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        ).bake()
        val objective = LinearObjective(longArrayOf(5, 1, 1))
        val published = ArrayList<Pair<Int, Double>>()
        val search = CoreGuidedSearch(
            source,
            objective,
            BacktrackParams(randomSeed = 0L, improvedSolutionSink = { sample, value ->
                published += sample.numBoolVars to value
            }),
            LpSolveContext.Production,
            stratify = true,
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(2L, objective.evaluateLong(optimal.sample))
        assertTrue(published.isNotEmpty())
        assertTrue(published.all { (vars, _) -> vars == source.numBoolVars })
        assertEquals(2.0, published.last().second)
    }

    @Test
    fun `core queries should export only original variable clauses valid for the unconditioned base model`() {
        for (conditional in listOf(false, true)) {
            for (native in listOf(false, true)) {
                val base = repeatedQueryProblem(conditional = conditional)
                val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
                val exported = ArrayList<SharedClause>()
                var sawAugmented = false
                val exchange = object : ClauseExchange {
                    private fun drain(session: PropagationSession) {
                        if (session.numBoolVars > base.numBoolVars) {
                            sawAugmented = true
                            // Inject both an auxiliary-variable clause and a permanent clause to prove the query
                            // boundary withholds both even if an unconfigured exchange asks for them.
                            val aux = base.numBoolVars
                            session.addLearnedClause(
                                Clause(intArrayOf(Lit.make(0, true), Lit.make(aux, true))),
                                lbd = 2,
                            )
                            session.addLearnedClause(
                                Clause(intArrayOf(Lit.make(0, false), Lit.make(3, false))),
                                lbd = 1,
                                permanent = true,
                            )
                        }
                        exported += checkNotNull(
                            session.exportGlueClausesBounded(
                                maxLbd = 4,
                                maxLen = 8,
                                skipPermanent = false,
                                cancelled = { false },
                            ),
                        )
                    }

                    override fun onRestart(session: PropagationSession) = drain(session)
                    override fun onSearchEnd(session: PropagationSession) = drain(session)
                    override fun onSearchClose(session: PropagationSession) = drain(session)
                    override fun publishGlobal(clause: SharedClause) {
                        exported += clause
                    }
                }
                val params = inputOrderParams().copy(nativeSat = native, clauseExchange = exchange)
                val search = CoreGuidedSearch(base, objective, params, LpSolveContext.Production, stratify = false)

                val optimal = assertIs<MinimizeResult.Optimal>(
                    search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
                )

                assertEquals(1.0, optimal.objective)
                assertTrue(sawAugmented)
                assertTrue(exported.isNotEmpty(), "conditional=$conditional native=$native")
                assertTrue(
                    exported.all { clause -> clause.boolLits.all { Lit.variable(it) < base.numBoolVars } },
                    "leaked auxiliary bool var in $exported",
                )
                assertAllExportedClausesSatisfied(
                    exported,
                    optimal.sample.bools,
                    booleanArrayOf(true, false, false, false, true, false, false, false),
                )
            }
        }
    }

    @Test
    fun `core queries should import peer clauses from the shared exchange`() {
        for (native in listOf(false, true)) {
            val base = repeatedQueryProblem(conditional = false)
            val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
            val peerClause = SharedClause(intArrayOf(Lit.make(3, true), Lit.make(4, true)), LongArray(0), lbd = 2)
            var imported = 0
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) = Unit
                override fun onSearchStart(session: PropagationSession) {
                    if (session.tryImportClause(peerClause, origin = 7)) imported++
                }
            }
            val baseParams = inputOrderParams().copy(nativeSat = native)
            val withImport = CoreGuidedSearch(
                base, objective, baseParams.copy(clauseExchange = exchange), LpSolveContext.Production,
            )
            val control = CoreGuidedSearch(base, objective, baseParams, LpSolveContext.Production)

            val sharedResult = assertIs<MinimizeResult.Optimal>(
                withImport.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
            )
            val controlResult = assertIs<MinimizeResult.Optimal>(
                control.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
            )

            assertEquals(controlResult.objective, sharedResult.objective)
            assertTrue(imported > 0)
            assertTrue(withImport.stats.search.nodes.sum < control.stats.search.nodes.sum)
        }
    }

    @Test
    fun `soft literal hardening proves optimality on hardened unsat rather than infeasibility`() {
        val clauses = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )
        val problem = Problem(3, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(longArrayOf(10, 3, 2))
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(5L, objective.evaluateLong(optimal.sample))
        assertEquals("5", optimal.stats.coreGuided.lowerBound.toString())
        assertFalse(optimal.sample.boolValue(0))
        assertTrue(optimal.sample.boolValue(1) && optimal.sample.boolValue(2))
    }

    @Test
    fun `hardening conditioned cores withhold clause exports that could reject valid source witnesses`() {
        // Base model allows (x0=true, x1=x2=x3=false) with cost 10. Hardening x0=false extracts core {x1, x2}
        // of weight 2, flushes `x1 OR x2`, and then tree search under `x1 OR x2` derives `x3=true` without `x0`.
        // Exported clauses must stay satisfied by the valid base witness (x0=true, x1=x2=x3=false).
        val factors = buildList<Factor> {
            add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))))
            for (signs in 0..3) {
                add(Clause(intArrayOf(
                    Lit.make(1, false), Lit.make(3, true),
                    Lit.make(4, signs and 1 == 0), Lit.make(5, signs and 2 == 0),
                )))
                add(Clause(intArrayOf(
                    Lit.make(2, false), Lit.make(3, true),
                    Lit.make(4, signs and 1 == 0), Lit.make(5, signs and 2 == 0),
                )))
            }
        }
        val base = Problem(6, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(10, 2, 2, 1, 0, 0))
        val exported = ArrayList<SharedClause>()
        val exchange = object : ClauseExchange {
            private fun drain(session: PropagationSession) {
                exported += checkNotNull(
                    session.exportGlueClausesBounded(
                        maxLbd = 4,
                        maxLen = 8,
                        skipPermanent = false,
                        cancelled = { false },
                    ),
                )
            }

            override fun onRestart(session: PropagationSession) = drain(session)
            override fun onSearchEnd(session: PropagationSession) = drain(session)
            override fun onSearchClose(session: PropagationSession) = drain(session)
            override fun publishGlobal(clause: SharedClause) {
                exported += clause
            }
        }
        val params = inputOrderParams().copy(clauseExchange = exchange)
        val search = CoreGuidedSearch(base, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(3L, objective.evaluateLong(optimal.sample))
        assertAllExportedClausesSatisfied(
            exported,
            optimal.sample.bools,
            booleanArrayOf(true, false, false, false, false, false),
        )
    }

    @Test
    fun `geometric stratification steps across dense distinct weights to exact optimum`() {
        val clauses = Array<Factor>(10) { i ->
            Clause(intArrayOf(Lit.make(2 * i, true), Lit.make(2 * i + 1, true)))
        }
        val weights = LongArray(20) { (it + 1).toLong() }
        val problem = Problem(20, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(weights)
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        val expected = (0 until 10).sumOf { (2 * it + 1).toLong() }
        assertEquals(expected, objective.evaluateLong(optimal.sample))
        assertEquals(expected.toString(), optimal.stats.coreGuided.lowerBound.toString())
    }

    @Test
    fun `productive continuation extends past initial active limit with short remainder and wide gap`() {
        val clock = TestTimeSource()
        val clauses = Array<Factor>(4) { i ->
            Clause(intArrayOf(Lit.make(2 * i, true), Lit.make(2 * i + 1, true)))
        }
        val source = Problem(8, 0, emptyArray(), clauses)
        var advanced = false
        val providers = observingHard(clauses[0]) { state ->
            if (!advanced && state.problem.numBoolVars > source.numBoolVars) {
                advanced = true
                clock += 3.seconds
            }
        }
        val search = CoreGuidedSearch(
            source.bake(providers.prepare(source)),
            LinearObjective(LongArray(8) { 1L }),
            BacktrackParams(randomSeed = 0L, nativeSat = false, objectiveBoundSupplier = { 8.0 }),
            LpSolveContext.Production,
            maximumMillis = 2_000L,
            timeSource = clock,
            continueProductive = true,
        )
        val caller = ExecutionControl.until(clock.markNow() + 6.seconds)

        val result = search.use { handle ->
            handle.runSlice(caller, Long.MAX_VALUE, -1L) {}
        }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(4.0, optimal.objective)
        assertTrue(advanced)
    }

    private fun assertAllExportedClausesSatisfied(exported: List<SharedClause>, vararg witnesses: BooleanArray) {
        for (witness in witnesses) {
            for (shared in exported) {
                assertTrue(
                    shared.boolLits.any { lit -> witness[Lit.variable(lit)] == Lit.isPositive(lit) },
                    "exported clause ${shared.boolLits.toList()} refuted witness ${witness.toList()}",
                )
            }
        }
    }

    private fun pairCover(numBoolVars: Int = 0, channels: List<Factor> = emptyList()) = intProblem(
        arrayOf(
            intDomainFromSurvivors(longArrayOf(0, 3, 8)),
            intDomainFromSurvivors(longArrayOf(0, 3, 10)),
            intDomainFromSurvivors(longArrayOf(0, 3, 11)),
        ),
        Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
        Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 3),
        Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 3),
        *channels.toTypedArray(),
        numBoolVars = numBoolVars,
    )

    @Test
    fun `slice work boundary should pause core search instead of retiring it early`() {
        val clauses = buildList {
            for (i in 0 until 6) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 6, true))))
            }
        }
        val problem = boolProblem(6, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(boolWeights = LongArray(6) { (it + 1).toLong() })
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val terminal = search.use { handle ->
            var result: MinimizeResult? = null
            var slices = 0
            while (result == null && slices < 200) {
                result = handle.runSlice(ExecutionControl.Never, sliceMillis = 60_000L, sliceNodes = 2L) {}
                slices++
            }
            result
        }

        val optimal = assertIs<MinimizeResult.Optimal>(terminal)
        assertEquals(9.0, optimal.objectiveValue)
    }

    @Test
    fun `persistent core search should grow regression selector across totalizers`() =
        assertPersistentCoreSearchGrowsSelector(RegressionVariableSelector.linUcb())

    @Test
    fun `persistent core search should grow domwdeg selector across totalizers`() =
        assertPersistentCoreSearchGrowsSelector(DomWdeg())

    private fun assertPersistentCoreSearchGrowsSelector(selector: VariableSelector) {
        val clauses = buildList {
            for (i in 0 until 6) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 6, true))))
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 2) % 6, true))))
            }
        }
        val problem = boolProblem(6, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(LongArray(6) { 1L })
        val params = BacktrackParams(randomSeed = 0L, variableSelector = selector)
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(4L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `boolean core search with explicit integer row learning should rebuild cleanly to optimum`() {
        val clauses = buildList {
            for (i in 0 until 5) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 5, true))))
            }
        }
        val problem = boolProblem(5, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(LongArray(5) { 1L })
        val params = BacktrackParams(randomSeed = 0L, integerRowLearning = true)
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(3L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `persistent core search with root probing enabled should handle incremental aux variables`() {
        val clauses = buildList {
            for (i in 0 until 6) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 6, true))))
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 2) % 6, true))))
            }
        }
        val problem = boolProblem(6, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(LongArray(6) { 1L })
        val params = BacktrackParams(
            randomSeed = 0L,
            rootSimplification = true,
            rootProbeBatch = 16,
            inprocessingInterval = 1L,
        )
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(4L, objective.evaluateLong(optimal.sample))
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

    private class ClockJumpOnDecision(private val clock: TestTimeSource) : SearchComponent {
        var interrupted = false

        override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
            if (!interrupted && context.decisionLevel > 0 && decision is SearchDecision.Bool &&
                Lit.variable(decision.literal) != 0
            ) {
                interrupted = true
                clock += 2.seconds
            }
            return ComponentResult.Consistent
        }
    }

    private fun observingHard(hard: Factor, observe: (PropagationState) -> Unit) = FactorProjectionProviders(
        propagation = PropagationProjectionProvider { factor ->
            if (factor != hard) {
                BuiltInPropagationProjectionProvider.select(factor)
            } else {
                PropagationProjection(PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.EXACT) { view ->
                    val delegate = view.propagatorProjection()
                    object : Propagator by delegate {
                        override fun propagate(state: PropagationState, factorId: Int): Boolean {
                            observe(state)
                            return delegate.propagate(state, factorId)
                        }
                    }
                }
            }
        },
    )
}
