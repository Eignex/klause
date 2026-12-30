package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.microseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class CoreGuidedSearchBudgetTest {
    @Test
    fun `overlapping cores raise the bound before branching on unrelated variables`() {
        val problem = boolProblem(
            5,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true))),
        ).bake()
        val budget = NodeBudget(1L)
        val search = CoreGuidedSearch(
            problem, LinearObjective(longArrayOf(1, 1, 1)),
            inputOrderParams().copy(nodeBudget = budget), LpSolveContext.Production,
        )

        search.use { it.runSlice(ExecutionControl { budget.exhausted() }, Long.MAX_VALUE, -1L) {} }

        assertEquals(BigFraction.ofLong(2L), search.lowerBound)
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
}
