package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ResumableMinimizeCutoffTest {
    @Test
    fun `a cutoff row bound admits the closest improving assignment and rejects the incumbent value`() {
        val incumbent = Sample(booleanArrayOf(true), longArrayOf(1, 2))
        val cases = listOf(
            LinearObjective(intCoefficients = longArrayOf(2, 4), constant = 3) to
                Sample(booleanArrayOf(true), longArrayOf(0, 2)),
            LinearObjective(intCoefficients = longArrayOf(3, -2)) to Sample(booleanArrayOf(true), longArrayOf(0, 1)),
            LinearObjective(longArrayOf(-5), longArrayOf(1, 2)) to Sample(booleanArrayOf(true), longArrayOf(0, 2)),
        )
        for ((objective, improving) in cases) {
            val bound = objectiveCutoffRowBound(objective, incumbent)

            assertTrue(bigIntOf(objective.evaluateLong(improving) - objective.constant) <= bound, "$objective")
            assertTrue(bigIntOf(objective.evaluateLong(incumbent) - objective.constant) > bound, "$objective")
        }
    }

    @Test
    fun `an objective term outside the problem should leave the cutoff to node pruning and reach the optimum`() {
        val problem = equalPair()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 5))

        val result = BacktrackSolver(problem.bake()).minimize(objective,
            BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMin))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.0, optimal.objective)
    }

    @Test
    fun `a shared incumbent better than the own should bound every branch attempt through the cutoff row`() {
        val shared = IncumbentSource { VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(1, 1)), 2.0, 1L) }
        val attempts = AttemptUpperBounds(0)

        val result = equalPairMinimize(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder,
            valueSelector = IndomainMax, objectiveBoundSupplier = { 2.0 }, sharedIncumbents = shared,
            branchObserver = attempts, clauseExchange = attempts.exchange))

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(attempts.bounds.isNotEmpty() && attempts.bounds.all { it != null && it <= 1L }, "${attempts.bounds}")
    }

    @Test
    fun `a shared incumbent arriving above the root should enter the cutoff row at the next root`() {
        var arrived = false
        val shared = IncumbentSource {
            if (arrived) VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(1, 1)), 2.0, 1L) else null
        }
        val laterRootBounds = ArrayList<Long?>()
        var observed: PropagationSession? = null
        val arrival = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                if (arrived && context.decisionLevel == 0) laterRootBounds += observed?.intDomain(0)?.max
                arrived = true
            }
        }

        val result = equalPairMinimize(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder,
            valueSelector = IndomainMax, lubyRestartBase = 2L, branchObserver = arrival,
            objectiveBoundSupplier = { if (arrived) 2.0 else Double.POSITIVE_INFINITY }, sharedIncumbents = shared,
            clauseExchange = onSearchStart { observed = it }))

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertEquals(1L, laterRootBounds.lastOrNull(), "$laterRootBounds")
    }

    @Test
    fun `a shared incumbent arriving above root on a single variable objective restarts and tightens the root`() {
        val problem = intProblem(
            Linear(intArrayOf(-1, -1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
            IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 8),
        ).bake()
        var arrived = false
        val shared = IncumbentSource {
            if (arrived) VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(1, 1, 2)), 2.0, 1L) else null
        }
        val laterRootBounds = ArrayList<Long?>()
        var observed: PropagationSession? = null
        val arrival = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                if (arrived && context.decisionLevel == 0) laterRootBounds += observed?.intDomain(2)?.max
                if (context.decisionLevel >= 1) arrived = true
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = InputOrder,
            valueSelector = IndomainMax,
            lubyRestartBase = 10_000L,
            branchObserver = arrival,
            objectiveBoundSupplier = { if (arrived) 2.0 else Double.POSITIVE_INFINITY },
            sharedIncumbents = shared,
            clauseExchange = onSearchStart { observed = it },
        )

        val result = BacktrackSolver(problem).minimize(LinearObjective(intCoefficients = longArrayOf(0, 0, 1)), params)

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(arrived)
        assertEquals(1L, laterRootBounds.firstOrNull(), "$laterRootBounds")
    }

    @Test
    fun `a shared incumbent arriving above root on a multi term objective restarts before the luby cadence`() {
        val problem = intProblem(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 4),
        ).bake()
        var arrived = false
        val shared = IncumbentSource {
            if (arrived) VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(1, 1, 0)), 2.0, 1L) else null
        }
        val laterRootBounds = ArrayList<Long?>()
        var observed: PropagationSession? = null
        val arrival = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                if (arrived && context.decisionLevel == 0) laterRootBounds += observed?.intDomain(0)?.max
                if (context.decisionLevel >= 1) arrived = true
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = InputOrder,
            valueSelector = IndomainMax,
            lubyRestartBase = 10_000L,
            branchObserver = arrival,
            objectiveBoundSupplier = { if (arrived) 2.0 else Double.POSITIVE_INFINITY },
            sharedIncumbents = shared,
            clauseExchange = onSearchStart { observed = it },
        )

        val result = BacktrackSolver(problem).minimize(LinearObjective(intCoefficients = longArrayOf(1, 1, 1)), params)

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(arrived)
        assertEquals(1L, laterRootBounds.firstOrNull(), "$laterRootBounds")
    }

    @Test
    fun `a search exhausted under a shared incumbent should not claim its own incumbent optimal`() {
        var arrived = false
        val shared = IncumbentSource {
            if (arrived) VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(0, 0)), 0.0, 1L) else null
        }

        val result = equalPairMinimize(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder,
            valueSelector = IndomainMax, improvedSolutionSink = { _, _ -> arrived = true }, sharedIncumbents = shared))

        val found = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(6.0, found.objective)
        assertEquals(TerminationReason.SearchExhausted, found.reason)
    }

    @Test
    fun `an optimality gap should leave the shared cutoff row at the incumbent value minus one`() {
        val problem = equalPair().bake()
        val gap = OptimalityGap(OptimalityTolerance(absolute = SemanticRational.of(bigIntOf(3), bigIntOf(1))),
            integral = true)
        val shared = IncumbentSource { VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(2, 2)), 4.0, 1L) }
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            optimalityGap = gap, objectiveBoundSupplier = { 4.0 }, sharedIncumbents = shared)

        val applied = ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1)),
            params, pausable = false).use { search ->
            assertIs<MinimizeResult.BestFound>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            search.appliedOptimalityGap
        }

        assertTrue(applied)
    }

    @Test
    fun `a shared incumbent should hold a heavy Boolean objective term at its cheaper value before any branch`() {
        val shared = IncumbentSource {
            VerifiedIncumbent(Sample(booleanArrayOf(false, true, true, true), LongArray(0)), 3.0, 1L)
        }
        val attempts = AttemptValues(0)

        weightedCoverMinimize(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder,
            valueSelector = IndomainMax, objectiveBoundSupplier = { 3.0 }, sharedIncumbents = shared,
            branchObserver = attempts, clauseExchange = attempts.exchange))

        assertTrue(attempts.values.isNotEmpty() && attempts.values.all { it == false }, "${attempts.values}")
    }

    @Test
    fun `an all-Boolean objective over clauses alone should reach its optimum on the native lane`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
        )).bake()

        val result = BacktrackSolver(problem).minimize(LinearObjective(longArrayOf(3, 1, 1)),
            BacktrackParams(randomSeed = 0L, nativeSat = true, variableSelector = InputOrder,
                valueSelector = IndomainMax))

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `a shared incumbent should hold a heavy Boolean term at its cheaper value before any native branch`() {
        val shared = IncumbentSource {
            VerifiedIncumbent(Sample(booleanArrayOf(false, true, true, true), LongArray(0)), 3.0, 1L)
        }
        val attempts = AttemptValues(0)

        val result = BacktrackSolver(clausalCover()).minimize(LinearObjective(longArrayOf(5, 1, 1, 1)),
            BacktrackParams(randomSeed = 0L, nativeSat = true, variableSelector = InputOrder,
                valueSelector = IndomainMax, objectiveBoundSupplier = { 3.0 }, sharedIncumbents = shared,
                branchObserver = attempts, clauseExchange = attempts.exchange))

        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(attempts.values.isNotEmpty() && attempts.values.all { it == false }, "${attempts.values}")
    }

    // Clauses (b0 ∨ b1 ∨ b2) and (b0 ∨ b3): under 5·b0 + b1 + b2 + b3 the optimum 2 leaves b0 false.
    private fun clausalCover() = Problem(4, 0, emptyArray(), arrayOf<Factor>(
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
        Clause(intArrayOf(Lit.make(0, true), Lit.make(3, true))),
    )).bake()

    // Minimize 5·b0 + b1 + b2 + b3 subject to 2·b0 + b1 + b2 + b3 ≥ 2; the optimum is 2.
    private fun weightedCoverMinimize(params: BacktrackParams): MinimizeResult {
        val cover = PseudoBoolean(longArrayOf(2, 1, 1, 1), IntArray(4) { Lit.make(it, true) }, PbOp.GE, 2)
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(cover)).bake()
        return BacktrackSolver(problem).minimize(LinearObjective(longArrayOf(5, 1, 1, 1)), params)
    }

    @Test
    fun `a peer component should hold the root facts a shared incumbent adds to the cutoff row before any branch`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, emptyArray())
        val shared = IncumbentSource { VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(1, 1)), 2.0, 1L) }
        val rootFacts = ArrayList<SearchDecision>()
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (context.decisionLevel == 0) rootFacts += decision
                return ComponentResult.Consistent
            }
        }

        BacktrackSolver(problem.bake()).minimize(LinearObjective(intCoefficients = longArrayOf(1, 1)),
            BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
                objectiveBoundSupplier = { 2.0 }, sharedIncumbents = shared, componentFactory = { listOf(peer) }))

        assertTrue(SearchDecision.IntAtMost(0, 1) in rootFacts)
    }

    private fun equalPairMinimize(params: BacktrackParams): MinimizeResult {
        val problem = equalPair()
        return BacktrackSolver(problem.bake()).minimize(LinearObjective(intCoefficients = longArrayOf(1, 1)), params)
    }

    @Test
    fun `a starting incumbent within the optimality gap of the root bound should be optimal with that bound`() {
        val result = gapFixtureResult(OptimalityGap(gapFixtureTolerance, integral = true))

        assertEquals(10_001.0, result.objective)
        assertEquals(10_000.0, result.gapBound)
    }

    @Test
    fun `a search without an optimality gap should close the bound exactly`() {
        val result = gapFixtureResult(null)

        assertEquals(10_000.0, result.objective)
        assertNull(result.gapBound)
    }

    @Test
    fun `a gap cutoff that moves with each improvement should report a bound that closes the last incumbent`() {
        val tenth = OptimalityTolerance(relative = SemanticRational.of(bigIntOf(1), bigIntOf(10)))

        val result = gapFixtureResult(OptimalityGap(tenth, integral = true), 100L..120L, 120L)

        // The optimum is 100; the search stops at an improved incumbent whose cutoff falls to a node bound.
        val bound = assertNotNull(result.gapBound)
        assertTrue(result.objective < 120.0 && bound <= 100.0 && result.objective - bound <= result.objective / 10,
            "${result.objective} $bound")
    }

    @Test
    fun `an incumbent ahead of the external cutoff should retain its proved exhaustion bound`() {
        val gap = OptimalityGap(gapFixtureTolerance, integral = true)
        val problem = Problem(0, 1, arrayOf(IntDomain(999_960L, 2_000_000L)), emptyArray()).bake()
        val params = BacktrackParams(randomSeed = 0L, valueSelector = IndomainMax, optimalityGap = gap,
            objectiveBoundSupplier = { 1_000_100.0 })

        val bound = ResumableMinimize(
            BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1L)), params, pausable = false,
            initialCandidate = Sample(BooleanArray(0), longArrayOf(1_000_050L)),
        ).use { search ->
            assertIs<MinimizeResult.BestFound>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            search.exhaustionBound
        }

        assertEquals(999_960.0, bound)
    }

    private val gapFixtureTolerance = OptimalityTolerance(relative = SemanticRational.of(bigIntOf(1), bigIntOf(10_000)))

    private fun gapFixtureResult(
        gap: OptimalityGap?,
        domain: LongRange = 10_000L..20_000L,
        start: Long = 10_001L,
    ): MinimizeResult.Optimal {
        val problem = Problem(0, 1, arrayOf(IntDomain(domain.first, domain.last)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(randomSeed = 0L, valueSelector = IndomainMax, optimalityGap = gap)
        return ResumableMinimize(
            BacktrackSolver(problem), objective, params, pausable = false,
            initialCandidate = Sample(BooleanArray(0), longArrayOf(start)),
        ).use { search ->
            assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }
    }
}

private class AttemptValues(private val variable: Int) : SearchBranchAttemptObserver {
    private var session: PropagationSession? = null
    val exchange = onSearchStart { session = it }
    val values = ArrayList<Boolean?>()

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        values += session?.boolValue(variable)
    }
}
