package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.EngineConstruction
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

internal class UnresolvedRealLeafFixture(val withIncumbent: Boolean) {
    val problem = Problem(
        numBoolVars = 0,
        numIntVars = if (withIncumbent) 1 else 0,
        intDomains = if (withIncumbent) arrayOf(IntDomain(0L, 1L)) else emptyArray(),
        factors = arrayOf(
            Linear(
                if (withIncumbent) longArrayOf(1L) else longArrayOf(),
                if (withIncumbent) intArrayOf(0) else intArrayOf(),
                doubleArrayOf(2.0),
                intArrayOf(0),
                LinearOp.EQ,
                if (withIncumbent) 2L else 1L,
            ),
        ),
        numRealVars = 1,
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(1.0),
    ).bake()
    val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
    var opened = 0
    var closed = 0
    var persistentOpened = 0
    var persistentClosed = 0
    var visited = 0
    val factory = RecordingLpEngineFactory(persistentEngineFactory { request ->
        val delegate = request.production()
        val leaf = request.iterationLimit == 0 && request.workLimit == 0L
        persistentOpened++
        if (leaf) opened++
        object : PersistentLpSolver by delegate {
            override fun solve(warm: Basis?): FloatLpResult? {
                if (leaf) visited++
                return delegate.solve(warm)
            }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                if (leaf) visited++
                return delegate.resolveBounds(allowance)
            }

            override fun close() {
                persistentClosed++
                if (leaf) closed++
                delegate.close()
            }
        }
    })
    var acceptProof: (Int, LpCertifier) -> Boolean = { leaf, _ -> withIncumbent && leaf == 1 }
    val attempts = ArrayList<Pair<Int, Boolean>>()
    val context = LpSolveContext(
        factory,
        object : LpCertificationPolicy {
            override fun accepts(certifier: LpCertifier, successful: Boolean): Boolean {
                val leaf = visited
                attempts += leaf to successful
                return successful && acceptProof(leaf, certifier)
            }
        },
    )
    val solver = BacktrackSolver(problem, context)
    val params = BacktrackParams(
        randomSeed = 0L,
        valueSelector = IndomainMin,
        lpPlan = LpPlan(componentSplit = false),
    )

    fun assertVisitedLeaves(ownersReleased: Boolean = true) {
        val primaryLeaves = if (withIncumbent) 2 else 1
        assertTrue(visited in primaryLeaves..2 * primaryLeaves)
        assertEquals(0, factory.calls.count { it.kind == EngineConstruction.GENERAL })
        assertTrue(attempts.any { it.first == (if (withIncumbent) 2 else 1) && it.second })
        assertEquals(if (ownersReleased) opened else 0, closed)
    }

    fun assertIncumbent(sample: Sample) {
        assertEquals(0L, sample.ints.single())
        assertEquals(1.0, sample.reals.single())
        assertEquals(2.0, sample.ints.single() + 2.0 * sample.reals.single())
        assertTrue(sample.reals.single() in 0.0..1.0)
        assertTrue(0.5 < objective.evaluate(sample))
    }
}

internal object FiniteCutoffKnapsackFixture {
    val weights = intArrayOf(6, 3)
    val profits = longArrayOf(7, 8)
    val problem = intProblem(
        Linear(weights.copyOf(), IntArray(weights.size) { it }, LinearOp.LE, 25),
        *Array(weights.size) { IntDomain(0, 1) },
    ).bake()
    val objective = LinearObjective(intCoefficients = LongArray(profits.size) { -profits[it] }, constant = 11L)
    val params = BacktrackParams(
        randomSeed = 62L,
        lubyRestartBase = 1,
        lpPlan = LpPlan(bounding = true, boundEvery = 1, rootMaxWork = 1L),
    )

    fun sourceCost(mask: Int): Long = 11L - profits.indices.sumOf { if (mask and (1 shl it) != 0) profits[it] else 0L }

    fun improvingMasks(cutoff: Long, firstValue: Long? = null): List<Int> =
        (0 until (1 shl weights.size)).filter { mask ->
            (firstValue == null || (mask and 1).toLong() == firstValue) &&
                weights.indices.sumOf { if (mask and (1 shl it) != 0) weights[it] else 0 } <= 25 &&
                sourceCost(mask) < cutoff
        }
}

class ResumableMinimizeTest {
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
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)))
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
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0))).bake()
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
        var observed: PropagationSession? = null
        val values = ArrayList<Boolean?>()
        val attempts = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                values += observed?.boolValue(0)
            }
        }

        weightedCoverMinimize(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder,
            valueSelector = IndomainMax, objectiveBoundSupplier = { 3.0 }, sharedIncumbents = shared,
            branchObserver = attempts, clauseExchange = onSearchStart { observed = it }))

        assertTrue(values.isNotEmpty() && values.all { it == false }, "$values")
    }

    @Test
    fun `an all-Boolean objective should reach its optimum through the cutoff row`() {
        val result = weightedCoverMinimize(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder,
            valueSelector = IndomainMax))

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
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
        var observed: PropagationSession? = null
        val values = ArrayList<Boolean?>()
        val attempts = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                values += observed?.boolValue(0)
            }
        }

        val result = BacktrackSolver(clausalCover()).minimize(LinearObjective(longArrayOf(5, 1, 1, 1)),
            BacktrackParams(randomSeed = 0L, nativeSat = true, variableSelector = InputOrder,
                valueSelector = IndomainMax, objectiveBoundSupplier = { 3.0 }, sharedIncumbents = shared,
                branchObserver = attempts, clauseExchange = onSearchStart { observed = it }))

        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(values.isNotEmpty() && values.all { it == false }, "$values")
    }

    @Test
    fun `a rebindable native search should hold a heavy Boolean term at its cheaper value at its root`() {
        var observed: PropagationSession? = null
        val values = ArrayList<Boolean?>()
        val attempts = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                values += observed?.boolValue(0)
            }
        }
        val params = BacktrackParams(randomSeed = 0L, nativeSat = true, variableSelector = InputOrder,
            valueSelector = IndomainMax, objectiveBoundSupplier = { 3.0 }, branchObserver = attempts,
            clauseExchange = onSearchStart { observed = it })

        val result = ResumableMinimize(BacktrackSolver(clausalCover()), LinearObjective(longArrayOf(5, 1, 1, 1)),
            params, pausable = false, rebindable = true).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }

        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(values.isNotEmpty() && values.all { it == false }, "$values")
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
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)))
        return BacktrackSolver(problem.bake()).minimize(LinearObjective(intCoefficients = longArrayOf(1, 1)), params)
    }

    @Test
    fun `a selected source projection should keep an exactly checked completion that tolerance rejects`() {
        val problem = Problem(0, 0, emptyArray(), arrayOf<Factor>(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofLong(3L)),
                LinearOp.GE, BigFraction.ONE),
        ), numRealVars = 1, realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY)).bake(FactorProjectionProviders.Default)
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val params = BacktrackParams(randomSeed = 0L, toleranceCheck = FiniteSourceAcceptance({ false }, true),
            lpPlan = LpPlan(componentSplit = false))

        val result = BacktrackSolver(problem).resumable(objective, params).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 50_000L) { }
        }

        val unbounded = assertIs<MinimizeResult.Unbounded>(result)
        assertTrue(assertNotNull(unbounded.sample.exactReals).single() * BigFraction.ofLong(3L) >= BigFraction.ONE)
    }

    @Test
    fun `closing an abandoned improvement stream should release additional peers`() {
        val closed = ArrayList<Int>()
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())
        val stream = solver.openImprovements(
            LinearObjective(boolWeights = longArrayOf(-1, -1)),
            BacktrackParams(randomSeed = 0L, componentFactory = {
                List(2) { index ->
                    object : com.eignex.klause.solver.search.SearchComponent, AutoCloseable {
                        override fun close() {
                            closed += index
                        }
                    }
                }
            }),
        )
        assertTrue(stream.hasNext())
        stream.next()

        stream.close()
        stream.close()

        assertEquals(listOf(1, 0), closed)
    }

    @Test
    fun `a Boolean objective should retain component preparation before publishing`() {
        var batches = 0
        val component = object : PreparingSearchComponent {
            override fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?> = sequence {
                repeat(3) {
                    batches++
                    yield(null)
                }
                yield(ComponentResult.Consistent)
            }.iterator()
        }
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1))
        val search = BacktrackSolver(problem).resumable(
            objective,
            BacktrackParams(randomSeed = 0L, componentFactory = { listOf(component) }),
        )
        assertEquals(0, batches)
        assertTrue(search.preparationPending)

        var result: MinimizeResult? = null
        search.use {
            while (result == null) {
                result = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {
                    assertEquals(3, batches)
                }
            }
        }

        assertEquals(0.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(3, batches)
    }

    @Test
    fun `optimization should deliver successful deductions to its finite selector`() {
        val deductions = ArrayList<PropagationResult.Implied>()
        val base = com.eignex.klause.backtrack.selector.InputOrder
        val selector = object : VariableSelector by base {
            override fun fresh(): VariableSelector = this
            override fun onPropagation(implied: PropagationResult.Implied) {
                deductions += implied
            }
        }
        val problem = boolProblem(2, Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))))

        val result = BacktrackSolver(problem.bake()).minimize(
            LinearObjective(boolWeights = longArrayOf(-1, 0)),
            BacktrackParams(randomSeed = 0L, variableSelector = selector, valueSelector = IndomainMax),
        )

        assertIs<MinimizeResult.Optimal>(result)
        assertTrue(deductions.any { it.boolValueOrNull(1) == true })
        assertTrue(result.stats.search.propagations.sum > 0.0)
    }

    @Test
    fun `rebind should prove the same optimum after an exhausted fragment`() {
        val objective = LinearObjective(boolWeights = longArrayOf(-1L))
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())

        ResumableMinimize(solver, objective,
            BacktrackParams(randomSeed = 0L), pausable = false, rebindable = true).use { search ->
            repeat(3) {
                if (it > 0) search.rebind(Assumptions.None, 100L)
                val result = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, 1000L, 100L) {},
                )
                assertEquals(-1.0, result.objective)
            }
        }
    }

    @Test
    fun `rebind should preserve a restricted optimum after LP bounding`() {
        val weights = intArrayOf(6, 7, 2, 3, 5, 9, 4, 3, 4)
        val profits = longArrayOf(7, 5, 4, 3, 8, 6, 5, 8, 6)
        val problem = intProblem(
            Linear(weights.copyOf(), IntArray(weights.size) { it }, LinearOp.LE, 25),
            *Array(weights.size) { IntDomain(0, 1) },
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(profits.size) { -profits[it] })
        val params = BacktrackParams(
            cancellation = object : ExecutionControl() {
                override val workScheduled = true
            },
            randomSeed = 62L,
            lubyRestartBase = 1,
            lpPlan = LpPlan(bounding = true, boundEvery = 1, rootMaxWork = 100_000L),
        )

        ResumableMinimize(BacktrackSolver(problem), objective, params, rebindable = true).use { search ->
            val initialResult = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 100000L) {}
            val initial = assertIs<MinimizeResult.Optimal>(
                initialResult,
                if (initialResult == null) {
                    "initial slice: work=${search.work}, root=${search.stats.lp.rootWorkOps.sum}, " +
                        "node=${search.stats.lp.workOps.sum}, overhead=${search.stats.lp.overheadOps.sum}, " +
                        "bound=${search.stats.lp.rootBound}, spent=${search.stats.lp.workAllowanceSpent}"
                } else null,
            )
            assertEquals(-38.0, initial.objective)
            assertTrue(initial.stats.lp.rootBound.isFinite())

            search.rebind(Assumptions.None.withInt(0, 0), 100000L)
            val restrictedResult = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 100000L) {}
            val restricted = assertIs<MinimizeResult.Optimal>(
                restrictedResult,
                if (restrictedResult == null) {
                    "restricted slice: work=${search.work}, root=${search.stats.lp.rootWorkOps.sum}, " +
                        "node=${search.stats.lp.workOps.sum}, overhead=${search.stats.lp.overheadOps.sum}, " +
                        "bound=${search.stats.lp.rootBound}, spent=${search.stats.lp.workAllowanceSpent}"
                } else null,
            )
            assertEquals(-36.0, restricted.objective)
            assertEquals(0L, restricted.sample.ints[0])
            assertTrue(weights.indices.sumOf { weights[it] * restricted.sample.ints[it] } <= 25L)
            assertEquals(-36L, objective.evaluateLong(restricted.sample))
        }
    }

    @Test
    fun `an expired slice clock should not weaken the root bound`() {
        val weights = intArrayOf(6, 7, 2, 3, 5, 9, 4, 3, 4)
        val profits = longArrayOf(7, 5, 4, 3, 8, 6, 5, 8, 6)
        val problem = Problem(0, weights.size, Array(weights.size) { IntDomain(0, 1) },
            arrayOf(Linear(weights.copyOf(), IntArray(weights.size) { it }, LinearOp.LE, 25))).bake()
        val objective = LinearObjective(intCoefficients = LongArray(profits.size) { -profits[it] })

        val bounds = listOf(0L, Long.MAX_VALUE).map { sliceMillis ->
            var first: Double? = null
            val params = BacktrackParams(randomSeed = 62L, lpPlan = LpPlan(bounding = true),
                objectiveLowerBoundSink = { if (first == null) first = it })
            ResumableMinimize(BacktrackSolver(problem), objective, params).use { search ->
                search.runSlice(ExecutionControl.Never, sliceMillis, 100_000L) {}
            }
            first
        }

        assertNotNull(bounds[1])
        assertEquals(bounds[1], bounds[0])
    }

    @Test
    fun `retained search should revalidate a pooled witness and tighten its first root`() {
        var firstMaximum: Long? = null
        val selector = object : VariableSelector {
            override fun pick(session: PropagationSession, rng: Random): VarRef? {
                if (firstMaximum == null) firstMaximum = session.intDomain(0).max
                return SmallestDomain.pick(session, rng)
            }

            override fun fresh(): VariableSelector = this
        }
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = selector,
            valueSelector = IndomainMin,
            lpPlan = LpPlan(bounding = false),
            objectiveBoundSupplier = { 5.0 },
            pooledIncumbents = IncumbentExchange.minimizing<Sample>().apply {
                offer(Sample(BooleanArray(0), longArrayOf(5L)), 5.0)
            },
        )

        BacktrackSolver(problem).resumable(objective, params).use { search ->
            val result = assertIs<MinimizeResult.BestFound>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )

            assertEquals(4L, firstMaximum)
            assertEquals(0.0, result.objective)
            assertEquals(TerminationReason.SearchExhausted, result.reason)
        }
    }

    @Test
    fun `a pooled proof bound should preserve the first discovered improvement`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = SolutionGuided(IndomainMin),
            solutionPhasing = true,
            lpPlan = LpPlan(bounding = false),
            objectiveBoundSupplier = { 5.0 },
            pooledIncumbents = IncumbentExchange.minimizing<Sample>().apply {
                offer(Sample(BooleanArray(0), longArrayOf(5L)), 5.0)
            },
        )
        val offers = mutableListOf<Double>()

        BacktrackSolver(problem).resumable(objective, params).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { offers += it.objective }
        }

        assertEquals(listOf(5.0, 0.0), offers)
    }

    @Test
    fun `restarting retained search should discover its own first incumbent`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMin,
            lubyRestartBase = 10L,
            lpPlan = LpPlan(bounding = false),
            objectiveBoundSupplier = { 5.0 },
            pooledIncumbents = IncumbentExchange.minimizing<Sample>().apply {
                offer(Sample(BooleanArray(0), longArrayOf(5L)), 5.0)
            },
        )
        val offers = mutableListOf<Double>()

        BacktrackSolver(problem).resumable(objective, params).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { offers += it.objective }
        }

        assertEquals(listOf(0.0), offers)
    }

    @Test
    fun `a rebindable search should reject a starting witness equal to its cutoff`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMin,
            lpPlan = LpPlan(bounding = false),
            objectiveBoundSupplier = { 5.0 },
        )
        val offers = mutableListOf<Double>()

        ResumableMinimize(
            BacktrackSolver(problem), objective, params, rebindable = true,
            initialCandidate = Sample(BooleanArray(0), longArrayOf(5L)),
        ).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { offers += it.objective }
        }

        assertEquals(listOf(0.0), offers)
    }

    @Test
    fun `an initial candidate that violates a fractional row over integers should not be adopted`() {
        val row = Linear(intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(), LinearOp.GE, 0.75)
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(row)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))

        val result = ResumableMinimize(
            BacktrackSolver(problem), objective, BacktrackParams(randomSeed = 0L), pausable = false,
            initialCandidate = Sample(BooleanArray(0), longArrayOf(1L)),
        ).use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    // The cutoff row alone fixes no item here: only the knapsack row, which the relaxation reads, rules out
    // dropping item 0.
    @Test
    fun `finite cutoff LP fixings should preserve improving source assignments across rebind`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1) },
            arrayOf(Linear(intArrayOf(2, 5, 5), intArrayOf(0, 1, 2), LinearOp.LE, 7))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-8, -7, -6), constant = 15L)
        var observedSession: PropagationSession? = null
        val params = FiniteCutoffKnapsackFixture.params.copy(
            objectiveBoundSupplier = { 3.0 },
            clauseExchange = onSearchStart { observedSession = it },
        )

        ResumableMinimize(BacktrackSolver(problem), objective, params, pausable = false, rebindable = true).use {
            val initial = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, 1000L, 100000L) {})
            assertEquals(0.0, initial.objective)
            assertTrue(it.stats.lp.rootReducedCostFixes.sum > 0.0)
            assertEquals(1L, assertNotNull(observedSession).intDomain(0).min)

            it.rebind(Assumptions.None.withInt(1, 0), 100000L)
            val restricted = assertIs<MinimizeResult.BestFound>(
                it.runSlice(ExecutionControl.Never, 1000L, 100000L) {},
            )
            assertEquals(TerminationReason.SearchExhausted, restricted.reason)
            assertEquals(1.0, restricted.objective)
        }
    }

    @Test
    fun `a rebindable search should bound every branch attempt through its cutoff row`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0))).bake()
        val attempts = AttemptUpperBounds(0)
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            objectiveBoundSupplier = { 2.0 }, branchObserver = attempts,
            clauseExchange = attempts.exchange)

        val result = ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1)),
            params, pausable = false, rebindable = true).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }

        val found = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(0.0, found.objective)
        assertEquals(TerminationReason.SearchExhausted, found.reason)
        assertTrue(attempts.bounds.isNotEmpty() && attempts.bounds.all { it != null && it <= 1L }, "${attempts.bounds}")
    }

    @Test
    fun `a rebind should admit points no better than an earlier fragment incumbent`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0))).bake()
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            objectiveBoundSupplier = { 7.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1)), params,
            pausable = false, rebindable = true).use {
            assertEquals(0.0, assertIs<MinimizeResult.BestFound>(
                it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            ).objective)
            it.rebind(Assumptions.None.withInt(0, 2), 100_000L)
            val rebound = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {
            })

            assertEquals(4.0, rebound.objective)
            assertEquals(TerminationReason.SearchExhausted, rebound.reason)
        }
    }

    @Test
    fun `a rebind should hold the cutoff row at the conditioned root above its assumptions`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0))).bake()
        var cutoff = Double.POSITIVE_INFINITY
        val attempts = AttemptUpperBounds(0)
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            objectiveBoundSupplier = { cutoff }, branchObserver = attempts,
            clauseExchange = attempts.exchange)

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1, 1)), params,
            pausable = false, rebindable = true).use {
            assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            cutoff = 2.0
            it.rebind(Assumptions.None.withInt(2, 0), 100_000L)
            attempts.bounds.clear()
            val rebound = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {
            })

            assertEquals(0.0, rebound.objective)
            assertTrue(attempts.bounds.isNotEmpty() && attempts.bounds.all { b -> b != null && b <= 1L },
                "${attempts.bounds}")
        }
    }

    @Test
    fun `a repair cutoff that would loosen the held cutoff row should be rejected`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0))).bake()
        var exact = BigFraction.ofLong(5L)
        val params = BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 7.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1)), params,
            pausable = false, rebindable = true, exactObjectiveBoundSupplier = { exact }).use {
            assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            exact = BigFraction.ofLong(6L)
            it.rebind(Assumptions.None, 100_000L)

            assertFailsWith<IllegalArgumentException> { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }
        }
    }

    @Test
    fun `a clause learned under one neighbourhood should not constrain the next`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 3) },
            arrayOf(AllDifferent(intArrayOf(1, 2, 3), 0, 3))).bake()
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMin,
            objectiveBoundSupplier = { 6.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            params, pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withInt(0, 3), 100_000L)
            val refuted = assertIs<MinimizeResult.Unknown>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            it.rebind(Assumptions.None.withInt(0, 0).withInt(1, 0).withInt(2, 1), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(0L, 0L, 1L, 2L), found.sample.ints.toList())
        }
    }

    @Test
    fun `a clause learned on the native lane under one neighbourhood should not constrain the next`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, nativeSat = true, variableSelector = InputOrder,
            valueSelector = IndomainMin, objectiveBoundSupplier = { 5.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(longArrayOf(3, 1, 1, 1)), params,
            pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withBool(0, true), 100_000L)
            val refuted = assertIs<MinimizeResult.Unknown>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            it.rebind(Assumptions.None.withBool(0, false).withBool(1, false), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(false, false, true, true), found.sample.bools.toList())
        }
    }

    @Test
    fun `a unit learned under one neighbourhood should not hold in the next`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false))),
        )).bake()
        for (native in listOf(false, true)) {
            val params = BacktrackParams(randomSeed = 0L, nativeSat = native, variableSelector = InputOrder,
                valueSelector = IndomainMax, objectiveBoundSupplier = { Double.POSITIVE_INFINITY })

            ResumableMinimize(BacktrackSolver(problem), LinearObjective(longArrayOf(0, -1, 0)), params,
                pausable = false, rebindable = true).use {
                it.rebind(Assumptions.None.withBool(0, true), 100_000L)
                val first = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
                assertEquals(0.0, assertIs<MinimizeResult.BestFound>(first).objective)
                it.rebind(Assumptions.None.withBool(0, false), 100_000L)
                val found = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}

                assertEquals(-1.0, assertIs<MinimizeResult.BestFound>(found).objective, "nativeSat=$native")
            }
        }
    }

    @Test
    fun `a repair should reach the optimum its neighbourhood admits past a clause learned above the binding`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, false))),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, variableSelector = InputOrder,
            valueSelector = IndomainMin, objectiveBoundSupplier = { Double.POSITIVE_INFINITY })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(longArrayOf(0, 1, 5, 0)), params,
            pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withBool(0, true), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(1.0, found.objective)
            assertEquals(TerminationReason.SearchExhausted, found.reason)
        }
    }

    @Test
    fun `a repair should reach the optimum its neighbourhood admits under a cutoff over terms the binding fixes`() {
        val problem = Problem(0, 5, Array(5) { IntDomain(0, 3) }, arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(3, 4), LinearOp.GE, 3),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, variableSelector = InputOrder,
            valueSelector = IndomainMin, objectiveBoundSupplier = { 10.5 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(2, 1, 2, 1, 2)),
            params, pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withInt(0, 2), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(2L, 3L, 0L, 3L, 0L), found.sample.ints.toList())
            assertEquals(TerminationReason.SearchExhausted, found.reason)
        }
    }

    @Test
    fun `rebinding a refuted neighbourhood should report it refuted again`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 3) },
            arrayOf(AllDifferent(intArrayOf(1, 2, 3), 0, 3))).bake()
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMin,
            objectiveBoundSupplier = { 6.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            params, pausable = false, rebindable = true).use {
            repeat(2) { _ ->
                it.rebind(Assumptions.None.withInt(0, 3), 100_000L)
                val refuted = assertIs<MinimizeResult.Unknown>(
                    it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )

                assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            }
        }
    }

    @Test
    fun `a cancelled repair binding should end without an exhaustion claim`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 3) },
            arrayOf(AllDifferent(intArrayOf(1, 2, 3), 0, 3))).bake()
        var polls = 0
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = ++polls > 3
        }

        BacktrackSolver(problem).openRepair(LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.begin(Assumptions.None.withInt(0, 3), 100_000L, 6.0, stop)
            val step = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

            assertNull(step.sample)
            assertEquals(TerminationReason.Cancelled, step.reason)
        }
    }

    @Test
    fun `raw repair should reject an increasing or NaN cutoff`() {
        val fixture = FiniteCutoffKnapsackFixture
        for (invalid in listOf(5.0, Double.NaN)) {
            var cutoff = 4.0
            val params = fixture.params.copy(objectiveBoundSupplier = { cutoff })
            ResumableMinimize(
                BacktrackSolver(fixture.problem),
                fixture.objective,
                params,
                pausable = false,
                rebindable = true,
            ).use { search ->
                assertIs<MinimizeResult.BestFound>(
                    search.runSlice(ExecutionControl.Never, 1000L, 100000L) {},
                )
                cutoff = invalid
                search.rebind(Assumptions.None.withInt(0, 2), 100000L)
                assertFailsWith<IllegalArgumentException> {
                    search.runSlice(ExecutionControl.Never, 1000L, 100000L) {}
                }
            }
        }
    }

    @Test
    fun `raw repair should publish a second exact improvement with the same displayed score`() {
        val values = listOf(-9_007_199_254_740_992L, -9_007_199_254_740_993L)
        val problem = Problem(0, 1, arrayOf(IntDomain(values.min(), values.max())), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMax, objectiveBoundSupplier = { Double.POSITIVE_INFINITY },
        )

        ResumableMinimize(
            BacktrackSolver(problem),
            objective,
            params,
            pausable = false,
            rebindable = true,
        ).use { search ->
            val offers = ArrayList<Long>()
            val result = assertIs<MinimizeResult.BestFound>(
                search.runSlice(ExecutionControl.Never, 1000L, 100L) { offers += it.sample.ints.single() },
            )
            assertEquals(TerminationReason.SearchExhausted, result.reason)
            assertEquals(values, offers)
            assertEquals(values.min(), result.sample.ints.single())
        }
    }

    @Test
    fun `rebind should clear an indeterminate verdict after a resolved fragment`() {
        val fixture = UnresolvedRealLeafFixture(false)
        fixture.acceptProof = { _, _ -> false }

        ResumableMinimize(fixture.solver, fixture.objective, fixture.params, rebindable = true).use { search ->
            val first = assertIs<MinimizeResult.Unknown>(
                search.runSlice(ExecutionControl.Never, 1000L, 100L) {},
            )
            assertEquals(TerminationReason.RepresentationDeclined, first.reason)

            fixture.acceptProof = { _, _ -> true }
            search.rebind(Assumptions.None, 100L)
            val second = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, 1000L, 100L) {},
            )
            assertEquals(0.5, second.objective)
        }
        assertEquals(fixture.opened, fixture.closed)
    }

    @Test
    fun `a leaf the LP cannot decide should be passed over instead of ending the search`() {
        val fixture = UnresolvedRealLeafFixture(true)
        fixture.acceptProof = { _, _ -> false }

        fixture.solver.resumable(fixture.objective, fixture.params).use { search ->
            var terminal: MinimizeResult? = null
            while (terminal == null) {
                terminal = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = -1L) { }
            }

            assertIs<MinimizeResult.Unknown>(terminal)
        }
        fixture.assertVisitedLeaves()
    }

    @Test
    fun `cancelled optimization preparation should resume without searching partial state`() {
        val fixture = FiniteCutoffKnapsackFixture
        val factory = RecordingLpEngineFactory()
        var cancelled = false
        val params = fixture.params.copy(
            cancellation = ExecutionControl { cancelled },
            clauseExchange = onSearchStart { cancelled = true },
        )
        val solver = BacktrackSolver(fixture.problem, LpSolveContext(factory))

        solver.resumable(fixture.objective, params).use { search ->
            assertNull(search.runSlice(params.cancellation, Long.MAX_VALUE, -1L) {})
            assertEquals(0.0, search.stats.search.nodes.sum)

            cancelled = false
            assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }
    }

    @Test
    fun `cancelled one-shot optimization should return an unknown verdict`() {
        val fixture = FiniteCutoffKnapsackFixture

        val result = BacktrackSolver(fixture.problem).minimize(
            fixture.objective,
            fixture.params.copy(cancellation = ExecutionControl { true }),
        )

        assertIs<MinimizeResult.Unknown>(result)
    }

    @Test
    fun `one-shot root layout cancellation publishes an unknown terminal`() {
        val fixture = FiniteCutoffKnapsackFixture
        var cancelled = false
        val params = fixture.params.copy(
            cancellation = ExecutionControl { cancelled },
            clauseExchange = onSearchStart { cancelled = true },
            lpPlan = fixture.params.lpPlan.copy(componentOwnership = true),
        )

        val results = BacktrackSolver(fixture.problem).improvements(fixture.objective, params).toList()

        assertIs<MinimizeResult.Unknown>(results.single())
    }

    @Test
    fun `optimization should publish the strip energy floor at the root`() {
        val factors = arrayOf<Factor>(
            Diffn(IntArray(6) { it }, IntArray(6) { 6 + it }, LongArray(6) { 1L }, LongArray(6) { 1L }),
            Linear(longArrayOf(1, -1), intArrayOf(4, 0), LinearOp.GE, 1L),
            Linear(longArrayOf(1, -1), intArrayOf(4, 2), LinearOp.GE, 1L),
            Linear(longArrayOf(1, -1), intArrayOf(5, 1), LinearOp.GE, 1L),
            Linear(longArrayOf(1, -1), intArrayOf(5, 3), LinearOp.GE, 1L),
            Linear(longArrayOf(1, -1), intArrayOf(12, 4), LinearOp.EQ, 1L),
            Linear(longArrayOf(1, -1), intArrayOf(13, 5), LinearOp.EQ, 1L),
            ArrayMinMax(result = 14, xs = intArrayOf(12, 13), max = true),
        )
        val domains = Array(15) { if (it in 6 until 12) IntDomain(1L, 1L) else IntDomain(0L, 100L) }
        val problem = Problem(0, 15, domains, factors)
        val published = ArrayList<Double>()

        val result = BacktrackSolver(problem.bake()).minimize(
            LinearObjective(intCoefficients = LongArray(15) { if (it == 14) 1L else 0L }),
            BacktrackParams(randomSeed = 1L, objectiveLowerBoundSink = { published.add(it) }),
        )

        assertEquals(6.0, published.firstOrNull())
        assertEquals(6.0, result.objectiveValue)
    }

    @Test
    fun `optimization should exhaust a strip cutoff contradicted at the root`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 7,
            intDomains = arrayOf(
                IntDomain(0L, 1L), IntDomain(0L, 1L), IntDomain(0L, 1L),
                IntDomain(1L, 2L), IntDomain(1L, 2L), IntDomain(1L, 2L), IntDomain(0L, 3L),
            ),
            factors = arrayOf(
                Diffn(intArrayOf(0, 1, 2), intArrayOf(3, 4, 5), longArrayOf(2, 2, 2), longArrayOf(1, 1, 1)),
                Linear(longArrayOf(1, -1), intArrayOf(6, 0), LinearOp.GE, 2L),
                Linear(longArrayOf(1, -1), intArrayOf(6, 1), LinearOp.GE, 2L),
                Linear(longArrayOf(1, -1), intArrayOf(6, 2), LinearOp.GE, 2L),
            ),
        )

        val result = BacktrackSolver(problem.bake()).minimize(
            LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 0, 0, 0, 1)),
            BacktrackParams(randomSeed = 0L, lpConfig = LpConfig.OFF, maxDecisions = 1L),
        )

        assertEquals(0.0, assertIs<MinimizeResult.Infeasible>(result).stats.search.nodes.sum)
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

    @Test
    fun `single variable discrete optimization keeps CP clause learning active across incumbents`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(0L, 4L), IntDomain(0L, 6L), IntDomain(0L, 12L), IntDomain(0L, 24L)),
            factors = arrayOf(
                Linear(intArrayOf(2, 1, -1), intArrayOf(1, 2, 3), LinearOp.LE, 0),
                Linear(intArrayOf(2, -1), intArrayOf(1, 2), LinearOp.LE, 0),
            ),
        ).bake()
        val preparedSession = PropagationSession(problem)
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = InputOrder,
            valueSelector = IndomainMax,
            lpConfig = LpConfig.OFF,
        )
        val result = ResumableMinimize(
            BacktrackSolver(problem),
            LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, 1L)),
            params,
            pausable = false,
            preparedSession = preparedSession,
        ).use { search ->
            assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }

        val counts = preparedSession.learnedLifecycle()
        assertEquals(0.0, result.objective)
        assertEquals(0L, counts["learningModelBlockDiscards"] ?: 0L)
        assertEquals(0L, counts["learningModelBlockBackjumpDiscards"] ?: 0L)
        assertTrue(result.stats.search.learnedClauses.sum > 0.0)
    }

    @Test
    fun `a suspended native learned clause cap should finish before branching in resumable minimize`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(4, 6)))).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L, 1L, 1L))
        val capParams = BacktrackParams(
            nativeSat = true,
            pbLearning = false,
            randomSeed = 1L,
            maxLearnedClauses = 128,
            learnedMemoryWork = 64L,
            learnedMemoryScratchBytes = 64L,
            tieredLearnedDb = false,
            lpConfig = LpConfig.OFF,
        )
        var native: PropagationSession? = null
        var branched = false
        val observed = capParams.copy(
            clauseExchange = onSearchStart { session ->
                native = session
                repeat(257) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
                forgetIfOverCap(session, capParams)
                assertTrue(session.nativeCapWindowPending)
            },
            branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    val session = assertNotNull(native)
                    assertFalse(session.nativeCapWindowPending)
                    if (!branched) assertEquals(128, session.activeLearnedClauseCount)
                    branched = true
                }
            },
        )
        val result = ResumableMinimize(BacktrackSolver(problem), objective, observed).use { search ->
            var done: MinimizeResult? = null
            for (slice in 0 until 2048) {
                done = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {}
                if (done != null) break
            }
            assertNotNull(done)
        }

        assertTrue(branched)
        assertIs<MinimizeResult.Optimal>(result)
    }

    @Test
    fun `an unfunded native cap continuation should allow resumable minimize to progress`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(4, 6)))).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L, 1L, 1L))
        val seedParams = BacktrackParams(
            nativeSat = true,
            pbLearning = false,
            randomSeed = 1L,
            maxLearnedClauses = 1,
            learnedMemoryWork = 128L,
            learnedMemoryScratchBytes = 64L,
            tieredLearnedDb = true,
            lpConfig = LpConfig.OFF,
        )
        var native: PropagationSession? = null
        var pendingAtBranch = false
        val observed = seedParams.copy(
            learnedMemoryWork = 0L,
            clauseExchange = onSearchStart { session ->
                native = session
                repeat(6) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 5) }
                forgetIfOverCap(session, seedParams)
                assertTrue(session.nativeCapWindowPending)
            },
            branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    if (assertNotNull(native).nativeCapWindowPending) pendingAtBranch = true
                }
            },
        )
        val result = ResumableMinimize(BacktrackSolver(problem), objective, observed).use { search ->
            var done: MinimizeResult? = null
            for (slice in 0 until 32) {
                done = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {}
                if (done != null) break
            }
            assertNotNull(done)
        }

        assertTrue(pendingAtBranch)
        assertIs<MinimizeResult.Optimal>(result)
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

private class AttemptUpperBounds(private val variable: Int) : SearchBranchAttemptObserver {
    private var session: PropagationSession? = null
    val exchange = onSearchStart { session = it }
    val bounds = ArrayList<Long?>()

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        bounds += session?.intDomain(variable)?.max
    }
}

internal fun onSearchStart(action: (PropagationSession) -> Unit) = object : ClauseExchange {
    override fun onRestart(session: PropagationSession) = Unit
    override fun onSearchStart(session: PropagationSession) = action(session)
}
