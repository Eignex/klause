package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.threeBatchPreparation
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ResumableMinimizeTest {
    @Test
    fun `a selected source projection should keep an exactly checked completion that tolerance rejects`() {
        val problem = Problem(0, 0, emptyArray(), arrayOf<Factor>(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofLong(3L)),
                LinearOp.GE, BigFraction.ONE),
        ), numRealVars = 1, realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY)).bake(FactorProjectionProviders.default())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val params = BacktrackParams(randomSeed = 0L, toleranceCheck = FiniteSourceAcceptance({ false }, true))

        val result = BacktrackSolver.withLp(problem).resumable(objective, params).use { search ->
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
        val component = threeBatchPreparation { batches++ }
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
            val params = BacktrackParams(
                randomSeed = 62L, relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true)),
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
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = false)),
            objectiveBoundSupplier = { 5.0 },
            pooledIncumbents = pooledFive(),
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
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = false)),
            objectiveBoundSupplier = { 5.0 },
            pooledIncumbents = pooledFive(),
        )
        val offers = mutableListOf<Double>()

        BacktrackSolver(problem).resumable(objective, params).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { offers += it.objective }
        }

        assertEquals(listOf(5.0, 0.0), offers)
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
        val problem = intProblem(
            arrayOf(
                IntDomain(0L, 1L), IntDomain(0L, 1L), IntDomain(0L, 1L),
                IntDomain(1L, 2L), IntDomain(1L, 2L), IntDomain(1L, 2L), IntDomain(0L, 3L),
            ),
            Diffn(intArrayOf(0, 1, 2), intArrayOf(3, 4, 5), longArrayOf(2, 2, 2), longArrayOf(1, 1, 1)),
            Linear(longArrayOf(1, -1), intArrayOf(6, 0), LinearOp.GE, 2L),
            Linear(longArrayOf(1, -1), intArrayOf(6, 1), LinearOp.GE, 2L),
            Linear(longArrayOf(1, -1), intArrayOf(6, 2), LinearOp.GE, 2L),
        )

        val result = BacktrackSolver(problem.bake()).minimize(
            LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 0, 0, 0, 1)),
            BacktrackParams(
                randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = LpConfig.OFF), maxDecisions = 0L,
            ),
        )

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `an unfunded native cap continuation should allow resumable minimize to progress`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(4, 6)))).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L, 1L, 1L))
        val seedParams = nativeCapParams(maxLearned = 1, work = 128L, tiered = true)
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
        val result = ResumableMinimize(BacktrackSolver(problem), objective, observed).use { it.runUnitSlices(32) }

        assertTrue(pendingAtBranch)
        assertIs<MinimizeResult.Optimal>(result)
    }

    @Test
    fun `minimization with two unread Booleans and a continuous objective should prove optimal`() {
        val problem = realProblem(
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 4L),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(-1.0, -1.0), intArrayOf(0, 1), LinearOp.LE, -1L),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, -1.0), intArrayOf(0, 1), LinearOp.EQ, 0L),
            numBoolVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0))

        val result = BacktrackSolver.withLp(problem).minimize(
            objective,
            BacktrackParams(randomSeed = 0L, maxDecisions = 500L),
        )

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.5, optimal.objective, 1e-6)
    }

    @Test
    fun `minimization with two unread Booleans and an infeasible continuous part should prove infeasible`() {
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 2L),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.LE, 1L),
            numBoolVars = 2,
            intDomains = emptyArray(),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))

        val result = BacktrackSolver.withLp(problem).minimize(
            objective,
            BacktrackParams(randomSeed = 0L, maxDecisions = 500L),
        )

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `all solutions enumeration should still distinguish unread Booleans`() {
        val problem = boolProblem(2).bake()

        val models = BacktrackSolver(problem).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertEquals(4, models.size)
        assertEquals(
            setOf(false to false, false to true, true to false, true to true),
            models.map { it.boolValue(0) to it.boolValue(1) }.toSet(),
        )
    }

    private fun nativeCapParams(maxLearned: Int, work: Long, tiered: Boolean) = BacktrackParams(
        nativeSat = true,
        pbLearning = false,
        randomSeed = 1L,
        maxLearnedClauses = maxLearned,
        learnedMemoryWork = work,
        learnedMemoryScratchBytes = 64L,
        tieredLearnedDb = tiered,
        relaxation = LpBacktrackConfig(lpConfig = LpConfig.OFF),
    )

    private fun ResumableMinimize.runUnitSlices(limit: Int): MinimizeResult {
        repeat(limit) {
            val done = runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {}
            if (done != null) return done
        }
        error("no verdict within $limit slices")
    }
}

private fun pooledFive() = IncumbentExchange.minimizing<Sample>().apply {
    offer(Sample(BooleanArray(0), longArrayOf(5L)), 5.0)
}
