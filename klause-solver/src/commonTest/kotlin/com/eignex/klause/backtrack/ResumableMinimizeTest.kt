package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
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
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.sixVariableCover
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.threeBatchPreparation
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ResumableMinimizeTest : RuntimeInitializedTest() {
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

    @Test
    fun `gap exhaustion should retain the weakest proved bound across pruned regions`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
        )).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(10, 12, 14, 0))
        val gap = OptimalityGap(OptimalityTolerance(SemanticRational.of(bigIntOf(17))), integral = true)
        val params = BacktrackParams(
            randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, learn = true)), optimalityGap = gap,
        )

        for (numerical in listOf(false, true)) {
            val context = if (numerical) LpSolveContext(numericalDeductions = true,
                certificationPolicy = LpCertificationPolicy { _, _ -> false }) else LpSolveContext.Production

            val result = ResumableMinimize(BacktrackSolver.withLp(problem, context), objective, params,
                pausable = false,
                initialCandidate = Sample(booleanArrayOf(), longArrayOf(1, 1, 1, 1))).use {
                assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            }

            assertEquals(36.0, result.objective)
            assertEquals(22.0, result.gapBound)
        }
    }

    private fun objective() = LinearObjective(intCoefficients = LongArray(6) { (it % 4 + 1).toLong() })

    private fun handle() =
        BacktrackSolver(sixVariableCover().bake()).resumable(objective(), BacktrackParams(randomSeed = 0L))

    @Test
    fun `a local pause stops before the next shared decision`() {
        val budget = NodeBudget(1_000L)
        val pauseAt = 2L
        val search = BacktrackSolver(sixVariableCover().bake()).resumable(
            objective(), BacktrackParams(randomSeed = 0L, nodeBudget = budget),
        )

        assertIs<SlicePausableSearch>(search).use {
            val result = it.runSlice(
                SliceAllowance(
                    ExecutionControl.Never, 60_000L, 1_000L, pause = Cancellation { budget.spent >= pauseAt },
                ),
            ) { }

            assertNull(result)
            assertEquals(pauseAt, budget.spent)
            assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, 60_000L, -1L) { })
        }
    }

    @Test
    fun `successive node budgeted slices should resume instead of restart`() {
        val budget = 8L
        handle().use { search ->
            search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = budget) { }
            val afterFirst = search.stats.search.nodes.sum
            search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = budget) { }
            val afterSecond = search.stats.search.nodes.sum

            assertTrue(afterFirst > 0.0)
            assertTrue(afterSecond > afterFirst)
        }
    }

    @Test
    fun `mixed search sliced one node at a time should prove its optimum`() {
        val n = 3
        val problem = realProblem(
            Linear(LongArray(n) { 1L }, IntArray(n) { it }, doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 5L),
            intDomains = Array(n) { IntDomain(0, 2) },
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(2L, 3L, 1L),
            realCoefficients = doubleArrayOf(1.5),
        )
        val search = BacktrackSolver.withLp(problem).resumable(objective, BacktrackParams(randomSeed = 0L))

        var terminal: MinimizeResult? = null
        var slices = 0
        while (terminal == null && slices < 1000) {
            terminal = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { }
            slices++
        }
        search.close()

        assertTrue(slices > 1)
        assertEquals(6.5, assertIs<MinimizeResult.Optimal>(terminal).objective)
    }

    private fun knapsack(n: Int = 20, rows: Int = 3): Problem {
        val vars = IntArray(n) { it }
        return Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, 1) },
            factors = Array<Factor>(rows) { row ->
                Linear(LongArray(n) { ((it * 7 + row * 13) % 17 + 3).toLong() }, vars, LinearOp.LE, 4L * n + row * 7)
            },
        )
    }

    private fun knapsackLp(n: Int = 20, rows: Int = 3) = BacktrackSolver(knapsack(n, rows).bake()).resumable(
        LinearObjective(intCoefficients = LongArray(n) { -((it * 11 % 19) + 5).toLong() }),
        BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = LpConfig.AGGRESSIVE)),
    )

    @Test
    fun `LP arm should repay overspent LP work with idle slices only when work scheduled`() {
        for (workScheduled in listOf(false, true)) {
            val token = if (workScheduled) ExecutionControl.workScheduled() else ExecutionControl.Never
            knapsackLp().use { search ->
                val accounting = assertIs<SliceWorkAccounting>(search)
                var idle = 0
                var repaid = 0
                repeat(50) {
                    val before = search.stats.search.nodes.sum
                    if (search.runSlice(token, sliceMillis = 60_000, sliceNodes = 1L) { } == null) {
                        if (search.stats.search.nodes.sum == before) idle++
                        if ((accounting.repaidWork ?: 0L) > 0L) repaid++
                    }
                }
                if (workScheduled) {
                    assertTrue(idle > 0)
                    assertTrue(repaid > 0)
                } else {
                    assertEquals(0, repaid)
                }
            }
        }
    }

    @Test
    fun `single node slices should preserve the optimum and node count`() {
        val whole = handle()
        val expected = whole.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = -1L) { }
        val search = handle()
        var terminal: MinimizeResult? = null
        var slices = 0

        while (terminal == null && slices++ < 1_000) {
            terminal = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { }
        }

        assertEquals(
            assertIs<MinimizeResult.Optimal>(expected).objective,
            assertIs<MinimizeResult.Optimal>(terminal).objective,
        )
        assertEquals(whole.stats.search.nodes, search.stats.search.nodes)
    }

    @Test
    fun `root refutation should return infeasible within the first slice`() {
        val variables = 5_000
        val problem = intProblem(
            Array(variables) { IntDomain(0, 1) },
            Linear(LongArray(variables) { 1L }, IntArray(variables) { it }, LinearOp.GE, variables + 1L),
        ).bake()
        val search = BacktrackSolver(problem).resumable(LinearObjective(), BacktrackParams(randomSeed = 0L))

        val verdict = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { }

        assertIs<MinimizeResult.Infeasible>(verdict)
    }

    @Test
    fun `a slice pause while excluding a consumed model should keep the optimality proof`() {
        val problem = intProblem(
            arrayOf(IntDomain(1, 3), IntDomain(1, 3)),
            AllDifferent(intArrayOf(0, 1)),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, 2L))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = LpConfig.AUTO),
            assumptions = Assumptions.None.withInt(0, 1L),
        )
        for (pauseAt in listOf(240, 241)) {
            var polls = 0
            val search = BacktrackSolver(problem).resumable(objective, params)
            assertIs<SlicePausableSearch>(search).use {
                val first = it.runSlice(
                    SliceAllowance(
                        ExecutionControl.Never, 60_000L, -1L,
                        pause = Cancellation { ++polls >= pauseAt },
                    ),
                ) {}
                val verdict = first ?: it.runSlice(ExecutionControl.Never, 60_000L, -1L) {}
                assertEquals(2.0, assertIs<MinimizeResult.Optimal>(verdict).objective)
            }
        }
    }
}

private fun pooledFive() = IncumbentExchange.minimizing<Sample>().apply {
    offer(Sample(BooleanArray(0), longArrayOf(5L)), 5.0)
}
