package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.boundsUpTo
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.openBounds
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class OpenPortfolioTest {
    @Test
    fun `real min max portfolio should retain an incumbent without quarantining workers`() {
        val source = Problem(0, 0, emptyArray(), arrayOf(ArrayMinMax.real(2, intArrayOf(0, 1), true)),
            numRealVars = 3, realLower = doubleArrayOf(0.0, 1.0, 0.0), realUpper = doubleArrayOf(2.0, 3.0, 3.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, 1.0))
        val request = OpenTheoryRequest(source, objective)

        val result = optimum(OpenTheoryPipeline.execute(request,
            TheoryParams(maxInstructions = 1000, randomSeed = 17), FiniteEngine.MIXED))

        val point = when (result) {
            is OpenTheoryOptimum.Optimal -> result.assignment
            is OpenTheoryOptimum.Bounded -> requireNotNull(result.incumbent)
            else -> error("expected a checked min max incumbent")
        }
        assertEquals("1", point.realValue(2))
        assertTrue(result.stats.portfolio.arms.isNotEmpty())
        assertTrue(result.stats.portfolio.arms.all { it.failure == null })
    }

    private fun openColumns(n: Int, vararg factors: Factor) = Problem(0, openBounds(n), arrayOf(*factors))

    private fun params(): TheoryParams {
        var polls = 0
        return TheoryParams(cancellation = ExecutionControl { ++polls > 1_000_000 })
    }

    private fun satisfied(execution: OpenTheoryExecution) = assertIs<OpenTheoryExecution.Satisfy>(execution).result

    private fun optimum(execution: OpenTheoryExecution) = assertIs<OpenTheoryExecution.Optimize>(execution).result

    @Test
    fun `completion should keep source identity beside a bound narrowed execution model`() {
        val original = openColumns(1, Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 7))
        val working = Problem(0, boundsUpTo(null), original.factors)
        val plan = working.prepareExecutionPlan(original, objective = null, maximize = false, preferFinite = false)
        val request = OpenTheoryRequest(
            working,
            componentPlan = requireNotNull(plan.componentPlan),
            preparedPlan = plan,
        )

        val result = satisfied(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED, cores = 4))

        assertEquals("7", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `open construction should materialize private replicas for lanes beyond its recipe count`() {
        val model = openColumns(1, Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 7))
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())

        val result = satisfied(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED, cores = 8))

        val witness = assertIs<OpenTheoryResult.Sat>(result)
        assertEquals("7", witness.assignment.intValue(0))
        assertEquals(8, witness.stats.portfolio.arms.size)
    }

    @Test
    fun `local search should find a witness of an open model no theory decides`() {
        val plan = OpenTheoryRequest(fixedProduct()).preparedPlan

        val result = satisfied(OpenTheoryPipeline.searchWithoutTheory(plan, params(), null, FiniteEngine.MIXED))

        assertEquals("12", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(2))
    }

    // The product of a column fixed to three and a column fixed to four.
    private fun fixedProduct() = openColumns(
        3,
        Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 3),
        Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 4),
        Product(0, 1, 2),
    )

    @Test
    fun `the theory arm should refute an unsatisfiable open model on one lane or several`() {
        // 2·x0 = 1 has no integer solution, which local search can never show.
        val model = openColumns(1, Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1))
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())
        for (cores in listOf(1, 4)) {
            val result = satisfied(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED, cores))

            assertIs<OpenTheoryResult.Unsat>(result, "cores=$cores")
        }
    }

    @Test
    fun `the turns of a source search should not count against the presolve of the theory`() {
        val clock = TestTimeSource()
        val started = clock.markNow()
        val slow = object : SourceSolveArm {
            override val label get() = "slow"
            override fun open(params: TheoryParams, completion: SourcePointCompletion) = object : ResumableSolve {
                override val isDone get() = false
                override val stats get() = SolveStats.EMPTY
                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult {
                    clock += 2.seconds
                    return SolveResult.Unknown(TerminationReason.BudgetExhausted, stats)
                }
            }
            override fun asksFor(
                affine: LinearObjective?,
                quadratic: QuadraticObjectiveSpec?,
                maximize: Boolean,
            ) = false
            override fun minimize(
                params: TheoryParams,
                completion: SourcePointCompletion,
                pool: SourcePool,
            ): SourceMinimization = error("satisfaction only")
            override fun restrictedTo(blocks: List<SourceColumns>, stop: ExecutionControl) = blocks.map { null }
        }
        val model = openColumns(1, Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1))
        val request = OpenTheoryRequest(model).withPresolve(
            PresolveConfig.DEFAULT,
            cancellation = ExecutionControl.phaseUntil(clock.markNow() + 1.seconds),
        )

        OpenPortfolio(model, request, params(), localSearchArms = 0, sourceArms = listOf(slow))
            .solve(ExecutionControl.Never)

        assertTrue(clock.markNow() > started && !request.presolveCancellation())
    }

    @Test
    fun `the portfolio should prove the optimum of an open model on one lane or several`() {
        // Minimize x0 + x1 with x0 ≥ 7 and x1 ≥ x0 − 2 over open columns: 7 + 5.
        val model = openColumns(
            2,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 7),
            Linear(intArrayOf(1, -1), intArrayOf(1, 0), LinearOp.GE, -2),
        )
        val request = OpenTheoryRequest(model, LinearObjective(intCoefficients = longArrayOf(1, 1)))
        for (cores in listOf(1, 4)) {
            val result = optimum(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED, cores))

            assertEquals(BigFraction.ofLong(12), assertIs<OpenTheoryOptimum.Optimal>(result, "cores=$cores").value)
        }
    }

    @Test
    fun `the descent should prove an optimum another arm found first`() {
        val model = openColumns(
            1,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 3),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 3),
        )
        val request = OpenTheoryRequest(model, LinearObjective(intCoefficients = longArrayOf(1)))

        val result = OpenTheoryPipeline.execute(
            request, params(), FiniteEngine.MIXED, sourceArms = listOf(OptimumFinder(bigIntOf(4))),
        )

        assertEquals(BigFraction.ofLong(4), assertIs<OpenTheoryOptimum.Optimal>(optimum(result)).value)
    }

    // Finds the point at [value] in its first slice and never proves anything about it.
    private class OptimumFinder(private val value: BigInt) : SourceSolveArm {
        override val label: String get() = "test/optimum"

        override fun open(params: TheoryParams, completion: SourcePointCompletion): ResumableSolve =
            error("the arm only minimizes")

        override fun asksFor(affine: LinearObjective?, quadratic: QuadraticObjectiveSpec?, maximize: Boolean) = true

        override fun restrictedTo(blocks: List<SourceColumns>, stop: ExecutionControl): List<SourceSolveArm?> =
            listOf(this)

        override fun minimize(params: TheoryParams, completion: SourcePointCompletion, pool: SourcePool) =
            object : SourceMinimization {
                private var found = false
                override val provedLimit: BigFraction? get() = null
                override var isDone = false
                    private set
                override val stats: SolveStats get() = SolveStats.EMPTY

                override fun runSlice(
                    global: ExecutionControl,
                    sliceMillis: Long,
                    sliceNodes: Long,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? {
                    if (found) {
                        isDone = true
                        return MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats)
                    }
                    found = true
                    val point = SourcePoint(emptyMap(), mapOf(0 to value), emptyMap())
                    val sample = assertIs<SourceCompletion.Completed>(completion.complete(point, global)).sample
                    onIncumbent(
                        MinimizeResult.BestFound(
                            sample, pool.reportedValueOf(sample), TerminationReason.BudgetExhausted,
                        ),
                    )
                    return null
                }

                override fun close() = completion.close()
            }
    }

    @Test
    fun `the portfolio should return all exact coordinates of a mixed satisfying witness`() {
        val wide = parseBigInt("9223372036854775808")
        val integerModel = openColumns(1, Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, wide))
        val model = Problem(
            numBoolVars = 0,
            intBounds = integerModel.intBounds,
            factors = integerModel.factors + realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())

        val result = satisfied(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED))

        val sat = assertIs<OpenTheoryResult.Sat>(result)
        assertEquals(wide.toString(), sat.assignment.intValue(0))
        assertEquals("1/3", sat.assignment.realValue(0))
    }

    @Test
    fun `local search should bound the optimum of an open model no theory decides`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 1))
        val plan = OpenTheoryRequest(fixedProduct(), objective).preparedPlan
        val params = TheoryParams(nodeBudget = NodeBudget(2_000))

        val result = optimum(OpenTheoryPipeline.searchWithoutTheory(plan, params, objective, FiniteEngine.MIXED))

        assertEquals(BigFraction.ofLong(12), assertIs<OpenTheoryOptimum.Bounded>(result).value)
    }

    @Test
    fun `open satisfaction without finite CP columns should produce a sound witness in portfolio mode`() {
        val model = realProblem(
            Linear.reified(
                Lit.make(0, true),
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(0, 1),
                doubleArrayOf(1.0, -1.0),
                LinearOp.LE,
                2.0,
            ),
            numBoolVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())

        val result = assertIs<OpenTheoryResult.Sat>(
            satisfied(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED)),
        )

        val sample = result.assignment.toSample(model)
        val exactReals = assertNotNull(sample.exactReals)
        assertEquals(exactReals[0] - exactReals[1] <= BigFraction.ofLong(2), sample.boolValue(0))
    }

    @Test
    fun `continuous only optimization should prove exact optimum in portfolio mode`() {
        val model = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 3.0),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 1.0))
        val request = OpenTheoryRequest(model, objective)

        val result = assertIs<OpenTheoryOptimum.Optimal>(
            optimum(OpenTheoryPipeline.execute(request, params(), FiniteEngine.MIXED)),
        )

        assertEquals(BigFraction.ofLong(3), result.value)
        val exactReals = assertNotNull(result.assignment.toSample(model).exactReals)
        assertEquals(BigFraction.ofLong(3), exactReals[0] + exactReals[1])
    }

    @Test
    fun `continuous objective with xor and reified rows should prove unbounded in portfolio mode`() {
        val model = realProblem(
            Linear.reified(Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 0.0),
            Linear.reified(Lit.make(1, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(-1.0, 1.0),
                LinearOp.LE, 0.0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, false)), targetParity = 0),
            Clause(intArrayOf(Lit.make(2, true))),
            numBoolVars = 3,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0))
        val request = OpenTheoryRequest(model, objective, maximize = true)

        val result = assertIs<OpenTheoryOptimum.Unbounded>(
            optimum(
                OpenTheoryPipeline.execute(
                    request,
                    TheoryParams(nodeBudget = NodeBudget(2_000), maxLeaves = 64, openWorkLimit = 100_000),
                    FiniteEngine.MIXED,
                ),
            ),
        )

        val sample = result.witness.toSample(model)
        assertTrue(sample.boolValue(2))
        assertEquals(sample.boolValue(0), sample.boolValue(1))
    }
}
