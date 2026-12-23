package com.eignex.klause.portfolio

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LocalSearchWorkerConfigTest : RuntimeInitializedTest() {

    private val weights = longArrayOf(7L, 3L, 5L, 9L, 1L, 8L, 2L, 6L, 12L, 4L, 11L, 10L)
    private val objective = LinearObjective(boolWeights = weights)

    private fun problem(): BakedProblem = Problem(
        numBoolVars = weights.size,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = arrayOf<Factor>(
            Cardinality(IntArray(weights.size) { Lit.make(it, true) }, min = 4, max = weights.size),
        ),
    ).bake()

    private fun run(
        config: WorkerConfig,
        exchange: IncumbentExchange<Sample, Double>,
        seed: Long,
        budget: Long,
    ): MinimizeResult = config.materialize(
        problem(),
        index = 0,
        armId = 0,
        seed = seed,
        lsLambda = 1.0,
        objective = objective,
        lsObjective = null,
        definitionalSweep = null,
        onEvent = null,
        pools = SharedPools(clauses = SharedClausePool(), cuts = null, solutions = exchange),
    ).use { worker ->
        worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = budget).last()
    }

    @Test
    fun `a materialized LS arm should offer its incumbents to the shared exchange`() {
        val exchange = IncumbentExchange.minimizing<Sample>()
        val result = run(LocalSearchWorkerConfig.byLabel("cbls/fixed"), exchange, seed = 1L, budget = 300L)
        val standing = assertNotNull(exchange.current())
        assertEquals(result.objectiveValue, standing.objective)
    }

    @Test
    fun `an arm entering the pool later should never report worse than the standing incumbent`() {
        val exchange = IncumbentExchange.minimizing<Sample>()
        val first = assertNotNull(run(LocalSearchWorkerConfig.byLabel("cbls/fixed"), exchange, 1L, 300L).objectiveValue)
        val second = assertNotNull(run(AlnsWorkerConfig(), exchange, 2L, 300L).objectiveValue)
        assertTrue(second <= first, "$second > $first")
        val standing = assertNotNull(exchange.current())
        assertEquals(second, standing.objective)
    }

    @Test
    fun `numerical workers should leave a refused residual undecided in a zero tolerance working model`() {
        val working = Problem(
            0, 0, emptyArray(),
            arrayOf(Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.EQ, 1)),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val check: (Sample) -> Boolean = { it.exactReals != null }
        val workers = listOf(
            LocalSearchWorkerConfig.byLabel("cbls/fixed").withNumericalCompletion().withToleranceCheck(check),
            AlnsWorkerConfig(numericalCompletion = true).withToleranceCheck(check),
        )

        for (config in workers) {
            val result = config.withNumericalLp().materialize(
                working, index = 0, armId = 0, seed = 1L, lsLambda = 1.0, objective = objective,
                lsObjective = null, definitionalSweep = null, onEvent = null, pools = null,
            ).use { worker ->
                worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = 10L).last()
            }

            assertIs<MinimizeResult.Unknown>(result, config.label)
        }
    }
}
