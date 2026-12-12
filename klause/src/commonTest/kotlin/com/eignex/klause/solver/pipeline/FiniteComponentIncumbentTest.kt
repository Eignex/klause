package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class FiniteComponentIncumbentTest : RuntimeInitializedTest() {
    private val rows = listOf<Factor>(
        Linear(longArrayOf(1, 1, 1), intArrayOf(0, 1, 4), LinearOp.EQ, 7),
        Linear(longArrayOf(1, 1, 1), intArrayOf(2, 3, 4), LinearOp.EQ, 8),
    )
    private val domains = Array(6) { IntDomain(0, 5) }.also {
        it[4] = IntDomain(3, 3)
        it[5] = IntDomain(2, 6)
    }
    private val objective = LinearObjective(intCoefficients = longArrayOf(2, 2, 3, 3, 5, -3), constant = 7L)

    @Test
    fun `joined objective counts shared fixed and isolated columns once`() {
        val trial = trial(rows)

        val point = trial.offer { _, _ -> true }?.sample

        assertEquals(BigFraction.ofLong(27L), objective.evaluateExact(assertNotNull(point)))
    }

    @Test
    fun `a rejected joined point is withheld from the incumbent pool`() {
        val trial = trial(rows)
        var checked = 0

        val point = trial.offer { _, _ ->
            checked++
            false
        }?.sample

        assertEquals(1, checked)
        assertNull(point)
    }

    @Test
    fun `a finite reader joining the blocks prevents a component offer`() {
        val trial = trial(rows + AllDifferent(intArrayOf(0, 2)))

        val point = trial.offer { _, _ -> true }?.sample

        assertNull(point)
    }

    @Test
    fun `a block owning most factors and active columns declines independent search`() {
        val trial = trial(rows + Linear(longArrayOf(1, 1), intArrayOf(0, 5), LinearOp.GE, 2))

        val point = trial.offer { _, _ -> true }?.sample

        assertNull(point)
    }

    @Test
    fun `child construction waits for a sufficient preparation grant`() {
        val budget = PresolveBudget(3_200L)

        trial(rows, budget).offer { _, _ -> true }

        assertEquals(0L, budget.rootConstructionEntries)
    }

    @Test
    fun `streaming exact optimization publishes a source checked component incumbent`() {
        val options = ExecutionOptions(ExecutionOption.finiteComponentIncumbent(true))
        val published = mutableListOf<BigFraction?>()
        val streamed = mutableListOf<Pair<String, BigFraction?>>()

        solveMps(options, NodeBudget(100L), SourceExecutionCallbacks(
            onLinearSourceIncumbent = { published += it.objective },
            finite = FiniteSolveCallbacks({}, { streamed += it.workerLabel to published.lastOrNull() }),
        ))

        assertEquals("presolve/components" to BigFraction.ofLong(18L), streamed.firstOrNull())
    }

    @Test
    fun `solver dry run preserves the decision allowance on separable optimization`() {
        val options = ExecutionOptions(ExecutionOption.finiteComponentIncumbent(true),
            ExecutionOption.dryRunSolver(true))
        val nodes = NodeBudget(100L)

        solveMps(options, nodes, SourceExecutionCallbacks())

        assertEquals(0L, nodes.spent)
    }

    private fun solveMps(options: ExecutionOptions, nodes: NodeBudget, callbacks: SourceExecutionCallbacks) {
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             N COST
             E FIRST
             E SECOND
            COLUMNS
             M0 'MARKER' 'INTORG'
             X FIRST 1 COST 2
             Y FIRST 1 COST 2
             U SECOND 1 COST 3
             V SECOND 1 COST 3
             M1 'MARKER' 'INTEND'
            RHS
             B FIRST 3 SECOND 4
            BOUNDS
             UI B X 5
             UI B Y 5
             UI B U 5
             UI B V 5
            ENDATA
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toLinearSourceProblem())
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK))
        val budget = PresolveBudget(20_000_000L)

        SourceSetup.execute(
            SourceExecutionRequest(invocation, options, finiteRequest = { shape ->
                FiniteSolveRequest(
                    shape, FiniteEngine.BACKTRACK, PresolveConfig.NONE, true, false, ExecutionControl.Never,
                    presolveBudget = budget, cores = 1, executionOptions = options, randomSeed = 1, defaultArms = 1,
                    lpConfig = LpConfig.AUTO, zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                    nodeBudget = nodes, solveBudgetMillis = null, allSolutions = true, solutionCap = null,
                    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                )
            }, nodeBudget = nodes),
            callbacks,
        )
    }

    private fun trial(
        factors: List<Factor>,
        budget: PresolveBudget = PresolveBudget(20_000_000L),
    ): FiniteComponentIncumbent = FiniteComponentIncumbent(
        Problem.of(0, domains.size, domains, factors).bake(), objective, LpSolveContext.Production,
        budget, NodeBudget(100L), 1L, ExecutionControl.Never,
    )
}
