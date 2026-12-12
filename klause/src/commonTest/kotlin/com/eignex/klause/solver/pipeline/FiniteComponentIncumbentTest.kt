package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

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
    fun `joined mixed point preserves shared fixed and isolated Boolean costs`() {
        val objective = LinearObjective(boolWeights = longArrayOf(1, 1, 13, -3, 30, 30),
            intCoefficients = longArrayOf(2, 3), constant = 7L)
        val factors = listOf(
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(1, true), Lit.make(5, true))),
            ReifiedLinear(0, longArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
            ReifiedLinear(1, longArrayOf(1), intArrayOf(1), LinearOp.GE, 3),
        )
        val problem = Problem.of(6, 2, Array(2) { IntDomain(0, 5) }, factors).bake()
        val budget = PresolveBudget(20_000_000L)
        val trial = trial(problem, budget, objective)

        val point = trial.offer { _, _ -> true }?.sample

        assertEquals(BigFraction.ofLong(32L), objective.evaluateExact(assertNotNull(point)))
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
    fun `an improving component preserves the other incumbent coordinates`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(2, 1, 3, 3, 5, -3), constant = 7L)
        val problem = Problem.of(0, domains.size, domains, rows).bake()
        val trial = trial(problem, PresolveBudget(20_000_000L), objective)
        val incumbent = Sample(booleanArrayOf(), longArrayOf(4, 0, 2, 3, 3, 6))

        val point = assertNotNull(trial.offer(incumbent) { _, _ -> true }?.sample)

        assertEquals(listOf(0L, 4L, 2L, 3L, 3L, 6L), List(6, point::intValue))
    }

    @Test
    fun `a tied component result does not replace an incumbent`() {
        val incumbent = Sample(booleanArrayOf(), longArrayOf(4, 0, 2, 3, 3, 6))

        val point = trial(rows).offer(incumbent) { _, _ -> true }?.sample

        assertNull(point)
    }

    @Test
    fun `a tied seed limits initial preparation work`() {
        val blocks = 12
        val rows = List(blocks) { block ->
            Linear(longArrayOf(1, 1), intArrayOf(2 * block, 2 * block + 1), LinearOp.EQ, 4)
        }
        val problem = Problem.of(0, 2 * blocks, Array(2 * blocks) { IntDomain(0, 4) }, rows).bake()
        val objective = LinearObjective(intCoefficients = LongArray(2 * blocks) { 1L })
        val budget = PresolveBudget(2_000_000L)
        val trial = trial(problem, budget, objective)
        val incumbent = Sample(booleanArrayOf(), LongArray(2 * blocks) { 2L })

        trial.offer(incumbent) { _, _ -> true }

        assertTrue(budget.rootConstructionEntries > 0L)
        assertTrue(budget.spent() < 10_000L, "spent ${budget.spent()} work units")
    }

    @Test
    fun `a finite reader joining the blocks declines component admission`() {
        val problem = Problem.of(0, domains.size, domains, rows + AllDifferent(intArrayOf(0, 2))).bake()

        val layout = layout(problem, PresolveBudget(20_000_000L))

        assertNull(layout)
    }

    @Test
    fun `a block owning most factors and active columns declines independent search`() {
        val problem = Problem.of(0, domains.size, domains,
            rows + Linear(longArrayOf(1, 1), intArrayOf(0, 5), LinearOp.GE, 2)).bake()

        val layout = layout(problem, PresolveBudget(20_000_000L))

        assertNull(layout)
    }

    @Test
    fun `child construction waits for a sufficient preparation grant`() {
        val budget = PresolveBudget(3_200L)

        trial(rows, budget).offer { _, _ -> true }

        assertEquals(0L, budget.rootConstructionEntries)
    }

    @Test
    fun `component startup preserves an ordinary source checked optimum`() {
        val options = ExecutionOptions(ExecutionOption.finiteComponentIncumbent(true))
        val published = mutableListOf<BigFraction?>()
        val streamed = mutableListOf<Pair<String, BigFraction?>>()

        solveMps(options, NodeBudget(100L), SourceExecutionCallbacks(
            onLinearSourceIncumbent = { published += it.objective },
            finite = FiniteSolveCallbacks({}, { streamed += it.workerLabel to published.lastOrNull() }),
        ))

        assertEquals(BigFraction.ofLong(18L), streamed.firstOrNull()?.second)
        assertTrue(streamed.none { it.first == "search/components" })
    }

    @Test
    fun `component startup preserves original coordinates after binary substitution`() {
        val options = ExecutionOptions(ExecutionOption.finiteComponentIncumbent(true))
        var published: List<BigFraction>? = null

        val result = solveMps(options, NodeBudget(100L), SourceExecutionCallbacks(
            onLinearSourceIncumbent = { published = it.values },
        ), binary = true)

        assertTrue(assertIs<SourceExecutionResult.Finite>(result).result.preparation.problem.numBoolVars > 0)
        assertEquals(4, assertNotNull(published).size)
    }

    @Test
    fun `solver dry run preserves the decision allowance on separable optimization`() {
        val options = ExecutionOptions(ExecutionOption.finiteComponentIncumbent(true),
            ExecutionOption.dryRunSolver(true))
        val nodes = NodeBudget(100L)

        solveMps(options, nodes, SourceExecutionCallbacks())

        assertEquals(0L, nodes.spent)
    }

    private fun solveMps(
        options: ExecutionOptions,
        nodes: NodeBudget,
        callbacks: SourceExecutionCallbacks,
        binary: Boolean = false,
    ): SourceExecutionResult {
        val rowType = if (binary) "G" else "E"
        val firstBound = if (binary) 1 else 3
        val secondBound = if (binary) 1 else 4
        val upper = if (binary) 1 else 5
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             N COST
             $rowType FIRST
             $rowType SECOND
            COLUMNS
             M0 'MARKER' 'INTORG'
             X FIRST 1 COST 2
             Y FIRST 1 COST 2
             U SECOND 1 COST 3
             V SECOND 1 COST 3
             M1 'MARKER' 'INTEND'
            RHS
             B FIRST $firstBound SECOND $secondBound
            BOUNDS
             UI B X $upper
             UI B Y $upper
             UI B U $upper
             UI B V $upper
            ENDATA
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toLinearSourceProblem())
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK))
        val budget = PresolveBudget(20_000_000L)

        val config = if (binary) PresolveConfig.parse("off,+binary-columns") else PresolveConfig.NONE
        return SourceSetup.execute(
            SourceExecutionRequest(invocation, options, finiteRequest = { shape ->
                FiniteSolveRequest(
                    shape, FiniteEngine.BACKTRACK, config, true, false, ExecutionControl.Never,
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
    ): FiniteComponentIncumbent = trial(Problem.of(0, domains.size, domains, factors).bake(), budget, objective)

    private fun trial(
        problem: BakedProblem,
        budget: PresolveBudget,
        objective: LinearObjective,
    ): FiniteComponentIncumbent = FiniteComponentIncumbent(
        assertNotNull(layout(problem, budget)), objective, LpSolveContext.Production, budget, NodeBudget(100L),
        1L, ExecutionControl.Never,
    )

    private fun layout(problem: BakedProblem, budget: PresolveBudget) = FiniteComponentLayout.admit(
        problem, budget, FiniteComponentIncumbent.workAllowance(budget), ExecutionControl.Never,
    )
}
