package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SymmetryBreakingMixedIntegerTest {
    private fun twoPumpMilp(
        secondRealUpper: Double = 10.0,
        secondRealCoeff: Double = 1.0,
    ): Problem = realProblem(
        Linear(intArrayOf(0), doubleArrayOf(-10.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
        Linear(intArrayOf(1), doubleArrayOf(-10.0), intArrayOf(1), doubleArrayOf(secondRealCoeff), LinearOp.LE, 0.0),
        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 12.0),
        intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
        realLower = doubleArrayOf(0.0, 0.0),
        realUpper = doubleArrayOf(10.0, secondRealUpper),
    )

    @Test
    fun `mixed integer objective symmetry should detect coupled real and integer symmetries`() {
        val objective = LinearObjective(
            intCoefficients = longArrayOf(5L, 5L),
            realCoefficients = doubleArrayOf(2.5, 2.5),
        )
        val context = PresolveContext.of(objective, transformObjective = true)
        val exact = twoPumpMilp()
        val numerical = exact.withSourceSemantics(tolerantSemantics(SourceFormat.MPS, absolute = 1_000_000L))

        for (problem in listOf(exact, numerical)) {
            val reduced = Presolver.run(problem.bake(), objSymConfig, context).problem
            val added = reduced.factors.drop(problem.factors.size)
            val symmetry = added.filterIsInstance<SymmetryHandling>().single()

            assertTrue(symmetry.generators.any { it.first.contentEquals(intArrayOf(1, 0)) })
            assertTrue(added.filterIsInstance<Linear>().any { row ->
                row.vars.contentEquals(intArrayOf(0, 1)) && row.op == LinearOp.LE
            })
        }
    }

    @Test
    fun `mixed integer symmetry should reject asymmetric real bounds coefficients or objective`() {
        val equalObjective = LinearObjective(
            intCoefficients = longArrayOf(5L, 5L),
            realCoefficients = doubleArrayOf(2.5, 2.5),
        )
        val unequalObjective = LinearObjective(
            intCoefficients = longArrayOf(5L, 5L),
            realCoefficients = doubleArrayOf(2.5, 3.5),
        )
        val cases = listOf(
            twoPumpMilp(secondRealUpper = 8.0) to equalObjective,
            twoPumpMilp(secondRealCoeff = 2.0) to equalObjective,
            twoPumpMilp() to unequalObjective,
        )

        for ((problem, objective) in cases) {
            val context = PresolveContext.of(objective, transformObjective = true)
            assertTrue(Presolver.run(problem.bake(), objSymConfig, context).passesFired.isEmpty())
        }
    }

    @Test
    fun `mixed integer protection mode should keep real objective columns fixed`() {
        val problem = twoPumpMilp().bake()
        val base = PresolveContext.of(
            LinearObjective(realCoefficients = doubleArrayOf(2.5, 5.0)),
            transformObjective = false,
        )
        val copied = base.copy(modelBreaksSymmetry = false)

        for (context in listOf(base, copied)) {
            assertTrue(Presolver.run(problem, symConfig, context).passesFired.isEmpty())
        }
    }

    @Test
    fun `three way coupled mixed integer symmetry should emit full scalar chain`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-10.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(1), doubleArrayOf(-10.0), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(2), doubleArrayOf(-10.0), intArrayOf(2), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), LinearOp.GE, 15.0),
            intDomains = Array(3) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        )

        val reduced = Presolver.run(problem.bake(), symConfig).problem
        val added = reduced.factors.drop(problem.factors.size)
        val linearOrders = added.filterIsInstance<Linear>().map { it.vars.toList() }.toSet()

        assertTrue(added.any { it is SymmetryHandling })
        assertTrue(listOf(0, 1) in linearOrders)
        assertTrue(listOf(1, 2) in linearOrders)
    }

    @Test
    fun `finite pipeline should post SymmetryHandling for bounded mixed integer feasibility models`() {
        val problem = realProblem(
            Linear(intArrayOf(0, 1), doubleArrayOf(-2.0, -3.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(2, 3), doubleArrayOf(-2.0, -3.0), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 2.0),
            intDomains = Array(4) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )

        val budget = PresolveBudget(Long.MAX_VALUE)
        val outcome = PresolvePipeline.run(
            problem, null, symConfig, solutionSetSensitive = false, presolveBudget = budget,
        )
        val added = outcome.problem.factors.drop(problem.factors.size)
        val symmetry = added.filterIsInstance<SymmetryHandling>().single()

        assertTrue(symmetry.generators.any { it.first.contentEquals(intArrayOf(2, 3, 0, 1)) })
        assertTrue(added.none { it is Linear })
        assertEquals(
            listOf(
                PresolveLane.SOURCE to PresolveInvocationOutcome.ELIGIBILITY_SKIP,
                PresolveLane.FINITE to PresolveInvocationOutcome.CHANGED,
            ),
            budget.invocations.filter { it.pass == "symmetry" }.map { it.lane to it.outcome },
        )
    }

    @Test
    fun `pure continuous models should skip discrete symmetry breaking`() {
        val problem = realProblem(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 5.0),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )

        assertTrue(Presolver.runSource(problem, symConfig).passesFired.isEmpty())
        assertTrue(Presolver.run(problem.bake(), symConfig).passesFired.isEmpty())
    }

    @Test
    fun `coupled binary grid with open continuous objective should post SymmetryHandling within tight budget`() {
        // Compact b-ball structure: 4 rows x 3 cols binary grid y_{i,j}, 4 open-above continuous row-sum vars x_i,
        // and 1 open-above continuous objective var z (min -z, z <= x_i, 2*x_i = sum_j y_{i,j}, sum_i y_{i,j} = 2).
        val rows = 4
        val cols = 3
        val factors = buildList {
            for (i in 0 until rows) {
                add(
                    Linear(
                        intArrayOf(), doubleArrayOf(), intArrayOf(0, i + 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0,
                    ),
                )
                add(
                    Linear(
                        IntArray(cols) { i * cols + it },
                        DoubleArray(cols) { -1.0 },
                        intArrayOf(i + 1),
                        doubleArrayOf(2.0),
                        LinearOp.EQ,
                        0.0,
                    ),
                )
            }
            for (j in 0 until cols) {
                add(Linear(IntArray(rows) { 1 }, IntArray(rows) { it * cols + j }, LinearOp.EQ, 2))
            }
        }
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = rows * cols,
            intDomains = Array(rows * cols) { IntDomain(0, 1) },
            factors = factors,
            numRealVars = rows + 1,
            realLower = DoubleArray(rows + 1) { 0.0 },
            realUpper = DoubleArray(rows + 1) { Double.POSITIVE_INFINITY },
        ).bake()
        val objective = LinearObjective(realCoefficients = DoubleArray(rows + 1) { if (it == 0) -1.0 else 0.0 })
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem))
        val result = SymmetryBreaking.breakOnMatrix(
            matrix = matrix,
            cursor = matrix.newCursor(),
            isFinite = true,
            objectiveRealVars = setOf(0),
            objective = objective,
            useObjectiveSymmetry = true,
            control = PresolveBudget(250_000L).orSpent(ExecutionControl.Never),
        )

        assertTrue(result.changed)
        assertFalse(result.interrupted)
        val symmetry = (0 until matrix.slotCount)
            .mapNotNull { slot ->
                if (matrix.isLive(slot) && matrix.isNonLinear(slot)) matrix.factorOrNull(slot) else null
            }
            .filterIsInstance<SymmetryHandling>()
            .single()
        assertTrue(symmetry.generators.size >= (rows - 1) + (cols - 1))
    }
}
