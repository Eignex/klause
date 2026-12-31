package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertTrue

class FlowCoverSeparatorTest {

    private fun flowProblem(n: Int, u: Int, b: Int, openFlowAbove: Boolean = false): Problem {
        val domains = Array(2 * n) { if (it < n) IntDomain(0, u.toLong()) else IntDomain(0, 1) }
        val factors = ArrayList<Factor>()
        for (j in 0 until n) factors.add(Linear(intArrayOf(1, -u), intArrayOf(j, n + j), LinearOp.LE, 0))
        factors.add(Linear(IntArray(n) { 1 }, IntArray(n) { it }, LinearOp.LE, b))
        return Problem(
            numBoolVars = 0,
            numIntVars = 2 * n,
            intDomains = domains,
            factors = factors.toTypedArray(),
            openIntHi = BooleanArray(2 * n) { openFlowAbove && it < n },
        )
    }

    private fun cutsAtMaxFlow(p: Problem, n: Int) = cutsAtMinimum(p, LongArray(2 * n) { if (it < n) -1L else 0L })

    private fun cutsAtMinimum(p: Problem, costs: LongArray): Pair<List<Cut>, CutContext> {
        val session = PropagationSession(p)
        val relaxation = CpToLpRelaxation(p, LinearObjective(intCoefficients = costs)).build(session)
        val primal = RevisedSimplex(relaxation.model).solve()?.primal ?: DoubleArray(relaxation.model.n)
        val ctx = CutContext(p, relaxation, primal, session)
        return FlowCoverSeparator().separate(ctx) to ctx
    }

    private fun knapsackProblem(weights: IntArray, c: Int): Problem {
        val n = weights.size
        val domains = Array(n) { IntDomain(0, 1) }
        val factors = arrayOf<Factor>(Linear(weights, IntArray(n) { it }, LinearOp.LE, c))
        return Problem(0, n, domains, factors)
    }

    private fun cutsAtMaxLoad(p: Problem, weights: IntArray) =
        cutsAtMinimum(p, LongArray(weights.size) { -weights[it].toLong() })

    @Test
    fun `flow cover should fire on a knapsack with no explicit flow variable`() {
        val weights = intArrayOf(3, 3, 3)
        val (cuts, _) = cutsAtMaxLoad(knapsackProblem(weights, c = 5), weights)
        assertTrue(cuts.isNotEmpty())
    }

    @Test
    fun `flow cover should fire on the fractional max-flow point`() {
        val (cuts, _) = cutsAtMaxFlow(flowProblem(n = 3, u = 3, b = 4), n = 3)
        assertTrue(cuts.isNotEmpty())
    }

    @Test
    fun `flow cover should not be derived over a flow open above`() {
        val (cuts, _) = cutsAtMaxFlow(flowProblem(n = 3, u = 3, b = 4, openFlowAbove = true), n = 3)
        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `flow cover should not be derived over a flow that may run negative`() {
        // At y = (3, 3, -10), x = (1, 1, 1) the cover inequality would cut off a feasible point.
        val domains = Array(6) {
            if (it == 2) {
                IntDomain(-10, 3)
            } else if (it < 3) {
                IntDomain(0, 3)
            } else {
                IntDomain(0, 1)
            }
        }
        val factors = ArrayList<Factor>()
        for (j in 0 until 3) factors.add(Linear(intArrayOf(1, -3), intArrayOf(j, 3 + j), LinearOp.LE, 0))
        factors.add(Linear(IntArray(3) { 1 }, IntArray(3) { it }, LinearOp.LE, 4))
        val (cuts, _) = cutsAtMaxFlow(Problem(0, 6, domains, factors.toTypedArray()), n = 3)
        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `flow cover should skip rows whose cover capacity overflows signed 64 bit arithmetic`() {
        val b = 4_620_000_000_000_000_000L
        val weights = longArrayOf(b, b, b, b, 9_000_000_000_000_000_000L)
        val domains = Array(weights.size) { IntDomain(0, 1) }
        val factors = arrayOf<Factor>(Linear(weights, IntArray(weights.size) { it }, LinearOp.LE, b))
        val problem = Problem(0, weights.size, domains, factors)
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, LinearObjective()).build(session)
        val primal = DoubleArray(relaxation.model.n)
        for (i in 0 until 4) primal[relaxation.intColOf[i]] = 0.25
        val ctx = CutContext(problem, relaxation, primal, session)

        val cuts = FlowCoverSeparator().separate(ctx)

        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `flow cover should separate continuous fixed charge rows with real flows and boolean indicators`() {
        // 3 continuous flows y_0, y_1, y_2 in [0, 3], 3 Boolean indicators x_0, x_1, x_2:
        // y_j - 3*x_j <= 0 and y_0 + y_1 + y_2 <= 4; maximize Σ y_j - Σ x_j.
        val factors = arrayOf<Factor>(
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(0),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 0.0,
                boolLits = intArrayOf(Lit.make(0, true)),
                boolCoeffs = doubleArrayOf(-3.0),
            ),
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(1),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 0.0,
                boolLits = intArrayOf(Lit.make(1, true)),
                boolCoeffs = doubleArrayOf(-3.0),
            ),
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(2),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 0.0,
                boolLits = intArrayOf(Lit.make(2, true)),
                boolCoeffs = doubleArrayOf(-3.0),
            ),
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(0, 1, 2),
                realCoeffs = doubleArrayOf(1.0, 1.0, 1.0),
                op = LinearOp.LE,
                bound = 4.0,
            ),
        )
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(3.0, 3.0, 3.0),
        )
        val session = PropagationSession(problem)
        val objective = LinearObjective(
            boolWeights = longArrayOf(1L, 1L, 1L),
            realCoefficients = doubleArrayOf(-2.0, -2.0, -2.0),
        )
        val relaxation = CpToLpRelaxation(problem, objective).build(session)
        val sol = requireNotNull(RevisedSimplex(relaxation.model).solve())
        val ctx = CutContext(problem, relaxation, sol.primal, session)

        val cuts = FlowCoverSeparator().separate(ctx)

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * sol.primal[cut.cols[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6)
    }

    @Test
    fun `separator should keep fractional real upper bounds sound and handle boolean vubs with zero int vars`() {
        // y_0, y_1 in [0, 2.5], x_0, x_1 in {0, 1} Booleans (zero integer vars):
        // y_0 - 3*x_0 <= 0, y_1 - 3*x_1 <= 0, x_0 - x_1 <= 0, y_0 + y_1 <= 4.
        // Fractional upper bound 2.5 must not be floored to 2 (which would cut off feasible y_0 = 2.5, y_1 = 1.5).
        val factors = arrayOf<Factor>(
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(0),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 0.0,
                boolLits = intArrayOf(Lit.make(0, true)),
                boolCoeffs = doubleArrayOf(-3.0),
            ),
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(1),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 0.0,
                boolLits = intArrayOf(Lit.make(1, true)),
                boolCoeffs = doubleArrayOf(-3.0),
            ),
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = IntArray(0),
                realCoeffs = DoubleArray(0),
                op = LinearOp.LE,
                bound = 0.0,
                boolLits = intArrayOf(Lit.make(0, true), Lit.make(1, true)),
                boolCoeffs = doubleArrayOf(1.0, -1.0),
            ),
            Linear.real(
                intVars = IntArray(0),
                intCoeffs = DoubleArray(0),
                realVars = intArrayOf(0, 1),
                realCoeffs = doubleArrayOf(1.0, 1.0),
                op = LinearOp.LE,
                bound = 4.0,
            ),
        )
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(2.5, 2.5),
        )
        val session = PropagationSession(problem)
        val objective = LinearObjective(
            boolWeights = longArrayOf(1L, 1L),
            realCoefficients = doubleArrayOf(-2.0, -2.0),
        )
        val relaxation = CpToLpRelaxation(problem, objective).build(session)
        val sol = requireNotNull(RevisedSimplex(relaxation.model).solve())
        val ctx = CutContext(problem, relaxation, sol.primal, session)

        val cuts = FlowCoverSeparator().separate(ctx)

        val feasible = DoubleArray(relaxation.model.n)
        feasible[relaxation.boolColOf[0]] = 1.0
        feasible[relaxation.boolColOf[1]] = 1.0
        for (col in relaxation.colRealId.indices) {
            when (relaxation.colRealId[col]) {
                0 -> feasible[col] = 2.5
                1 -> feasible[col] = 1.5
            }
        }
        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * feasible[cut.cols[it]] }
            assertTrue(lhs <= cut.rhs + 1e-6)
        }
    }

    @Test
    fun `model cut separator should separate continuous fractional fixed charge flow covers in numerical mode`() {
        assertFractionalFlowCover(numerical = true)
    }

    @Test
    fun `model cut separator should separate continuous fractional fixed charge flow covers in exact mode`() {
        assertFractionalFlowCover(numerical = false)
    }

    @Test
    fun `model cut separator should not treat tiny positive rhs row as a tight vub`() {
        // 1e-8 * y0 - 1e-8 * x0 <= 5e-10 allows y0 = 0.05 when x0 = 0, so it is not y0 <= x0.
        val builder = LpBuilder()
        val y0 = builder.addRealVar(0.0, 1.0, cost = -2.0)
        val y1 = builder.addRealVar(0.0, 1.0, cost = -2.0)
        val x0 = builder.addVar(0L, 1L, cost = 1L)
        val x1 = builder.addVar(0L, 1L, cost = 1L)
        builder.addRealRow(intArrayOf(y0, x0), doubleArrayOf(1e-8, -1e-8), Relation.LE, 5e-10)
        builder.addRealRow(intArrayOf(y1, x1), doubleArrayOf(1.0, -1.0), Relation.LE, 0.0)
        builder.addRealRow(intArrayOf(y0, y1), doubleArrayOf(1.0, 1.0), Relation.LE, 1.2)
        val exactModel = requireNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        val primal = doubleArrayOf(1.0, 0.2, 1.0, 0.2)

        val cuts = ModelCutSeparator.separate(
            exactModel = exactModel,
            lpModel = null,
            basis = null,
            primal = primal,
            numericalMode = true,
            globalBoundsOnly = true,
        )

        val feasible = doubleArrayOf(0.05, 1.0, 0.0, 1.0)
        for (cut in cuts) {
            val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * feasible[cut.columns[it]] }
            assertTrue(lhs <= cut.rhs + 1e-6)
        }
    }

    private fun assertFractionalFlowCover(numerical: Boolean) {
        // y_0, y_1, y_2 >= 0 continuous, x_0, x_1, x_2 in {0,1}: y_j <= 2.5*x_j, y_0 + y_1 + y_2 <= 4.0.
        // Fractional point y = (2.5, 1.5, 0), x = (1, 0.6, 0) violates
        // y_0 + y_1 + 1.5*(1 - x_0) + 1.5*(1 - x_1) <= 4.0.
        val builder = LpBuilder()
        val y0 = builder.addRealVar(0.0, 2.5, cost = -2.0)
        val y1 = builder.addRealVar(0.0, 2.5, cost = -2.0)
        val y2 = builder.addRealVar(0.0, 2.5, cost = -2.0)
        val x0 = builder.addVar(0L, 1L, cost = 1L)
        val x1 = builder.addVar(0L, 1L, cost = 1L)
        val x2 = builder.addVar(0L, 1L, cost = 1L)
        builder.addRealRow(intArrayOf(y0, x0), doubleArrayOf(1.0, -2.5), Relation.LE, 0.0)
        builder.addRealRow(intArrayOf(y1, x1), doubleArrayOf(1.0, -2.5), Relation.LE, 0.0)
        builder.addRealRow(intArrayOf(y2, x2), doubleArrayOf(1.0, -2.5), Relation.LE, 0.0)
        builder.addRealRow(intArrayOf(y0, y1, y2), doubleArrayOf(1.0, 1.0, 1.0), Relation.LE, 4.0)
        val lpModel = builder.build(Sense.MINIMIZE)
        val exactModel = requireNotNull(lpModel.authoritativeModel())
        val primal = doubleArrayOf(2.5, 1.5, 0.0, 1.0, 0.6, 0.0)

        val cuts = ModelCutSeparator.separate(
            exactModel = exactModel,
            lpModel = null,
            basis = null,
            primal = primal,
            numericalMode = numerical,
            globalBoundsOnly = true,
        )

        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            val lpLhs = cut.columns.indices.sumOf { cut.coefficients[it] * primal[cut.columns[it]] }
            assertTrue(lpLhs > cut.rhs + 1e-6)
            for (pt in listOf(
                doubleArrayOf(2.5, 0.0, 0.0, 1.0, 0.0, 0.0),
                doubleArrayOf(2.5, 1.5, 0.0, 1.0, 1.0, 0.0),
                doubleArrayOf(0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
            )) {
                val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * pt[cut.columns[it]] }
                assertTrue(lhs <= cut.rhs + 1e-6)
            }
        }
    }
}
