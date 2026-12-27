package com.eignex.klause.arithmetic.quadratic

import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NumericalConvexQpSolverTest {

    @Test
    fun `direct convex QP solver closes open variable HS52 to exact optimum in one KKT step`() {
        // HS52: min (4 x0 - x1)^2 + (x1 + x2 - 2)^2 + (x3 - 1)^2 + (x4 - 1)^2
        // s.t. x0 + 3 x1 = 0, x2 + x3 - 2 x4 = 0, x1 - x4 = 0, all x_i free.
        // Expanded: 16 x0^2 - 8 x0 x1 + 2 x1^2 + 2 x1 x2 + x2^2 + x3^2 + x4^2 - 4 x1 - 4 x2 - 2 x3 - 2 x4 + 6.
        // Known optimum: f* = 1859 / 349 ~= 5.326647564469914.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 5,
            rows = intArrayOf(0, 0, 1, 1, 2, 3, 4),
            cols = intArrayOf(0, 1, 1, 2, 2, 3, 4),
            vals = doubleArrayOf(32.0, -8.0, 4.0, 2.0, 2.0, 2.0, 2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 5,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, -4.0, -4.0, -2.0, -2.0),
            constant = 6.0,
            varLower = DoubleArray(5) { Double.NEGATIVE_INFINITY },
            varUpper = DoubleArray(5) { Double.POSITIVE_INFINITY },
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 3.0), 0.0, 0.0),
                NumericalQpLinearRow(intArrayOf(2, 3, 4), doubleArrayOf(1.0, 1.0, -2.0), 0.0, 0.0),
                NumericalQpLinearRow(intArrayOf(1, 4), doubleArrayOf(1.0, -1.0), 0.0, 0.0),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val sol = assertNotNull(NumericalConvexQpSolver.solve(problem, psd))

        val expectedOpt = 1859.0 / 349.0
        assertTrue(sol.converged)
        assertTrue(abs(sol.primalObjective - expectedOpt) <= 1e-10)
        val dual = assertNotNull(sol.certifiedDualBound)
        assertTrue(dual <= expectedOpt + 1e-12)
        assertTrue(sol.primalObjective - dual <= 1e-10)
    }

    @Test
    fun `direct convex QP solver solves inequality constrained HS35 and certifies dual bound`() {
        // HS35: min 9 - 8 x0 - 6 x1 - 4 x2 + 2 x0^2 + 2 x1^2 + x2^2 + 2 x0 x1 + 2 x0 x2
        // s.t. x0 + x1 + 2 x2 <= 3, x0, x1, x2 >= 0.
        // Optimum: x* = (4/3, 7/9, 4/9), f* = 1/9 ~= 0.1111111111111111.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 3,
            rows = intArrayOf(0, 0, 0, 1, 2),
            cols = intArrayOf(0, 1, 2, 1, 2),
            vals = doubleArrayOf(4.0, 2.0, 2.0, 4.0, 2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 3,
            hessian = hessian,
            linearCosts = doubleArrayOf(-8.0, -6.0, -4.0),
            constant = 9.0,
            varLower = doubleArrayOf(0.0, 0.0, 0.0),
            varUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            rows = listOf(
                NumericalQpLinearRow(
                    intArrayOf(0, 1, 2),
                    doubleArrayOf(1.0, 1.0, 2.0),
                    Double.NEGATIVE_INFINITY,
                    3.0,
                ),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val sol = assertNotNull(NumericalConvexQpSolver.solve(problem, psd))

        val expectedOpt = 1.0 / 9.0
        assertTrue(sol.converged)
        assertTrue(abs(sol.primalObjective - expectedOpt) <= 1e-7)
        val dual = assertNotNull(sol.certifiedDualBound)
        assertTrue(dual <= expectedOpt + 1e-9)
        assertTrue(sol.primalObjective - dual <= 1e-7)
    }

    @Test
    fun `direct convex QP solver handles boxed variables ranged rows and fixed columns`() {
        // min (x0 - 2)^2 + (x1 - 3)^2 + x2^2  s.t. 1 <= x0 + x1 <= 4, x0 in [0, 3], x1 in [0, 2], x2 = 1.
        // x2 = 1 fixed => contribution 1; x0 + x1 <= 4 with x1 <= 2 gives x0 = 2, x1 = 2 => (0)^2 + (-1)^2 + 1 = 2.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 3,
            rows = intArrayOf(0, 1, 2),
            cols = intArrayOf(0, 1, 2),
            vals = doubleArrayOf(2.0, 2.0, 2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 3,
            hessian = hessian,
            linearCosts = doubleArrayOf(-4.0, -6.0, 0.0),
            constant = 13.0,
            varLower = doubleArrayOf(0.0, 0.0, 1.0),
            varUpper = doubleArrayOf(3.0, 2.0, 1.0),
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 1.0, 4.0),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val sol = assertNotNull(NumericalConvexQpSolver.solve(problem, psd))

        assertTrue(sol.converged)
        assertTrue(abs(sol.primal[0] - 2.0) <= 1e-6)
        assertTrue(abs(sol.primal[1] - 2.0) <= 1e-6)
        assertTrue(abs(sol.primal[2] - 1.0) <= 1e-12)
        assertTrue(abs(sol.primalObjective - 2.0) <= 1e-7)
        val dual = assertNotNull(sol.certifiedDualBound)
        assertTrue(dual <= 2.0 + 1e-9)
        assertTrue(sol.primalObjective - dual <= 1e-7)
    }

    @Test
    fun `convexity check rejects indefinite quadratic objective`() {
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 2,
            rows = intArrayOf(0, 0, 1),
            cols = intArrayOf(0, 1, 1),
            vals = doubleArrayOf(2.0, 4.0, 2.0),
        )
        assertIs<NumericalQpPsdCheck.Indefinite>(NumericalConvexQpSolver.checkConvexity(hessian))
    }

    @Test
    fun `dual certification declines unbounded variable with nonzero reduced cost`() {
        // min x0^2 - 1e-13 * x1 over free x0, x1 is unbounded below; must not return a finite dual bound.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 2,
            rows = intArrayOf(0),
            cols = intArrayOf(0),
            vals = doubleArrayOf(2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 2,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, -1e-13),
            constant = 0.0,
            varLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            varUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            rows = emptyList(),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val bound = NumericalConvexQpSolver.certifyDualBound(
            problem = problem,
            psd = psd,
            xHat = doubleArrayOf(0.0, 0.0),
            rowDuals = DoubleArray(0),
            feasibilityTolerance = 1e-6,
        )
        assertNull(bound)
    }

    @Test
    fun `IPM initialization handles near overflow finite box without crashing`() {
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 1,
            rows = intArrayOf(0),
            cols = intArrayOf(0),
            vals = doubleArrayOf(2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 1,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0),
            constant = 0.0,
            varLower = doubleArrayOf(-1e308),
            varUpper = doubleArrayOf(1e308),
            rows = emptyList(),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        // Must either solve cleanly or decline with null without throwing IllegalArgumentException.
        val sol = NumericalConvexQpSolver.solve(problem, psd)
        if (sol != null) {
            assertTrue(sol.primal[0].isFinite())
        }
    }

    @Test
    fun `dual certification repairs negative reduced cost on open-sided linear columns`() {
        // min x0^2 + x1^2 - 0.4 * x4
        // s.t. x0 + 0.301 * x2 <= 2.0, x2 - 1.06 * x3 = 0.0, x3 + x4 <= 4.0, x0 + x1 >= 1.0, x_i >= 0.
        // x2, x3, x4 are purely linear open-sided columns with x4 > 0 at optimum (active basic linear column).
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 5,
            rows = intArrayOf(0, 1),
            cols = intArrayOf(0, 1),
            vals = doubleArrayOf(2.0, 2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 5,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, 0.0, 0.0, 0.0, -0.4),
            constant = 0.0,
            varLower = DoubleArray(5) { 0.0 },
            varUpper = DoubleArray(5) { Double.POSITIVE_INFINITY },
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(0, 2), doubleArrayOf(1.0, 0.301), Double.NEGATIVE_INFINITY, 2.0),
                NumericalQpLinearRow(intArrayOf(2, 3), doubleArrayOf(1.0, -1.06), 0.0, 0.0),
                NumericalQpLinearRow(intArrayOf(3, 4), doubleArrayOf(1.0, 1.0), Double.NEGATIVE_INFINITY, 4.0),
                NumericalQpLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 1.0, Double.POSITIVE_INFINITY),
            ),
            linearCostSourceErr = doubleArrayOf(0.0, 0.0, 0.0, 0.0, 1e-16),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val sol = assertNotNull(NumericalConvexQpSolver.solve(problem, psd))

        // Optimum: x0 = x1 = 0.5 (x0^2 + x1^2 = 0.5), x2 = x3 = 0, x4 = 4 (-0.4 * 4 = -1.6) => f* = -1.1.
        val expectedOpt = -1.1
        assertTrue(sol.converged)
        assertTrue(abs(sol.primalObjective - expectedOpt) <= 1e-7)
        val dual = assertNotNull(sol.certifiedDualBound)
        assertTrue(dual <= expectedOpt + 1e-9)
        assertTrue(sol.primalObjective - dual <= 1e-7)

        // Direct certifyDualBound with slightly perturbed dual leaving negative reduced cost on x4 >= 0 must repair.
        val perturbedDuals = doubleArrayOf(0.0, 0.0, -0.4 + 1e-9, 1.0)
        val repairedDual = assertNotNull(
            NumericalConvexQpSolver.certifyDualBound(problem, psd, sol.primal, perturbedDuals),
        )
        assertTrue(repairedDual <= expectedOpt + 1e-9)
        assertTrue(expectedOpt - repairedDual <= 1e-7)
    }

    @Test
    fun `dual certification repairs positive reduced cost on open-lower linear column`() {
        // min x0^2 + 2 * x1 s.t. x0 + x1 >= -3, x0 >= 0, x1 <= 0.
        // Optimum: x0 = 1, x1 = -4 => f* = -7, y* = 2. Perturbed y = 2 - 1e-9 leaves d1 = +1e-9 > 0 on x1 <= 0.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 2,
            rows = intArrayOf(0),
            cols = intArrayOf(0),
            vals = doubleArrayOf(2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 2,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, 2.0),
            constant = 0.0,
            varLower = doubleArrayOf(0.0, Double.NEGATIVE_INFINITY),
            varUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 0.0),
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), -3.0, Double.POSITIVE_INFINITY),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val bound = assertNotNull(
            NumericalConvexQpSolver.certifyDualBound(
                problem = problem,
                psd = psd,
                xHat = doubleArrayOf(1.0, -4.0),
                rowDuals = doubleArrayOf(2.0 - 1e-9),
            ),
        )
        assertTrue(bound <= -7.0 + 1e-9)
        assertTrue(-7.0 - bound <= 1e-7)
    }

    @Test
    fun `dual certification handles flat recession ray on linear columns via elastic fallback`() {
        // min x0^2 + x1 - x2 s.t. x0 >= 1, x1 - x2 = 0, x0, x1, x2 >= 0 => f* = 1 along ray x1 = x2 >= 0.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 3,
            rows = intArrayOf(0),
            cols = intArrayOf(0),
            vals = doubleArrayOf(2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 3,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, 1.0, -1.0),
            constant = 0.0,
            varLower = doubleArrayOf(0.0, 0.0, 0.0),
            varUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(0), doubleArrayOf(1.0), 1.0, Double.POSITIVE_INFINITY),
                NumericalQpLinearRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), 0.0, 0.0),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val bound = assertNotNull(
            NumericalConvexQpSolver.certifyDualBound(
                problem = problem,
                psd = psd,
                xHat = doubleArrayOf(1.0, 2.0, 2.0),
                rowDuals = doubleArrayOf(2.0, 1.0 - 1e-11),
            ),
        )
        assertTrue(bound <= 1.0 + 1e-9)
        assertTrue(1.0 - bound <= 1e-7)
    }

    @Test
    fun `dual certification declines unbounded-below linear ray masked by binary64 rounding`() {
        // min x0^2 + x1 + (-1.0).nextDown() * x2 s.t. x1 - x2 = 0, x1, x2 >= 0.
        // Along x1 = x2 -> +inf the true objective slope is -2^-52 < 0 (unbounded below),
        // even though at y = 1.0 the reduced cost violation on x2 is smaller than roundErr.
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 3,
            rows = intArrayOf(0),
            cols = intArrayOf(0),
            vals = doubleArrayOf(2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 3,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, 1.0, (-1.0).nextDown()),
            constant = 0.0,
            varLower = doubleArrayOf(0.0, 0.0, 0.0),
            varUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), 0.0, 0.0),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val bound = NumericalConvexQpSolver.certifyDualBound(
            problem = problem,
            psd = psd,
            xHat = doubleArrayOf(0.0, 1.0, 1.0),
            rowDuals = doubleArrayOf(1.0),
        )
        assertNull(bound)
    }

    @Test
    fun `power-of-two row equilibration closes ill-scaled open-sided linear QP`() {
        // Mirror denominator-cleared rows scaled by 2^52 mixed with unit rows on open-sided linear columns.
        val scale = (1L shl 52).toDouble()
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 3,
            rows = intArrayOf(0),
            cols = intArrayOf(0),
            vals = doubleArrayOf(2.0),
        )
        val problem = NumericalQpProblem(
            numVars = 3,
            hessian = hessian,
            linearCosts = doubleArrayOf(0.0, 0.0, -0.4),
            constant = 0.0,
            varLower = doubleArrayOf(0.0, 0.0, 0.0),
            varUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            rows = listOf(
                NumericalQpLinearRow(intArrayOf(0, 1), doubleArrayOf(-1.06 * scale, 1.0 * scale), 0.0, 0.0),
                NumericalQpLinearRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), Double.NEGATIVE_INFINITY, 4.0),
            ),
        )
        val psd = assertIs<NumericalQpPsdCheck.Convex>(NumericalConvexQpSolver.checkConvexity(hessian)).decomposition
        val sol = assertNotNull(NumericalConvexQpSolver.solve(problem, psd))

        // Optimum: x0 = x1 = 0, x2 = 4 => f* = -1.6.
        assertTrue(sol.converged)
        assertTrue(abs(sol.primalObjective - (-1.6)) <= 1e-7)
        val dual = assertNotNull(sol.certifiedDualBound)
        assertTrue(dual <= -1.6 + 1e-9)
        assertTrue(sol.primalObjective - dual <= 1e-7)
    }
}
