package com.eignex.klause.arithmetic.quadratic

import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotNull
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
}
