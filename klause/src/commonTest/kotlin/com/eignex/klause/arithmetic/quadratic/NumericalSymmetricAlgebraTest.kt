package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalSymmetricAlgebraTest {

    @Test
    fun `pivoted LDLT certifies rank deficient HS52 Hessian block with zero residual`() {
        // HS52 block on (x0, x1, x2): (4 x0 - x1)^2 + (x1 + x2 - 2)^2 => H = [[32, -8, 0], [-8, 4, 2], [0, 2, 2]]
        val h = arrayOf(
            doubleArrayOf(32.0, -8.0, 0.0),
            doubleArrayOf(-8.0, 4.0, 2.0),
            doubleArrayOf(0.0, 2.0, 2.0),
        )
        val res = assertIs<PsdBlockResult.PositiveSemidefinite>(pivotedLdltPsd(h))
        assertEquals(2, res.rank)
        assertTrue(res.gershgorinCertifiedPsd)
        assertEquals(0.0, res.residualInfNorm)
        for (i in 0 until 3) {
            for (j in 0 until 3) {
                var recon = 0.0
                for (p in 0 until res.rank) recon += res.pivots[p] * res.factors[p][i] * res.factors[p][j]
                assertTrue(abs(h[i][j] - recon) <= 1e-14)
            }
        }
    }

    @Test
    fun `pivoted LDLT detects indefinite symmetric block`() {
        val h = arrayOf(
            doubleArrayOf(2.0, 3.0),
            doubleArrayOf(3.0, 2.0),
        )
        assertEquals(PsdBlockResult.Indefinite, pivotedLdltPsd(h))
    }

    @Test
    fun `pivoted LDLT does not certify zero residual when factor product underflows`() {
        // Indefinite H = [[1, 1e-200], [1e-200, 0]] has underflowing factor product (1e-200)^2 -> 0.0.
        val h = arrayOf(
            doubleArrayOf(1.0, 1e-200),
            doubleArrayOf(1e-200, 0.0),
        )
        val res = pivotedLdltPsd(h)
        if (res is PsdBlockResult.PositiveSemidefinite) {
            assertFalse(res.gershgorinCertifiedPsd)
            assertTrue(res.residualInfNorm > 0.0)
        }
    }

    @Test
    fun `pivoted LDLT certifies non-dyadic strictly positive definite block via Gershgorin shift`() {
        val h = arrayOf(
            doubleArrayOf(3.0, 1.0, 1.0),
            doubleArrayOf(1.0, 3.0, 1.0),
            doubleArrayOf(1.0, 1.0, 3.0),
        )
        val res = assertIs<PsdBlockResult.PositiveSemidefinite>(pivotedLdltPsd(h))
        assertEquals(3, res.rank)
        assertTrue(res.gershgorinCertifiedPsd)
    }

    @Test
    fun `connected components partition block diagonal sparse Hessian`() {
        // Block {0, 1}, isolated {3}, linear variable 2 omitted.
        val sparse = SparseSymmetricMatrix.fromUpperEntries(
            dimension = 4,
            rows = intArrayOf(0, 0, 1, 3),
            cols = intArrayOf(0, 1, 1, 3),
            vals = doubleArrayOf(2.0, -1.0, 2.0, 4.0),
        )
        val comps = assertNotNull(sparse.connectedComponents())
        assertEquals(2, comps.size)
        assertEquals(listOf(0, 1), comps[0].toList())
        assertEquals(listOf(3), comps[1].toList())
    }

    @Test
    fun `cyclic Jacobi eigendecomposition reconstructs indefinite matrix accurately`() {
        val a = arrayOf(
            doubleArrayOf(1.0, 2.0, -1.0),
            doubleArrayOf(2.0, -3.0, 0.5),
            doubleArrayOf(-1.0, 0.5, 4.0),
        )
        val eig = assertNotNull(symmetricEigen(a))
        assertEquals(3, eig.eigenvalues.size)
        assertTrue(eig.eigenvalues.any { it > 0.0 } && eig.eigenvalues.any { it < 0.0 })
        assertTrue(eig.residualInfNorm <= 1e-11)
        for (i in 0 until 3) {
            for (j in 0 until 3) {
                var recon = 0.0
                for (p in 0 until 3) recon += eig.eigenvalues[p] * eig.eigenvectors[p][i] * eig.eigenvectors[p][j]
                assertTrue(abs(a[i][j] - recon) <= 1e-12)
            }
        }
    }

    @Test
    fun `sparse SQD LDLT solves quasi definite KKT system accurately`() {
        // K = [[-2, 0, 1], [0, -4, 1], [1, 1, 0]] (upper triangle stored in CSC).
        // Solve K * [x0, x1, y]^T = [2, 0, 3]^T => -2 x0 + y = 2, -4 x1 + y = 0, x0 + x1 = 3.
        // Solution: x0 = 5/3, x1 = 4/3, y = 16/3.
        val ap = intArrayOf(0, 1, 2, 5)
        val ai = intArrayOf(0, 1, 0, 1, 2)
        val ax = doubleArrayOf(-2.0, -4.0, 1.0, 1.0, 0.0)
        val pivotSign = doubleArrayOf(-1.0, -1.0, 1.0)
        val ldl = assertNotNull(SparseSqdLdlt.analyze(3, ap, ai, pivotSign, ExecutionControl.Never))
        ldl.setPermutedEntries(ap, ai, ax, DoubleArray(3), doubleArrayOf(-1e-11, -1e-11, 1e-11))
        assertTrue(ldl.factorNumeric(ExecutionControl.Never))
        val out = DoubleArray(3)
        assertTrue(ldl.solve(doubleArrayOf(2.0, 0.0, 3.0), out))
        assertTrue(abs(out[0] - 5.0 / 3.0) <= 1e-12)
        assertTrue(abs(out[1] - 4.0 / 3.0) <= 1e-12)
        assertTrue(abs(out[2] - 16.0 / 3.0) <= 1e-12)
    }
}
