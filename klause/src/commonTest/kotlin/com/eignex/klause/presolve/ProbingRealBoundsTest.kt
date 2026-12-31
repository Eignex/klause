package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ProbingRealBoundsTest {
    @Test
    fun `real variable bound lifting stays sound at tolerance boundary and skips relative tolerance`() {
        val baseProblem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(1L, 10L), null, null),
            factors = arrayOf(
                Linear(intArrayOf(1, -6), intArrayOf(1, 0), LinearOp.GE, 0),
                Linear.real(
                    intVars = intArrayOf(1),
                    intCoeffs = doubleArrayOf(1.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.LE,
                    bound = 10.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(baseProblem)
        assertTrue(result.changed)
        val lifted = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) as? MatrixRow.DoubleRow else null
        }.single()
        assertTrue(lifted.hasUpper)
        val tol = checkNotNull(mpsSemantics.feasibilityTolerance).absolute.toDouble()
        val xCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofIntVar(0))]
        val yCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofRealVar(0))]
        // Cuts fractional point (x0 = 0.5, y = 10.0) while admitting tolerance-boundary points on both branches.
        assertTrue(yCoeff * 10.0 + xCoeff * 0.5 > lifted.upper + 1.0)
        assertTrue(yCoeff * (10.0 + tol) + xCoeff * 0.0 <= lifted.upper)
        assertTrue(yCoeff * (4.0 + tol) + xCoeff * 1.0 <= lifted.upper)

        val relSemantics = mpsSemantics.copy(
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.fromDouble(1e-6),
                relative = SemanticRational.fromDouble(1e-4),
            ),
        ).resolve()
        val (relMatrix, relResult) = probeSource(baseProblem.withSourceSemantics(relSemantics))
        assertFalse(relResult.changed)
        assertTrue((0 until relMatrix.slotCount).none { relMatrix.isImplied(it) })
    }

    @Test
    fun `real variable bound lifting accounts for contributor bound slack across wide rows`() {
        val extras = 40
        val numReals = 2 + extras
        val realVars = IntArray(numReals) { it }
        val realCoeffs = DoubleArray(numReals) { 1.0 }
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-6.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = 0.0,
                ),
                Linear.real(
                    intVars = IntArray(0),
                    intCoeffs = DoubleArray(0),
                    realVars = realVars,
                    realCoeffs = realCoeffs,
                    op = LinearOp.LE,
                    bound = 10.0,
                ),
            ),
            numRealVars = numReals,
            realLower = DoubleArray(numReals) { 0.0 },
            realUpper = DoubleArray(numReals) { if (it < 2) 10.0 else 1.0 },
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(problem)
        assertTrue(result.changed)
        val lifted = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) as? MatrixRow.DoubleRow else null
        }.single()
        val tol = checkNotNull(mpsSemantics.feasibilityTolerance).absolute.toDouble()
        val pCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofIntVar(0))]
        val zCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofRealVar(1))]
        // Source-feasible point with p = 1, y = 6, 40 contributors at -0.9*tol, and z = 4 + 36*tol must pass.
        assertTrue(zCoeff * (4.0 + 36.0 * tol) + pCoeff * 1.0 <= lifted.upper)
        assertTrue(zCoeff * 10.0 + pCoeff * 0.5 > lifted.upper + 1.0)
    }

    @Test
    fun `source probing should keep a literal feasible when a huge real bound absorbs the other terms`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = IntArray(0),
                    intCoeffs = DoubleArray(0),
                    realVars = intArrayOf(0, 1),
                    realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.LE,
                    bound = 0.0,
                ),
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-100.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = -103.75,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(-1e16, 3.5),
            realUpper = doubleArrayOf(0.0, 10.0),
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(problem)

        // x = -3.6, y = 3.5 satisfies both rows with the binary at one.
        assertFalse(result.infeasible)
        assertEquals(1L, matrix.columns.intUpper(0))
    }

    @Test
    fun `real variable bound lifting admits large finite coefficients without an arbitrary cutoff`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-4_194_304.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = 0.0,
                ),
                Linear.real(
                    intVars = IntArray(0),
                    intCoeffs = DoubleArray(0),
                    realVars = intArrayOf(0, 1),
                    realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.LE,
                    bound = 8_388_608.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(8_388_608.0, 8_388_608.0),
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(problem)
        assertTrue(result.changed)
        val lifted = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) as? MatrixRow.DoubleRow else null
        }.single()
        val pCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofIntVar(0))]
        val yCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofRealVar(1))]
        assertTrue(pCoeff > 1_000_000.0)
        assertTrue(yCoeff * 8_388_608.0 + pCoeff * 0.5 > lifted.upper + 1.0)
    }
}
