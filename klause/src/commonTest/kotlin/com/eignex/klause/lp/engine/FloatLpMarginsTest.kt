package com.eignex.klause.lp.engine

import com.eignex.klause.factor.arithmetic.realResidualTolerance
import com.eignex.klause.factor.arithmetic.realResidualUnit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bnb.bnbObjectiveClosureTolerance
import com.eignex.klause.lp.cut.cutActiveTolerance
import com.eignex.klause.lp.cut.cutViolationTolerance
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.theory.qflra.TIGHT_ROW_ABSOLUTE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FloatLpMarginsTest {
    @Test
    fun `simplex tolerance clamps positive values and keeps default for exact`() {
        assertEquals(SIMPLEX_FEASIBILITY_TOLERANCE, simplexToleranceFor(0.0))
        assertEquals(SIMPLEX_FEASIBILITY_TOLERANCE, simplexToleranceFor(-1e-6))
        assertEquals(SIMPLEX_FEASIBILITY_TOLERANCE, simplexToleranceFor(Double.NaN))
        assertEquals(MIN_SIMPLEX_TOLERANCE, simplexToleranceFor(1e-12))
        assertEquals(MAX_SIMPLEX_TOLERANCE, simplexToleranceFor(1e-2))
        assertEquals(1e-8, simplexToleranceFor(1e-8))
        assertEquals(1e-5, simplexToleranceFor(1e-5))
    }

    @Test
    fun `problem solve context inherits clamped source feasibility tolerance`() {
        val tight = SourceTolerance(SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000_000L)))
        val loose = SourceTolerance(SemanticRational.of(bigIntOf(1L), bigIntOf(100_000L)))
        val tightProblem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = emptyArray(),
            semantics = SourceSemantics(SourceFormat.MPS, feasibilityTolerance = tight).resolve(),
        )
        val looseProblem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = emptyArray(),
            semantics = SourceSemantics(SourceFormat.MPS, feasibilityTolerance = loose).resolve(),
        )
        val exactProblem = Problem(0, 0, emptyArray(), emptyArray())

        assertEquals(1e-9, LpSolveContext.forProblem(tightProblem, numerical = true).feasibilityTolerance)
        assertEquals(1e-5, LpSolveContext.forProblem(looseProblem, numerical = true).feasibilityTolerance)
        assertEquals(
            SIMPLEX_FEASIBILITY_TOLERANCE,
            LpSolveContext.forProblem(exactProblem, numerical = false).feasibilityTolerance,
        )
        assertEquals(
            SIMPLEX_FEASIBILITY_TOLERANCE,
            SourceTolerance(SemanticRational.ZERO, SemanticRational.ZERO).simplexFeasibilityTolerance(),
        )
    }

    @Test
    fun `derived float margins scale with solve tolerance and align with simplex primal tolerance`() {
        val tol = 1e-8

        assertEquals(SIMPLEX_FEASIBILITY_TOLERANCE, TIGHT_ROW_ABSOLUTE)
        assertEquals(10.0 * tol, lpIntegralityTolerance(tol))
        assertEquals(10.0 * tol, cutViolationTolerance(tol))
        assertEquals(10.0 * tol, cutActiveTolerance(tol))
        assertEquals(10.0 * tol, bnbObjectiveClosureTolerance(tol))
        assertEquals(1e-10, realResidualTolerance(tol))
        assertEquals(1e-7, realResidualUnit(tol))
        assertEquals(1e-14, realResidualTolerance(1e-15))
    }

    @Test
    fun `revised simplex distinguishes a tiny gap under a tighter feasibility tolerance`() {
        val b = LpBuilder()
        val x = b.addRealVar(0.0, 1.0, cost = 0.0)
        b.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0 + 5e-7)
        val model = b.build(Sense.MINIMIZE)

        val loose = RevisedSimplex(model, feasibilityTolerance = 1e-5).use { it.solve() }
        val tight = RevisedSimplex(model, feasibilityTolerance = 1e-9).use { it.solve() }

        assertNotNull(loose)
        assertNull(tight)
        assertTrue(loose.primal[x] <= 1.0 + 1e-5)
    }
}
