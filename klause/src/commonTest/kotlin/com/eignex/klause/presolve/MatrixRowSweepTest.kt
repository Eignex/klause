package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixRowSweepTest {

    @Test
    fun `changed-row cursor visits all rows on round one and only dirtied rows on later rounds`() {
        val factors = arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 5),
            Linear(intArrayOf(1, 1), intArrayOf(4, 5), LinearOp.LE, 5),
        )
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 4) }, factors.asList())
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        val r1 = budget.observe("sweep-r1", PresolveLane.SOURCE, { PresolveSizeStats(3, 0, 6) }, null) {
            MatrixRowSweep.sweep(matrix, cursor, RowSweepOptions(), token)
        }
        assertFalse(r1.changed)
        assertEquals(3L, budget.invocations.last().rowVisits)

        // Second round with no mutations visits zero rows.
        val r2 = budget.observe("sweep-r2", PresolveLane.SOURCE, { PresolveSizeStats(3, 0, 6) }, null) {
            MatrixRowSweep.sweep(matrix, cursor, RowSweepOptions(), token)
        }
        assertFalse(r2.changed)
        assertEquals(0L, budget.invocations.last().rowVisits)

        // Tightening column 2 dirties only row 1; row 0 and row 2 are not revisited.
        assertTrue(matrix.tightenIntLower(2, 3L))
        val r3 = budget.observe("sweep-r3", PresolveLane.SOURCE, { PresolveSizeStats(3, 0, 6) }, null) {
            MatrixRowSweep.sweep(matrix, cursor, RowSweepOptions(), token)
        }
        assertTrue(r3.changed)
        assertEquals(2L, matrix.columns.intUpper(3))
        assertEquals(1L, budget.invocations.last().rowVisits)
    }

    @Test
    fun `fixed-column cascade folds single-variable rows and specializes indicator slots`() {
        val ind1 = LinearIndicator(
            indicator = 0,
            whenOne = true,
            row = ExactLinear.of(
                intArrayOf(Term.ofIntVar(1), Term.ofIntVar(2)),
                listOf(BigFraction.ONE, BigFraction.ONE),
                LinearOp.LE,
                BigFraction.ofLong(4L),
            ),
        )
        val ind2 = LinearIntervalIndicator(
            indicator = 0,
            whenOne = false,
            row = ExactLinearInterval.of(
                intArrayOf(Term.ofIntVar(1), Term.ofIntVar(2)),
                listOf(BigFraction.ONE, BigFraction.ONE),
                BigFraction.ofLong(0L),
                BigFraction.ofLong(1L),
            ),
        )
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 10), IntDomain(3, 3)),
            factors = listOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
                ind1,
                ind2,
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()

        val result = MatrixRowSweep.sweep(matrix, cursor)

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(1L, matrix.columns.intFixedValue(0))
        // Indicator 0 == 1 activated ind1 (x1 + x2 <= 4) with x2 = 3 -> x1 <= 1; ind2 (whenOne=false) dropped.
        assertEquals(1L, matrix.columns.intUpper(1))
        assertEquals(0, matrix.liveSlotCount)
    }

    @Test
    fun `reified rows pin their activator when vacuous or violated and drop vacuous sides on intervals`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            factors = listOf(
                // Always true over [0..2, 0..2]: x0 + x1 <= 10 -> pin b0 = true.
                ReifiedLinear(0, intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
                // Always false over [0..2, 0..2]: x0 + x1 >= 10 -> pin b1 = false.
                ReifiedLinear(1, intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 10),
                // Lower side >= -5 is vacuous; upper side <= 2 survives.
                ExactLinearInterval.of(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                    listOf(BigFraction.ONE, BigFraction.ONE),
                    BigFraction.ofLong(-5L),
                    BigFraction.ofLong(2L),
                ),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor())

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(true, matrix.columns.boolValueOrNull(0))
        assertEquals(false, matrix.columns.boolValueOrNull(1))
        assertFalse(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
        val surviving = assertNotNull(matrix.rowOrNull(2)) as MatrixRow.LongRow
        assertFalse(surviving.hasLower)
        assertTrue(surviving.hasUpper)
        assertEquals(2L, surviving.upper)
    }

    @Test
    fun `activity tightening narrows an open integer column while leaving real column boxes untouched`() {
        val openHi = Bits(2).apply { set(1) }
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(2L, 0L), longArrayOf(5L, 0L), null, openHi),
            factors = arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
                Linear(
                    intVars = intArrayOf(0), intCoeffs = doubleArrayOf(1.0),
                    realVars = intArrayOf(0), realCoeffs = doubleArrayOf(2.0),
                    op = LinearOp.LE, bound = 8.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor())

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertTrue(matrix.columns.hasIntUpper(1))
        assertEquals(8L, matrix.columns.intUpper(1))
        assertEquals(Double.POSITIVE_INFINITY, matrix.columns.realUpper(0))
    }

    @Test
    fun `exact activity sweep leaves non-dyadic real column bounds untouched while keeping refutation`() {
        val feasible = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(3.0, 3.0),
                    op = LinearOp.LE, bound = 1.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val feasibleMatrix = assertNotNull(PresolveMatrixCodec.load(feasible, foldSingleVar = false))

        val feasibleResult = MatrixRowSweep.sweep(feasibleMatrix, feasibleMatrix.newCursor())

        assertFalse(feasibleResult.changed)
        assertFalse(feasibleResult.infeasible)
        assertEquals(Double.POSITIVE_INFINITY, feasibleMatrix.columns.realUpper(0))
        assertEquals(Double.POSITIVE_INFINITY, feasibleMatrix.columns.realUpper(1))

        val infeasible = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(3.0, 3.0),
                    op = LinearOp.LE, bound = -1.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val infeasibleMatrix = assertNotNull(PresolveMatrixCodec.load(infeasible, foldSingleVar = false))

        val infeasibleResult = MatrixRowSweep.sweep(infeasibleMatrix, infeasibleMatrix.newCursor())

        assertTrue(infeasibleResult.infeasible)
    }

    @Test
    fun `numerical mode real activity respects source tolerance without false refutation`() {
        val semantics = mpsSemantics.resolve()
        // r0 in [0, 1], r1 in [0, 1]; r0 + r1 >= 2.00000005 is within 1e-7 tolerance, so NOT infeasible.
        val feasibleWithinTol = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.GE, bound = 2.00000005,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(1.0, 1.0),
            semantics = semantics,
        )
        val m1 = assertNotNull(PresolveMatrixCodec.load(feasibleWithinTol, foldSingleVar = false))
        assertTrue(m1.columns.relaxesRows)
        val r1 = MatrixRowSweep.sweep(m1, m1.newCursor())
        assertFalse(r1.infeasible)

        // r0 + r1 >= 2.01 exceeds 1e-7 tolerance, so it IS refuted.
        val violated = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.GE, bound = 2.01,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(1.0, 1.0),
            semantics = semantics,
        )
        val m2 = assertNotNull(PresolveMatrixCodec.load(violated, foldSingleVar = false))
        val r2 = MatrixRowSweep.sweep(m2, m2.newCursor())
        assertTrue(r2.infeasible)

        // Large-coefficient MPS row whose violation is within equilibrated row scale is NOT refuted.
        val scaledRow = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(0), intCoeffs = doubleArrayOf(1.0),
                    realVars = intArrayOf(0), realCoeffs = doubleArrayOf(3e10),
                    op = LinearOp.GE, bound = 10_000_001_000.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(0.3333333333333333),
            semantics = semantics,
        )
        val m3 = assertNotNull(PresolveMatrixCodec.load(scaledRow, foldSingleVar = false))
        val r3 = MatrixRowSweep.sweep(m3, m3.newCursor())
        assertFalse(r3.infeasible)
    }

    @Test
    fun `source presolve preserves interior holes carved when folding negated reified equalities`() {
        // eq <-> (x == 2), eq <-> (ind == 1), ind == 0 forces eq = false and x != 2.
        // Source presolve must retain the hole x != 2 in x's declared value set rather than dropping it.
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 4), IntDomain(0, 1)),
            factors = listOf(
                ReifiedLinear(0, intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2),
                ReifiedLinear(0, intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 0),
            ),
        )
        val reduced = Presolver.runSource(problem, PresolveConfig.parse("off,+strengthen"))

        assertFalse(reduced.infeasible)
        val xDom = assertNotNull(reduced.problem.intDomainOrNull(0))
        assertFalse(2L in xDom, "carved interior hole x != 2 must survive source delta extraction")
        assertEquals(0L, reduced.problem.intBounds.lower(1))
        assertEquals(0L, reduced.problem.intBounds.upper(1))
    }

    @Test
    fun `gcd reduction clamping and diophantine rules respect option toggles`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 7), IntDomain(0, 2), IntDomain(0, 2)),
            factors = listOf(
                // 2*x0 + 3*x1 + 3*x2 == 10 -> x0 == 2 (mod 3), carves {0,1,3,4,6,7} leaving {2,5}.
                Linear(intArrayOf(2, 3, 3), intArrayOf(0, 1, 2), LinearOp.EQ, 10),
                // 7*b0 + 3*b1 <= 8 -> clamps to 2*b0 + 2*b1 <= 2 (then gcd -> b0 + b1 <= 1).
                PseudoBoolean(longArrayOf(7, 3), intArrayOf(Lit.make(0, true), Lit.make(1, true)), PbOp.LE, 8),
            ),
        )

        // With both flags disabled, neither clamping nor Diophantine hole carving runs.
        val mOff = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        MatrixRowSweep.sweep(
            mOff, mOff.newCursor(),
            RowSweepOptions(tightenActivity = false, strengthenCoefficients = false, reduceDiophantine = false),
        )
        assertEquals(0L, mOff.columns.intLower(0))
        assertEquals(7L, mOff.columns.intUpper(0))
        val pbOff = assertNotNull(mOff.rowOrNull(1)) as MatrixRow.LongRow
        assertEquals(7L, pbOff.coeffs[0])

        // With both flags enabled, both Diophantine carving and knapsack clamping apply in one sweep.
        val mOn = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val res = MatrixRowSweep.sweep(
            mOn, mOn.newCursor(),
            RowSweepOptions(strengthenCoefficients = true, reduceDiophantine = true, carveSmallDomains = true),
        )
        assertTrue(res.changed)
        assertFalse(res.infeasible)
        val dom0 = assertNotNull(mOn.columns.closedIntDomainOrNull(0))
        assertEquals(2L, dom0.min)
        assertEquals(5L, dom0.max)
        assertFalse(3L in dom0)
        assertFalse(4L in dom0)
        val pbOn = assertNotNull(mOn.rowOrNull(1)) as MatrixRow.LongRow
        assertTrue(pbOn.coeffs[0] <= 2L)
    }

    @Test
    fun `indivisible equality refutes and indivisible disequality tombstones during sweep`() {
        val unsat = Problem(
            0, 2, Array(2) { IntDomain(0, 5) },
            listOf(Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3)),
        )
        val mUnsat = assertNotNull(PresolveMatrixCodec.load(unsat, foldSingleVar = false))
        assertTrue(MatrixRowSweep.sweep(mUnsat, mUnsat.newCursor()).infeasible)

        val taut = Problem(
            0, 2, Array(2) { IntDomain(0, 5) },
            listOf(Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.NE, 3)),
        )
        val mTaut = assertNotNull(PresolveMatrixCodec.load(taut, foldSingleVar = false))
        val res = MatrixRowSweep.sweep(mTaut, mTaut.newCursor())
        assertTrue(res.changed)
        assertFalse(res.infeasible)
        assertEquals(0, mTaut.liveRowCount)
    }

    @Test
    fun `interrupted sweep preserves cursor so a subsequent sweep finishes remaining work`() {
        val problem = Problem(
            0, 4, Array(4) { IntDomain(0, 5) },
            listOf(
                Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.LE, 5),
                Linear(intArrayOf(2, 4), intArrayOf(2, 3), LinearOp.LE, 5),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()

        val stopped = MatrixRowSweep.sweep(matrix, cursor, control = ExecutionControl { true })
        assertTrue(stopped.interrupted)
        assertFalse(cursor.hasVisitedSlots)

        val finished = MatrixRowSweep.sweep(matrix, cursor)
        assertTrue(finished.changed)
        assertFalse(finished.interrupted)
        assertEquals(1L, (assertNotNull(matrix.rowOrNull(0)) as MatrixRow.LongRow).coeffs[0])
        assertEquals(1L, (assertNotNull(matrix.rowOrNull(1)) as MatrixRow.LongRow).coeffs[0])
    }
}
