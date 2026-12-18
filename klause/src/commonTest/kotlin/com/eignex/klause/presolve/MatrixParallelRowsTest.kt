package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixParallelRowsTest {

    @Test
    fun `opposite-polarity pseudo-boolean and cardinality rows share canonical refs and merge`() {
        val b0 = Lit.make(0, true)
        val nb0 = Lit.make(0, false)
        val b1 = Lit.make(1, true)
        val nb1 = Lit.make(1, false)
        // Row 0: b0 + b1 <= 1
        // Row 1: !b0 + !b1 <= 1  <=>  (1 - b0) + (1 - b1) <= 1  <=>  b0 + b1 >= 1
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Cardinality(intArrayOf(b0, b1), min = 0, max = 1),
                PseudoBoolean(longArrayOf(2L, 2L), intArrayOf(nb0, nb1), PbOp.LE, 2L),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()

        val result = parallel.reconcile(matrix)

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(1, matrix.liveRowCount)
        val surviving = assertIs<MatrixRow.LongRow>(matrix.rowOrNull(0))
        assertTrue(surviving.hasLower && surviving.hasUpper)
        assertEquals(1L, surviving.lower)
        assertEquals(1L, surviving.upper)
    }

    @Test
    fun `exact mode double rows merge proportional scaled vectors via max-abs normalization`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(2.0, 4.0),
                    op = LinearOp.LE, bound = 6.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(-1.0, -2.0),
                    op = LinearOp.LE, bound = -3.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        assertFalse(matrix.columns.relaxesRows)
        val parallel = MatrixParallelRows()

        val result = parallel.reconcile(matrix)

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(1, matrix.liveRowCount)
        val survivor = (0 until matrix.slotCount).firstNotNullOf { matrix.rowOrNull(it) } as MatrixRow.DoubleRow
        assertEquals(survivor.lower, survivor.upper)
        assertEquals(survivor.coeffs[0] * 3.0, survivor.lower)
    }

    @Test
    fun `exact mode crossing proportional double rows refute`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(2.0, 4.0),
                    op = LinearOp.LE, bound = 5.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(1.0, 2.0),
                    op = LinearOp.GE, bound = 3.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val result = MatrixParallelRows().reconcile(matrix)

        assertTrue(result.infeasible)
    }

    @Test
    fun `numerical mode double rows drop looser duplicate while preserving tighter envelope`() {
        val semantics = mpsSemantics.resolve()
        // Row 0: 2*r0 + 4*r1 <= 6 (slack / |s| = 1e-7 / 4)
        // Row 1: 1*r0 + 2*r1 <= 3 (slack / |s| = 1e-7 / 2, looser envelope)
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(2.0, 4.0),
                    op = LinearOp.LE, bound = 6.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(1.0, 2.0),
                    op = LinearOp.LE, bound = 3.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
            semantics = semantics,
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        assertTrue(matrix.columns.relaxesRows)

        val result = MatrixParallelRows().reconcile(matrix)

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(1, matrix.liveRowCount)
        assertTrue(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
        val kept = assertIs<MatrixRow.DoubleRow>(matrix.rowOrNull(0))
        assertEquals(2.0, kept.coeffs[0])
        assertEquals(4.0, kept.coeffs[1])
        assertEquals(6.0, kept.upper)
    }

    @Test
    fun `numerical mode opposite double rows within tolerance slack do not falsely refute`() {
        val semantics = mpsSemantics.resolve()
        // Row 0: 2*r0 + 4*r1 <= 6.0 (normHi = 1.5, slack = 2.5e-8)
        // Row 1: 1*r0 + 2*r1 >= 3.00000001 (normLo = 1.500000005, slack = 5e-8)
        // normLo - 5e-8 <= normHi + 2.5e-8 -> overlaps within tolerance slack band!
        val overlapping = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(2.0, 4.0),
                    op = LinearOp.LE, bound = 6.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(1.0, 2.0),
                    op = LinearOp.GE, bound = 3.00000001,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
            semantics = semantics,
        )
        val mOverlap = assertNotNull(PresolveMatrixCodec.load(overlapping, foldSingleVar = false))
        val resOverlap = MatrixParallelRows().reconcile(mOverlap)
        assertFalse(resOverlap.infeasible)
        assertEquals(2, mOverlap.liveRowCount)

        // Same-scale opposite bounds meeting at the exact same bound fuse cleanly into an equality.
        val sameScale = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(2.0, 4.0),
                    op = LinearOp.LE, bound = 6.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(-2.0, -4.0),
                    op = LinearOp.LE, bound = -6.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
            semantics = semantics,
        )
        val mSame = assertNotNull(PresolveMatrixCodec.load(sameScale, foldSingleVar = false))
        val resSame = MatrixParallelRows().reconcile(mSame)
        assertTrue(resSame.changed)
        assertFalse(resSame.infeasible)
        assertEquals(1, mSame.liveRowCount)
        val fused = assertIs<MatrixRow.DoubleRow>(mSame.rowOrNull(0))
        assertEquals(6.0, fused.lower)
        assertEquals(6.0, fused.upper)

        // Crossing bounds well outside tolerance slack refute.
        val crossing = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(2.0, 4.0),
                    op = LinearOp.LE, bound = 6.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(1.0, 2.0),
                    op = LinearOp.GE, bound = 4.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
            semantics = semantics,
        )
        val mCross = assertNotNull(PresolveMatrixCodec.load(crossing, foldSingleVar = false))
        assertTrue(MatrixParallelRows().reconcile(mCross).infeasible)
    }

    @Test
    fun `subsume runs ahead of affine elimination so fused equalities become pivots in round one`() {
        val subsumeIdx = PresolvePass.entries.indexOf(PresolvePass.REMOVE_REDUNDANT)
        val affineIdx = PresolvePass.entries.indexOf(PresolvePass.ELIMINATE_AFFINE_SINGLETONS)
        assertTrue(subsumeIdx < affineIdx)

        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 10) },
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
                Linear(intArrayOf(1, 2), intArrayOf(0, 2), LinearOp.LE, 9),
            ),
        )
        val config = PresolveConfig(
            emphasis = PresolveEmphasis.OFF,
            overrides = mapOf(
                PresolvePass.REMOVE_REDUNDANT to true,
                PresolvePass.ELIMINATE_AFFINE_SINGLETONS to true,
            ),
            maxRounds = 1,
        )
        val budget = PresolveBudget(Long.MAX_VALUE)
        val res = Presolver.runSource(
            problem, config, PresolveContext(presolveBudget = budget), budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(res.infeasible)
        assertEquals(listOf(PresolvePass.REMOVE_REDUNDANT, PresolvePass.ELIMINATE_AFFINE_SINGLETONS), res.passesFired)
        assertEquals(1, budget.rounds)
        assertTrue(budget.invocations.first { it.pass == "subsume" }.rowVisits >= 2L)
    }

    @Test
    fun `incremental parallel hashing only visits newly added slots on later calls`() {
        val factors = arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 5),
        )
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 5) }, factors.asList())
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        budget.observe("p-r1", PresolveLane.SOURCE, { PresolveSizeStats(2, 0, 4) }, null) {
            parallel.reconcile(matrix, token)
        }
        assertEquals(2L, budget.invocations.last().rowVisits)

        budget.observe("p-r2", PresolveLane.SOURCE, { PresolveSizeStats(2, 0, 4) }, null) {
            parallel.reconcile(matrix, token)
        }
        assertEquals(0L, budget.invocations.last().rowVisits)

        matrix.addRow(
            PresolveMatrixCodec.rowFromLinear(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4)),
            foldSingleVar = false,
        )
        val r3 = budget.observe("p-r3", PresolveLane.SOURCE, { PresolveSizeStats(3, 0, 4) }, null) {
            parallel.reconcile(matrix, token)
        }
        assertTrue(r3.changed)
        assertEquals(1L, budget.invocations.last().rowVisits)
        assertEquals(2, matrix.liveRowCount)
    }

    @Test
    fun `exact mode non-dyadic double promotion re-indexes surviving wide row for incremental reconcile`() {
        // Row 0: 3*r0 + 6*r1 <= 1  (scale 3, normalized upper = 1/3 — non-dyadic at scale 1)
        // Row 1: 1*r0 + 2*r1 >= 1/4  (scale 1, normalized lower = 1/4)
        // Wait: 1/4 * 3 = 3/4 (dyadic at scale 3!). To force non-dyadic at BOTH scales:
        // Row 0: 3*r0 + 6*r1 <= 1 (normalized upper = 1/3; at scale 5 -> 5/3 non-dyadic)
        // Row 1: 5*r0 + 10*r1 >= 1 (normalized lower = 1/5; at scale 3 -> 3/5 non-dyadic)
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(3.0, 6.0),
                    op = LinearOp.LE, bound = 1.0,
                ),
                Linear(
                    intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0, 1), realCoeffs = doubleArrayOf(5.0, 10.0),
                    op = LinearOp.GE, bound = 1.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        assertFalse(matrix.columns.relaxesRows)
        val parallel = MatrixParallelRows()

        val first = parallel.reconcile(matrix)
        assertTrue(first.changed)
        assertFalse(first.infeasible)
        assertEquals(1, matrix.liveRowCount)
        assertTrue(matrix.isLive(0))
        assertTrue(matrix.rowOrNull(0) !is MatrixRow.DoubleRow)

        // Add an exact integral row (15*r0 + 30*r1 <= 4, i.e., r0 + 2*r1 <= 4/15 < 1/3, > 1/5) on a second round.
        // Slot 0 must still be indexed in exactRealBuckets so incremental reconcile merges slot 2 into slot 0.
        matrix.addRow(
            PresolveMatrixCodec.rowFromExactLinear(
                com.eignex.klause.factor.arithmetic.ExactLinear.of(
                    intArrayOf(
                        com.eignex.klause.ir.Term.ofRealVar(0),
                        com.eignex.klause.ir.Term.ofRealVar(1),
                    ),
                    listOf(
                        com.eignex.util.numbers.BigFraction.ofLong(15L),
                        com.eignex.util.numbers.BigFraction.ofLong(30L),
                    ),
                    LinearOp.LE,
                    com.eignex.util.numbers.BigFraction.ofLong(4L),
                ),
            ),
            foldSingleVar = false,
        )
        val second = parallel.reconcile(matrix)
        assertTrue(second.changed)
        assertFalse(second.infeasible)
        assertEquals(1, matrix.liveRowCount)
    }
}
