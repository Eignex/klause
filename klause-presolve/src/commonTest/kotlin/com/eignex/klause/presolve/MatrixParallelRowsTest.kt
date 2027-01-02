package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.intProblem
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.model.PbOp
import com.eignex.klause.realRow
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixParallelRowsTest {
    // Two rows over two real columns in `[0, 10]`.
    private fun loadRealPair(
        first: Factor,
        second: Factor,
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
    ): PresolveMatrix {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(first, second),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
            semantics = semantics,
        )
        return assertNotNull(PresolveMatrixCodec.load(problem))
    }

    @Test
    fun `opposite-polarity pseudo-boolean and cardinality rows share canonical refs and merge`() {
        val b0 = Lit.make(0, true)
        val nb0 = Lit.make(0, false)
        val b1 = Lit.make(1, true)
        val nb1 = Lit.make(1, false)
        // Row 0: b0 + b1 <= 1
        // Row 1: !b0 + !b1 <= 1  <=>  (1 - b0) + (1 - b1) <= 1  <=>  b0 + b1 >= 1
        val problem = boolProblem(
            2,
            Cardinality(intArrayOf(b0, b1), min = 0, max = 1),
            PseudoBoolean(longArrayOf(2L, 2L), intArrayOf(nb0, nb1), PbOp.LE, 2L),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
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
        val matrix = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 4.0), LinearOp.LE, 6.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(-1.0, -2.0), LinearOp.LE, -3.0),
        )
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
        val matrix = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 4.0), LinearOp.LE, 5.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.GE, 3.0),
        )

        val result = MatrixParallelRows().reconcile(matrix)

        assertTrue(result.infeasible)
    }

    @Test
    fun `numerical mode double rows drop looser duplicate while preserving tighter envelope`() {
        val semantics = mpsSemantics.resolve()
        // Row 0: 2*r0 + 4*r1 <= 6 (slack / |s| = 1e-7 / 4)
        // Row 1: 1*r0 + 2*r1 <= 3 (slack / |s| = 1e-7 / 2, looser envelope)
        val matrix = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 4.0), LinearOp.LE, 6.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.LE, 3.0),
            semantics,
        )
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
        val mOverlap = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 4.0), LinearOp.LE, 6.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.GE, 3.00000001),
            semantics,
        )
        val resOverlap = MatrixParallelRows().reconcile(mOverlap)
        assertFalse(resOverlap.infeasible)
        assertEquals(2, mOverlap.liveRowCount)

        // Same-scale opposite bounds meeting at the exact same bound fuse cleanly into an equality.
        val mSame = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 4.0), LinearOp.LE, 6.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(-2.0, -4.0), LinearOp.LE, -6.0),
            semantics,
        )
        val resSame = MatrixParallelRows().reconcile(mSame)
        assertTrue(resSame.changed)
        assertFalse(resSame.infeasible)
        assertEquals(1, mSame.liveRowCount)
        val fused = assertIs<MatrixRow.DoubleRow>(mSame.rowOrNull(0))
        assertEquals(6.0, fused.lower)
        assertEquals(6.0, fused.upper)

        // Crossing bounds well outside tolerance slack refute.
        val mCross = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 4.0), LinearOp.LE, 6.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.GE, 4.0),
            semantics,
        )
        assertTrue(MatrixParallelRows().reconcile(mCross).infeasible)
    }

    @Test
    fun `incremental parallel hashing only visits newly added slots on later calls`() {
        val factors = arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 5),
        )
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 5) }, factors.asList())
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val parallel = MatrixParallelRows()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        budget.observe("p-r1", PresolveLane.SOURCE, { PresolveSizeStats(2, 0, 4) }, null) {
            parallel.reconcile(matrix, token)
        }
        val initialVisits = budget.invocations.last().rowVisits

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
        assertTrue(budget.invocations.last().rowVisits in 1L until initialVisits)
        assertEquals(2, matrix.liveRowCount)
    }

    @Test
    fun `exact mode non-dyadic double promotion re-indexes surviving wide row for incremental reconcile`() {
        // Row 0: 3*r0 + 6*r1 <= 1 (normalized upper = 1/3; at scale 5 -> 5/3 non-dyadic)
        // Row 1: 5*r0 + 10*r1 >= 1 (normalized lower = 1/5; at scale 3 -> 3/5 non-dyadic)
        val matrix = loadRealPair(
            realRow(intArrayOf(0, 1), doubleArrayOf(3.0, 6.0), LinearOp.LE, 1.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(5.0, 10.0), LinearOp.GE, 1.0),
        )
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
            PresolveMatrixCodec.rowFromLinear(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                    listOf(BigFraction.ofLong(15L), BigFraction.ofLong(30L)),
                    LinearOp.LE,
                    BigFraction.ofLong(4L),
                ),
            ),
            foldSingleVar = false,
        )
        val second = parallel.reconcile(matrix)
        assertTrue(second.changed)
        assertFalse(second.infeasible)
        assertEquals(1, matrix.liveRowCount)
    }

    @Test
    fun `integral parallel reconciliation should promote extreme Long disequality tightening to wide row`() {
        val openBounds = IntBounds.fromModelBounds(
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE),
            longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE),
            null,
            null,
        )
        val upperMatrix = PresolveMatrix(
            Problem.of(0, openBounds, emptyArray()),
            MatrixColumns.fromProblem(Problem.of(0, openBounds, emptyArray())),
        )
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        upperMatrix.addRow(
            MatrixRow.ofLong(
                refs, longArrayOf(1L, 1L), hasLower = true, lower = Long.MAX_VALUE, hasUpper = false, upper = 0L,
            ),
            foldSingleVar = false,
        )
        upperMatrix.addRow(
            MatrixRow.ofLong(
                refs, longArrayOf(1L, 1L), hasLower = false, lower = Long.MAX_VALUE,
                hasUpper = false, upper = 0L, excluded = true,
            ),
            foldSingleVar = false,
        )

        val upperRes = MatrixParallelRows().reconcile(upperMatrix)

        assertTrue(upperRes.changed)
        assertFalse(upperRes.infeasible)
        assertEquals(1, upperMatrix.liveRowCount)
        val upperSurviving = assertIs<MatrixRow.WideRow>(upperMatrix.rowOrNull(0))
        assertEquals(bigIntOf(Long.MAX_VALUE) + BIG_ONE, upperSurviving.lower)

        val lowerMatrix = PresolveMatrix(
            Problem.of(0, openBounds, emptyArray()),
            MatrixColumns.fromProblem(Problem.of(0, openBounds, emptyArray())),
        )
        lowerMatrix.addRow(
            MatrixRow.ofLong(
                refs, longArrayOf(1L, 1L), hasLower = false, lower = 0L, hasUpper = true, upper = Long.MIN_VALUE,
            ),
            foldSingleVar = false,
        )
        lowerMatrix.addRow(
            MatrixRow.ofLong(
                refs, longArrayOf(1L, 1L), hasLower = false, lower = Long.MIN_VALUE,
                hasUpper = false, upper = 0L, excluded = true,
            ),
            foldSingleVar = false,
        )

        val lowerRes = MatrixParallelRows().reconcile(lowerMatrix)

        assertTrue(lowerRes.changed)
        assertFalse(lowerRes.infeasible)
        assertEquals(1, lowerMatrix.liveRowCount)
        val lowerSurviving = assertIs<MatrixRow.WideRow>(lowerMatrix.rowOrNull(0))
        assertEquals(bigIntOf(Long.MIN_VALUE) - BIG_ONE, lowerSurviving.upper)
    }

    @Test
    fun `numerical same-scale fusion should not overflow when negating Long min value coefficients`() {
        val semantics = mpsSemantics.resolve()
        val bounds = IntBounds.fromModelBounds(longArrayOf(-10L, -10L), longArrayOf(10L, 10L), null, null)
        val problem = Problem.of(0, bounds, emptyArray(), semantics = semantics)
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        matrix.addRow(
            MatrixRow.ofLong(
                refs, longArrayOf(Long.MIN_VALUE, 2L), hasLower = false, lower = 0L, hasUpper = true, upper = 4L,
            ),
            foldSingleVar = false,
        )
        matrix.addRow(
            MatrixRow.ofLong(
                refs, longArrayOf(Long.MIN_VALUE, 2L), hasLower = true, lower = 0L, hasUpper = false, upper = 0L,
            ),
            foldSingleVar = false,
        )

        val result = MatrixParallelRows().reconcile(matrix)

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(1, matrix.liveRowCount)
        val fused = assertIs<MatrixRow.DoubleRow>(matrix.rowOrNull(0))
        assertEquals(-Long.MIN_VALUE.toDouble(), fused.coeffs[0])
        assertEquals(-2.0, fused.coeffs[1])
        assertEquals(-4.0, fused.lower)
        assertEquals(0.0, fused.upper)
    }

    private fun numericalPair(rows: List<MatrixRow>): PresolveMatrix {
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null)
        val problem = Problem.of(0, bounds, emptyArray(), semantics = mpsSemantics.resolve())
        return PresolveMatrix(problem, MatrixColumns.fromProblem(problem)).apply {
            for (row in rows) addRow(row, foldSingleVar = false)
        }
    }

    @Test
    fun `numerical same-scale dominance should preserve tighter divisor slack over looser divisor slack`() {
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        for (upperSide in listOf(true, false)) {
            val matrix = numericalPair(
                listOf(bigIntOf(10L), BIG_ONE).map { divisor ->
                    MatrixRow.ofLong(
                        refs, longArrayOf(2L, 4L),
                        hasLower = !upperSide, lower = if (upperSide) 0L else 6L,
                        hasUpper = upperSide, upper = if (upperSide) 6L else 0L,
                        lowerDivisor = if (upperSide) BIG_ONE else divisor,
                        upperDivisor = if (upperSide) divisor else BIG_ONE,
                    )
                },
            )

            val result = MatrixParallelRows().reconcile(matrix)

            val name = "upperSide=$upperSide"
            assertTrue(result.changed, name)
            assertFalse(result.infeasible, name)
            assertEquals(1, matrix.liveRowCount, name)
            assertFalse(matrix.isLive(0), name)
            assertTrue(matrix.isLive(1), name)
            val survivor = assertIs<MatrixRow.LongRow>(matrix.rowOrNull(1), name)
            assertEquals(BIG_ONE, if (upperSide) survivor.upperDivisor else survivor.lowerDivisor, name)
        }
    }

    @Test
    fun `numerical same-scale rows should both survive when the lower bound has the looser divisor slack`() {
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        val matrix = numericalPair(
            listOf(
                MatrixRow.ofLong(
                    refs, longArrayOf(20_000_000L, 40_000_000L), hasLower = false, lower = 0L,
                    hasUpper = true, upper = 59_999_995L, upperDivisor = bigIntOf(100_000_000L),
                ),
                MatrixRow.ofLong(
                    refs, longArrayOf(20_000_000L, 40_000_000L), hasLower = false, lower = 0L,
                    hasUpper = true, upper = 60_000_000L, upperDivisor = BIG_ONE,
                ),
            ),
        )

        val result = MatrixParallelRows().reconcile(matrix)

        assertFalse(result.infeasible)
        assertEquals(2, matrix.liveRowCount)
    }

    @Test
    fun `numerical reconciliation should not refute near-parallel rows whose rounded quotients collide`() {
        val semantics = mpsSemantics.resolve()
        val bounds = IntBounds.fromModelBounds(
            longArrayOf(0L, 0L), longArrayOf(962_072_674_304L, 3_298_534_883_328L), null, null,
        )
        val problem = Problem.of(0, bounds, emptyArray(), semantics = semantics)
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))

        val cases = listOf(
            doubleArrayOf(3.0, -0.8750000000000001) to -0.0001,
            doubleArrayOf(6.0, -1.7500000000000002) to -0.0002,
        )
        for ((secondCoeffs, secondUpper) in cases) {
            val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem)).apply {
                addRow(
                    MatrixRow.ofDouble(refs, doubleArrayOf(3.0, -0.875), 0.0, Double.POSITIVE_INFINITY),
                    foldSingleVar = false,
                )
                addRow(
                    MatrixRow.ofDouble(refs, secondCoeffs, Double.NEGATIVE_INFINITY, secondUpper),
                    foldSingleVar = false,
                )
            }

            val result = MatrixParallelRows().reconcile(matrix)

            assertFalse(result.infeasible)
            assertEquals(2, matrix.liveRowCount)
        }
    }

    @Test
    fun `numerical reconciliation should refute proportional rows across scales when sides cross beyond slack`() {
        val semantics = mpsSemantics.resolve()
        val bounds = IntBounds.fromModelBounds(
            longArrayOf(0L, 0L), longArrayOf(962_072_674_304L, 3_298_534_883_328L), null, null,
        )
        val problem = Problem.of(0, bounds, emptyArray(), semantics = semantics)
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem)).apply {
            addRow(
                MatrixRow.ofDouble(refs, doubleArrayOf(3.0, -0.875), 0.0, Double.POSITIVE_INFINITY),
                foldSingleVar = false,
            )
            addRow(
                MatrixRow.ofDouble(refs, doubleArrayOf(6.0, -1.75), Double.NEGATIVE_INFINITY, -1.0),
                foldSingleVar = false,
            )
        }

        val result = MatrixParallelRows().reconcile(matrix)

        assertTrue(result.infeasible)
    }

    @Test
    fun `integral reconciliation should keep a disequality when no droppable interval row stores tightening`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Increasing(intArrayOf(0, 1, 2), strict = false),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))

        val result = MatrixParallelRows().reconcile(matrix)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))

        assertFalse(result.infeasible)
        assertTrue(isFeasible(reduced, longArrayOf(0L, 1L, 1L)))
        assertFalse(isFeasible(reduced, longArrayOf(0L, 0L, 0L)))
    }

    @Test
    fun `parallel rows should skip clauses when subsumption is enabled and deduplicate other factors`() {
        val problem = Problem(
            2,
            3,
            Array(3) { IntDomain(0, 5) },
            listOf<Factor>(
                Clause(intArrayOf(pos(0), pos(1))),
                Clause(intArrayOf(pos(0), pos(1))),
                Increasing(intArrayOf(0, 1, 2), strict = false),
                Increasing(intArrayOf(0, 1, 2), strict = false),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            ),
        )
        for (skipClauses in listOf(true, false)) {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
            assertTrue(MatrixParallelRows(skipClauses).reconcile(matrix).changed)
            assertEquals(if (skipClauses) 2 else 1, matrix.liveClauseCount)
            assertEquals(1, matrix.liveRowCount)
            assertEquals(if (skipClauses) 3 else 2, matrix.liveNonLinearCount)
        }
    }

    @Test
    fun `parallel rows should index linear rows added after skipping a clause-only matrix`() {
        val clauses = List(8) { i -> Clause(intArrayOf(pos(2 * i), pos(2 * i + 1))) } +
            Clause(intArrayOf(pos(0), pos(1)))
        val problem = Problem(16, 0, emptyArray(), clauses)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val parallel = MatrixParallelRows(skipClauses = true)
        assertFalse(parallel.reconcile(matrix).changed)
        assertEquals(clauses.size, matrix.liveClauseCount)

        val row = MatrixRow.ofLong(
            intArrayOf(Term.ofLit(pos(0)), Term.ofLit(pos(1))), longArrayOf(1L, 1L),
            hasLower = false, lower = 0L, hasUpper = true, upper = 1L,
        )
        matrix.addRow(row, foldSingleVar = false)
        matrix.addRow(row, foldSingleVar = false)
        assertTrue(parallel.reconcile(matrix).changed)
        assertEquals(1, matrix.liveRowCount)
    }

    @Test
    fun `remove redundant pass skips clauses when clause subsumption is planned and deduplicates otherwise`() {
        val clauses = List(64) { i -> Clause(intArrayOf(pos(2 * i), pos(2 * i + 1))) } +
            Clause(intArrayOf(pos(0), pos(1)))
        val problem = Problem(128, 0, emptyArray(), clauses)

        val skippedMatrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val skippedBudget = PresolveBudget(Long.MAX_VALUE)
        val skipped = PresolvePass.REMOVE_REDUNDANT.applyMatrix(
            skippedMatrix,
            MatrixPassState(false, listOf(PresolvePass.REMOVE_REDUNDANT, PresolvePass.SUBSUME_CLAUSES)),
            PresolveContext.EMPTY,
            skippedBudget.orSpent(ExecutionControl.Never),
        )
        assertFalse(skipped.changed)
        assertEquals(clauses.size, skippedMatrix.liveClauseCount)

        val dedupedMatrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val dedupedBudget = PresolveBudget(Long.MAX_VALUE)
        val deduped = PresolvePass.REMOVE_REDUNDANT.applyMatrix(
            dedupedMatrix,
            MatrixPassState(false, listOf(PresolvePass.REMOVE_REDUNDANT)),
            PresolveContext.EMPTY,
            dedupedBudget.orSpent(ExecutionControl.Never),
        )
        assertTrue(deduped.changed)
        assertEquals(64, dedupedMatrix.liveClauseCount)
        assertTrue(skippedBudget.spent() < dedupedBudget.spent())
    }

    @Test
    fun `remove redundant pass deduplicates clauses after clause subsumption is interrupted`() {
        val clauses = List(64) { i -> Clause(intArrayOf(pos(2 * i), pos(2 * i + 1))) } +
            Clause(intArrayOf(pos(0), pos(1)))
        val problem = Problem(128, 0, emptyArray(), clauses)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val state = MatrixPassState(false, listOf(PresolvePass.REMOVE_REDUNDANT, PresolvePass.SUBSUME_CLAUSES))

        val initial = PresolvePass.REMOVE_REDUNDANT.applyMatrix(
            matrix, state, PresolveContext.EMPTY, ExecutionControl.Never,
        )
        assertFalse(initial.changed)
        assertEquals(clauses.size, matrix.liveClauseCount)

        val interrupted = PresolvePass.SUBSUME_CLAUSES.applyMatrix(
            matrix, state, PresolveContext.EMPTY, PresolveBudget(10L).orSpent(ExecutionControl.Never),
        )
        assertTrue(interrupted.interrupted)
        assertEquals(clauses.size, matrix.liveClauseCount)

        val fallback = PresolvePass.REMOVE_REDUNDANT.applyMatrix(
            matrix, state, PresolveContext.EMPTY, ExecutionControl.Never,
        )
        assertTrue(fallback.changed)
        assertEquals(64, matrix.liveClauseCount)
    }

    @Test
    fun `finite remove redundant pass deduplicates clauses after interrupted source clause subsumption`() {
        val clauses = List(64) { i -> Clause(intArrayOf(pos(2 * i), pos(2 * i + 1))) } +
            Clause(intArrayOf(pos(0), pos(1)))
        val problem = Problem(128, 0, emptyArray(), clauses)
        val budget = PresolveBudget(100_000L)
        Presolver.runSource(
            problem,
            PresolveConfig.parse("off,+clause-subsume"),
            PresolveContext(presolveBudget = budget),
            cancellation = budget.slice(600L),
        )

        val finiteMatrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val finiteState = MatrixPassState(true, listOf(PresolvePass.REMOVE_REDUNDANT, PresolvePass.SUBSUME_CLAUSES))
        val res = PresolvePass.REMOVE_REDUNDANT.applyMatrix(
            finiteMatrix, finiteState, PresolveContext.EMPTY, budget.orSpent(ExecutionControl.Never),
        )
        assertTrue(res.changed)
        assertEquals(64, finiteMatrix.liveClauseCount)
    }
}
