package com.eignex.klause.presolve

import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class MatrixRowTest {

    private val twoColumns = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))

    @Test
    fun `negated Boolean literals canonicalize to positive variables and coalesce duplicates`() {
        val b0 = Lit.make(0, true)
        val nb0 = Lit.make(0, false)
        val b1 = Lit.make(1, true)
        val nb1 = Lit.make(1, false)

        // 3*b0 + 2*!b0 + 4*!b1 <= 7  <=>  (3 - 2)*b0 - 4*b1 <= 7 - 2 - 4 = 1
        val row = MatrixRow.ofLong(
            refs = intArrayOf(Term.ofLit(b0), Term.ofLit(nb0), Term.ofLit(nb1)),
            coeffs = longArrayOf(3L, 2L, 4L),
            hasLower = false,
            lower = 0L,
            hasUpper = true,
            upper = 7L,
        )

        val longRow = assertIs<MatrixRow.LongRow>(row)
        assertEquals(2, longRow.size)
        assertEquals(Term.ofLit(b0), longRow.ref(0))
        assertEquals(1L, longRow.coeff(0))
        assertEquals(Term.ofLit(b1), longRow.ref(1))
        assertEquals(-4L, longRow.coeff(1))
        assertEquals(1L, longRow.upper)
    }

    @Test
    fun `Boolean polarity shift overflow promotes compact Long row to WideRow`() {
        val nb0 = Lit.make(0, false)
        val row = MatrixRow.ofLong(
            refs = intArrayOf(Term.ofLit(nb0)),
            coeffs = longArrayOf(Long.MAX_VALUE),
            hasLower = true,
            lower = Long.MIN_VALUE,
            hasUpper = false,
            upper = 0L,
        )

        val wide = assertIs<MatrixRow.WideRow>(row)
        assertEquals(1, wide.size)
        assertEquals(-bigIntOf(Long.MAX_VALUE), wide.coeff(0))
        assertEquals(bigIntOf(Long.MIN_VALUE) - bigIntOf(Long.MAX_VALUE), wide.lower)
    }

    @Test
    fun `single Boolean row folding pins variables tombstones tautologies and refutes contradictions`() {
        val problem = Problem.of(3, IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null), emptyArray())
        val cols = MatrixColumns.fromProblem(problem)

        val pinTrue = MatrixRow.ofLong(intArrayOf(Term.ofLit(Lit.make(0, true))), longArrayOf(2L), true, 1L, false, 0L)
        val res0 = assertIs<RowFoldResult.Tombstone>(pinTrue.foldUnconditional(cols))
        assertEquals(0, res0.changedBool)
        assertEquals(true, cols.boolValueOrNull(0))

        val tautology = MatrixRow.ofLong(
            intArrayOf(Term.ofLit(Lit.make(1, true))), longArrayOf(1L), false, 0L, true, 5L,
        )
        val res1 = assertIs<RowFoldResult.Tombstone>(tautology.foldUnconditional(cols))
        assertEquals(-1, res1.changedBool)
        assertFalse(cols.isBoolPinned(1))

        val unsat = MatrixRow.ofLong(intArrayOf(Term.ofLit(Lit.make(2, true))), longArrayOf(2L), true, 1L, true, 1L)
        assertIs<RowFoldResult.Tombstone>(unsat.foldUnconditional(cols))
        assertTrue(cols.infeasible)
    }

    @Test
    fun `single integer exact folding uses floor and ceil division and refutes indivisible equalities`() {
        val openLo = Bits(3).apply {
            set(0)
            set(1)
            set(2)
        }
        val openHi = Bits(3).apply {
            set(0)
            set(1)
            set(2)
        }
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L, 0L), longArrayOf(0L, 0L, 0L), openLo, openHi)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray()))

        // 2*x0 in [3, 7] -> x0 in [2, 3]
        val posRow = MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0)), longArrayOf(2L), true, 3L, true, 7L)
        assertIs<RowFoldResult.Tombstone>(posRow.foldUnconditional(cols))
        assertEquals(2L, cols.intLower(0))
        assertEquals(3L, cols.intUpper(0))

        // -2*x1 in [-7, -3] -> x1 in [2, 3]
        val negRow = MatrixRow.ofLong(intArrayOf(Term.ofIntVar(1)), longArrayOf(-2L), true, -7L, true, -3L)
        assertIs<RowFoldResult.Tombstone>(negRow.foldUnconditional(cols))
        assertEquals(2L, cols.intLower(1))
        assertEquals(3L, cols.intUpper(1))

        // 2*x2 == 3 -> infeasible immediately
        val indivisible = MatrixRow.ofLong(intArrayOf(Term.ofIntVar(2)), longArrayOf(2L), true, 3L, true, 3L)
        assertIs<RowFoldResult.Tombstone>(indivisible.foldUnconditional(cols))
        assertTrue(cols.infeasible)
    }

    @Test
    fun `single integer disequality tombstones indivisible or closed and retains open interior`() {
        val openHi = Bits(2).apply { set(1) }
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(5L, 5L), null, openHi)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray()))

        // 2*x0 != 3 -> indivisible -> tombstone without changing domain
        val indiv = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(0)), longArrayOf(2L), false, 3L, false, 0L, excluded = true,
        )
        assertIs<RowFoldResult.Tombstone>(indiv.foldUnconditional(cols))
        assertEquals(null, cols.intDomainOrNull(0))

        // 2*x0 != 4 -> x0 != 2 carved from closed [0, 5] and tombstoned
        val closedCarve = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(0)), longArrayOf(2L), false, 4L, false, 0L, excluded = true,
        )
        assertIs<RowFoldResult.Tombstone>(closedCarve.foldUnconditional(cols))
        assertTrue(cols.isIntValueExcluded(0, 2L))

        // x1 != 3 on [0, +inf) -> retained
        val openInterior = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(1)), longArrayOf(1L), false, 3L, false, 0L, excluded = true,
        )
        assertIs<RowFoldResult.Retain>(openInterior.foldUnconditional(cols))
    }

    @Test
    fun `single real exact folding folds dyadic bounds and preserves non dyadic strict and disequality rows`() {
        val problem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = emptyArray(),
            numRealVars = 4,
            realLower = DoubleArray(4) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(4) { Double.POSITIVE_INFINITY },
        )
        val cols = MatrixColumns.fromProblem(problem)

        // 2*r0 >= 3 -> r0 >= 1.5 (exact dyadic) -> folded and tombstoned
        val dyadic = MatrixRow.ofLong(intArrayOf(Term.ofRealVar(0)), longArrayOf(2L), true, 3L, false, 0L)
        assertIs<RowFoldResult.Tombstone>(dyadic.foldUnconditional(cols))
        assertEquals(1.5, cols.realLower(0))

        // 3*r1 == 1 -> non-dyadic exact -> retained untouched
        val nonDyadic = MatrixRow.ofLong(intArrayOf(Term.ofRealVar(1)), longArrayOf(3L), true, 1L, true, 1L)
        assertIs<RowFoldResult.Retain>(nonDyadic.foldUnconditional(cols))
        assertEquals(Double.NEGATIVE_INFINITY, cols.realLower(1))
        assertEquals(Double.POSITIVE_INFINITY, cols.realUpper(1))

        // r2 < 5.0 -> strict -> retained
        val strict = MatrixRow.ofDouble(
            intArrayOf(Term.ofRealVar(2)), doubleArrayOf(1.0), Double.NEGATIVE_INFINITY, 5.0, upperStrict = true,
        )
        assertIs<RowFoldResult.Retain>(strict.foldUnconditional(cols))
        assertEquals(Double.POSITIVE_INFINITY, cols.realUpper(2))

        // r3 != 0.0 -> disequality -> retained
        val disEq = MatrixRow.ofDouble(
            intArrayOf(Term.ofRealVar(3)), doubleArrayOf(1.0), 0.0, Double.POSITIVE_INFINITY, excluded = true,
        )
        assertIs<RowFoldResult.Retain>(disEq.foldUnconditional(cols))
    }

    @Test
    fun `numerical tolerance mode folds real and float integer rows conservatively without exact fallback`() {
        val problem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(10L), null, null),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            semantics = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L),
        )
        val cols = MatrixColumns.fromProblem(problem)

        // 3.0 * r0 == 1.0 in numerical mode is retained so row tolerances and optima stay intact.
        val realEq = MatrixRow.ofDouble(intArrayOf(Term.ofRealVar(0)), doubleArrayOf(3.0), 1.0, 1.0)
        assertIs<RowFoldResult.Retain>(realEq.foldUnconditional(cols))
        assertEquals(Double.NEGATIVE_INFINITY, cols.realLower(0))
        assertEquals(Double.POSITIVE_INFINITY, cols.realUpper(0))

        // 1.0 * x0 <= 2.0 - 5e-8 keeps x0 == 2 feasible within 1e-7 tolerance.
        val intFloat = MatrixRow.ofDouble(
            intArrayOf(Term.ofIntVar(0)), doubleArrayOf(1.0), Double.NEGATIVE_INFINITY, 2.0 - 5e-8,
        )
        assertIs<RowFoldResult.Tombstone>(intFloat.foldUnconditional(cols))
        assertEquals(2L, cols.intUpper(0))
    }

    @Test
    fun `numerical single integer folding should retain wide bounds tighter than column bounds`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val wide = 100_000_000_000_000_000L
        val bounds = IntBounds.fromModelBounds(longArrayOf(-wide, 0L), longArrayOf(wide, 100L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))

        val upperWide = MatrixRow.ofDouble(
            intArrayOf(Term.ofIntVar(0)), doubleArrayOf(1.0), Double.NEGATIVE_INFINITY, 5e15,
        )
        assertIs<RowFoldResult.Retain>(upperWide.foldUnconditional(cols))
        assertEquals(wide, cols.intUpper(0))

        val lowerWide = MatrixRow.ofDouble(
            intArrayOf(Term.ofIntVar(0)), doubleArrayOf(1.0), -5e15, Double.POSITIVE_INFINITY,
        )
        assertIs<RowFoldResult.Retain>(lowerWide.foldUnconditional(cols))
        assertEquals(-wide, cols.intLower(0))

        val redundantWide = MatrixRow.ofDouble(
            intArrayOf(Term.ofIntVar(1)), doubleArrayOf(1.0), Double.NEGATIVE_INFINITY, 5e15,
        )
        assertIs<RowFoldResult.Tombstone>(redundantWide.foldUnconditional(cols))
        assertEquals(100L, cols.intUpper(1))
    }

    @Test
    fun `numerical single integer folding should retain rows whose rounded endpoint violates tolerance`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val limit = 1_000_000_000_000_000L
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(limit + 10L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))

        val row = MatrixRow.ofDouble(
            intArrayOf(Term.ofIntVar(0)), doubleArrayOf(1.0), Double.NEGATIVE_INFINITY, limit.toDouble() - 0.125,
        )
        assertIs<RowFoldResult.Retain>(row.foldUnconditional(cols))
        assertEquals(limit, cols.intUpper(0))
    }

    @Test
    fun `fixed column substitution cascades through activator and multi row chains into bound folds`() {
        val problem = Problem.of(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = emptyArray(),
        )
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        // b0 <-> (x0 == 4)
        matrix.addRow(
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0)), longArrayOf(1L), true, 4L, true, 4L, activator = 0),
        )
        // x0 + x1 == 9
        matrix.addRow(
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, 1L), true, 9L, true, 9L),
        )
        matrix.pinBool(0, true)

        assertTrue(matrix.propagateFixedColumns())

        assertFalse(matrix.infeasible)
        assertEquals(0, matrix.liveRowCount)
        assertTrue(matrix.columns.isIntFixed(0))
        assertEquals(4L, matrix.columns.intFixedValue(0))
        assertTrue(matrix.columns.isIntFixed(1))
        assertEquals(5L, matrix.columns.intFixedValue(1))
    }

    @Test
    fun `zero variable reified rows pin their activator and tombstone during fixed column propagation`() {
        val problem = Problem.of(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(4L), longArrayOf(4L), null, null),
            factors = emptyArray(),
        )
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        // b0 <-> (x0 == 4) and b1 <-> (x0 == 5) with x0 fixed to 4
        matrix.addRow(
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0)), longArrayOf(1L), true, 4L, true, 4L, activator = 0),
        )
        matrix.addRow(
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0)), longArrayOf(1L), true, 5L, true, 5L, activator = 1),
        )

        assertTrue(matrix.propagateFixedColumns())

        assertFalse(matrix.infeasible)
        assertEquals(0, matrix.liveRowCount)
        assertEquals(true, matrix.columns.boolValueOrNull(0))
        assertEquals(false, matrix.columns.boolValueOrNull(1))
    }

    @Test
    fun `numerical zero variable reified row pins outside slack band and retains inside slack band`() {
        val problem = Problem.of(
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
            semantics = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L),
        )
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))

        // Nominal satisfied (0 <= 0): b0 pinned true and tombstoned.
        val s0 = matrix.addRow(
            MatrixRow.ofDouble(intArrayOf(), doubleArrayOf(), Double.NEGATIVE_INFINITY, 0.0, activator = 0),
        )
        // Violated beyond slack (0 <= -1e-5): b1 pinned false and tombstoned.
        val s1 = matrix.addRow(
            MatrixRow.ofDouble(intArrayOf(), doubleArrayOf(), Double.NEGATIVE_INFINITY, -1e-5, activator = 1),
        )
        // Inside slack band (0 <= -1e-9): b2 unpinned and row retained.
        val s2 = matrix.addRow(
            MatrixRow.ofDouble(intArrayOf(), doubleArrayOf(), Double.NEGATIVE_INFINITY, -1e-9, activator = 2),
        )

        assertEquals(-1, s0)
        assertEquals(-1, s1)
        assertTrue(s2 >= 0)
        assertEquals(true, matrix.columns.boolValueOrNull(0))
        assertEquals(false, matrix.columns.boolValueOrNull(1))
        assertFalse(matrix.columns.isBoolPinned(2))
        assertEquals(1, matrix.liveRowCount)
    }

    @Test
    fun `a false activator should turn a Long row into its complement`() {
        val complements = LinearOp.entries.associateWith {
            complement(MatrixRow.ofRelation(twoColumns, longArrayOf(2L, 1L), it, 7L, activator = 0))
        }

        // 2*x0 + x1 <= 7 holds exactly when 2*x0 + x1 >= 8 does not.
        assertEquals(
            mapOf(
                LinearOp.LE to Triple(LinearOp.GE, 8L, false),
                LinearOp.GE to Triple(LinearOp.LE, 6L, false),
                LinearOp.EQ to Triple(LinearOp.NE, 7L, false),
                LinearOp.NE to Triple(LinearOp.EQ, 7L, false),
            ),
            complements,
        )
    }

    @Test
    fun `a false activator should turn a wide row into its complement`() {
        val coefficients = arrayOf(bigIntOf(Long.MAX_VALUE) + BIG_ONE, BIG_ONE)
        val complements = LinearOp.entries.associateWith {
            val row = MatrixRow.ofRelation(twoColumns, coefficients, it, bigIntOf(7L), activator = 0)
            complement(assertIs<MatrixRow.WideRow>(row))
        }

        assertEquals(
            mapOf(
                LinearOp.LE to Triple(LinearOp.GE, bigIntOf(8L), false),
                LinearOp.GE to Triple(LinearOp.LE, bigIntOf(6L), false),
                LinearOp.EQ to Triple(LinearOp.NE, bigIntOf(7L), false),
                LinearOp.NE to Triple(LinearOp.EQ, bigIntOf(7L), false),
            ),
            complements,
        )
    }

    @Test
    fun `a false activator should turn a binary64 row into its strict complement`() {
        val complements = LinearOp.entries.associateWith {
            complement(MatrixRow.ofRelation(twoColumns, doubleArrayOf(2.0, 1.0), it, 7.0, activator = 0))
        }

        assertEquals(
            mapOf(
                LinearOp.LE to Triple(LinearOp.GE, 7.0, true),
                LinearOp.GE to Triple(LinearOp.LE, 7.0, true),
                LinearOp.EQ to Triple(LinearOp.NE, 7.0, false),
                LinearOp.NE to Triple(LinearOp.EQ, 7.0, false),
            ),
            complements,
        )
    }

    @Test
    fun `relaxed fixed substitution evaluates all-fixed rows against pre-substitution equilibration slack`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val bounds = IntBounds.fromModelBounds(longArrayOf(1L), longArrayOf(1L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))

        // Residual 1 <= 1e-7 * 2 * 1e8 = 20 -> undecided on conservative scale, retained rather than refuted.
        val feasible = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(0)), longArrayOf(100_000_000L), true, 100_000_001L, true, 100_000_001L,
        )
        val subFeasible = feasible.substituteFixed(cols)
        assertEquals(1, subFeasible.size)
        assertIs<RowFoldResult.Retain>(subFeasible.foldUnconditional(cols))
        assertFalse(cols.infeasible)

        // Residual 100 > 1e-7 * 2 * 1e8 = 20 -> refuted.
        val violated = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(0)), longArrayOf(100_000_000L), true, 100_000_100L, true, 100_000_100L,
        )
        val subViolated = violated.substituteFixed(cols)
        assertEquals(0, subViolated.size)
        assertIs<RowFoldResult.Tombstone>(subViolated.foldUnconditional(cols))
        assertTrue(cols.infeasible)
    }

    @Test
    fun `relaxed fixed substitution keeps rounding error bound when LongRow fixes fractional real values`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val v = 10_000_000_000.1
        val cols = MatrixColumns.fromProblem(
            Problem.of(
                numBoolVars = 0,
                intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                factors = emptyArray(),
                numRealVars = 3,
                realLower = doubleArrayOf(v, v, v),
                realUpper = doubleArrayOf(v, v, v),
                semantics = mps,
            ),
        )
        // 3*x - y - 2*z == 0 holds identically at x = y = z = 1e10 + 0.1 despite binary64 cancellation error.
        val row = MatrixRow.ofLong(
            intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1), Term.ofRealVar(2)),
            longArrayOf(3L, -1L, -2L),
            true, 0L, true, 0L,
        )

        val substituted = row.substituteFixed(cols)

        assertEquals(3, substituted.size)
        assertFalse(cols.infeasible)
    }

    @Test
    fun `relaxed fixed substitution should retain an all-fixed row violated beyond its source tolerance`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val bounds = IntBounds.fromModelBounds(longArrayOf(1L), longArrayOf(1L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))
        val row = MatrixRow.ofLong(
            refs = intArrayOf(Term.ofIntVar(0)),
            coeffs = longArrayOf(6_000_000L),
            hasLower = false,
            lower = 0L,
            hasUpper = true,
            upper = 5_999_999L,
        )

        val substituted = row.substituteFixed(cols)

        assertEquals(1, substituted.size)
        assertIs<RowFoldResult.Retain>(substituted.foldUnconditional(cols))
        assertFalse(cols.infeasible)
    }

    @Test
    fun `relaxed partial substitution keeps large-coefficient fixed terms that anchor equilibration scale`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val bounds = IntBounds.fromModelBounds(longArrayOf(1L, 0L), longArrayOf(1L, 5L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))
        val row = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            longArrayOf(100_000_000L, 1L),
            true, 100_000_001L, true, 100_000_001L,
        )

        val substituted = row.substituteFixed(cols)

        assertEquals(2, substituted.size)
    }

    @Test
    fun `relaxed single integer folding widens large-coefficient Long and Wide rows numerically`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(5L), null, null)
        val colsLong = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))
        val longRow = MatrixRow.ofLong(
            intArrayOf(Term.ofIntVar(0)), longArrayOf(100_000_000L), true, 100_000_001L, true, 100_000_001L,
        )

        longRow.foldUnconditional(colsLong)

        assertFalse(colsLong.infeasible)
        assertEquals(1L, colsLong.intLower(0))
        assertEquals(1L, colsLong.intUpper(0))

        val colsWide = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))
        val wideCoeff = bigIntOf(Long.MAX_VALUE) + BIG_ONE
        val wideRow = MatrixRow.ofWide(
            intArrayOf(Term.ofIntVar(0)), arrayOf(wideCoeff), wideCoeff + BIG_ONE, wideCoeff + BIG_ONE,
        )

        wideRow.foldUnconditional(colsWide)

        assertFalse(colsWide.infeasible)
        assertTrue(colsWide.intLower(0) <= 1L && colsWide.intUpper(0) >= 1L)
    }

    @Test
    fun `relaxed fixed substitution should retain a violated strict floating inequality inside error margin`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 1_000_000L)
        val cols = MatrixColumns.fromProblem(
            Problem.of(
                numBoolVars = 0,
                intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                factors = emptyArray(),
                numRealVars = 2,
                realLower = doubleArrayOf(1.0, 1.0),
                realUpper = doubleArrayOf(1.0, 1.0),
                semantics = mps,
            ),
        )
        val row = MatrixRow.ofDouble(
            refs = intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
            coeffs = doubleArrayOf(1.0, 1.0),
            lower = Double.NEGATIVE_INFINITY,
            upper = 2.0,
            upperStrict = true,
        )

        val substituted = row.substituteFixed(cols)

        assertEquals(2, substituted.size)
        assertTrue(substituted.upperStrict)
    }

    @Test
    fun `an unrelated real variable in FlatZinc semantics should not add slack to discrete rows`() {
        val fzn = SourceSemantics(
            SourceFormat.FLATZINC,
            floats = FloatSemantics.Continuous,
            feasibilityTolerance = SourceTolerance(absolute = SemanticRational.of(BIG_ONE, bigIntOf(1_000_000L))),
        ).resolve()
        val cols = MatrixColumns.fromProblem(
            Problem.of(
                numBoolVars = 1,
                intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                factors = emptyArray(),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(1.0),
                semantics = fzn,
            ),
        )
        val row = MatrixRow.ofLong(
            refs = intArrayOf(Term.ofLit(Lit.make(0, true))),
            coeffs = longArrayOf(100_000_000L),
            hasLower = false,
            lower = 0L,
            hasUpper = true,
            upper = 99_999_999L,
        )

        val result = assertIs<RowFoldResult.Tombstone>(row.foldUnconditional(cols))

        assertEquals(0, result.changedBool)
        assertEquals(false, cols.boolValueOrNull(0))
    }

    @Test
    fun `numerical folding should retain a wide singleton integer bound that overflows to infinity`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))
        val row = MatrixRow.ofWide(
            refs = intArrayOf(Term.ofIntVar(0)),
            coeffs = arrayOf(BIG_ONE),
            lower = null,
            upper = -(BIG_ONE shl 1400),
        )

        val result = row.foldUnconditional(cols)

        assertIs<RowFoldResult.Retain>(result)
    }

    @Test
    fun `numerical folding should retain a binding integer row whose violation exceeds source slack`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(0, bounds, emptyArray(), semantics = mps))
        val row = MatrixRow.ofLong(
            refs = intArrayOf(Term.ofIntVar(0)),
            coeffs = longArrayOf(6_000_000L),
            hasLower = false,
            lower = 0L,
            hasUpper = true,
            upper = 5_999_999L,
        )

        val result = row.foldUnconditional(cols)

        assertIs<RowFoldResult.Retain>(result)
        assertEquals(1L, cols.intUpper(0))
    }

    // The relation, bound and strictness left after pinning the activator of [row] to false.
    private fun complement(row: MatrixRow): Triple<LinearOp, Any?, Boolean> {
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null)
        val cols = MatrixColumns.fromProblem(Problem.of(1, bounds, emptyArray()))
        cols.pinBool(0, false)

        val result = row.substituteFixed(cols)

        assertTrue(result.isUnconditional)
        val (lower, upper) = when (result) {
            is MatrixRow.LongRow -> result.lower to result.upper
            is MatrixRow.WideRow -> result.lower to result.upper
            is MatrixRow.DoubleRow -> result.lower to result.upper
        }
        val strict = result.lowerStrict || result.upperStrict
        return when {
            result.excluded -> Triple(LinearOp.NE, lower, strict)
            result.hasLower && result.hasUpper -> Triple(LinearOp.EQ, lower, strict).also { assertEquals(lower, upper) }
            result.hasUpper -> Triple(LinearOp.LE, upper, strict)
            else -> Triple(LinearOp.GE, lower, strict)
        }
    }
}
