package com.eignex.klause.presolve

import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MatrixColumnsTest {

    @Test
    fun `Boolean pins distinguish initial pins from newly established pins and latch conflict`() {
        val problem = Problem.of(3, IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null), emptyArray())
        val cols = MatrixColumns.fromProblem(problem)

        cols.seedInitialBoolPin(0, true)
        assertTrue(cols.isBoolPinned(0))
        assertEquals(true, cols.boolValueOrNull(0))
        assertTrue(cols.isInitiallyPinnedBool(0))
        assertFalse(cols.isNewlyPinnedBool(0))
        assertEquals(0, cols.newBoolPinCount)

        assertTrue(cols.pinBool(1, false))
        assertFalse(cols.pinBool(1, false))
        assertEquals(false, cols.boolValueOrNull(1))
        assertTrue(cols.isNewlyPinnedBool(1))
        assertEquals(1, cols.newBoolPinCount)
        assertFalse(cols.infeasible)

        assertTrue(cols.pinBool(1, true))
        assertTrue(cols.infeasible)
    }

    @Test
    fun `integer load intersects declared value sets with model bounds and preserves holes`() {
        val stated = arrayOf(intDomainFromSurvivors(longArrayOf(1L, 4L, 7L, 10L)))
        val modelBounds = IntBounds.fromModelBounds(longArrayOf(2L), longArrayOf(8L), null, null)
        val declared = SourceIntDomains.ofDomains(stated, modelBounds = modelBounds)
        val problem = Problem.of(0, 1, declared, emptyArray())

        val cols = MatrixColumns.fromProblem(problem)

        assertFalse(cols.infeasible)
        assertEquals(4L, cols.intLower(0))
        assertEquals(7L, cols.intUpper(0))
        val domain = assertNotNull(cols.intDomainOrNull(0))
        assertEquals(2L, domain.valueCount)
        assertTrue(4L in domain)
        assertTrue(7L in domain)
        assertFalse(5L in domain)
    }

    @Test
    fun `integer load latches infeasibility when bounds fall strictly inside a domain hole`() {
        val stated = arrayOf(intDomainFromSurvivors(longArrayOf(1L, 10L)))
        val modelBounds = IntBounds.fromModelBounds(longArrayOf(3L), longArrayOf(7L), null, null)
        val declared = SourceIntDomains.ofDomains(stated, modelBounds = modelBounds)
        val problem = Problem.of(0, 1, declared, emptyArray())

        val cols = MatrixColumns.fromProblem(problem)

        assertTrue(cols.infeasible)
    }

    @Test
    fun `tightening integer bounds clears open sides and narrows sparse holes`() {
        val openLo = Bits(2).apply { set(0) }
        val openHi = Bits(2).apply { set(0) }
        val stated = arrayOf(IntDomain(0L, 10L), intDomainFromSurvivors(longArrayOf(0L, 2L, 5L, 8L)))
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 8L), openLo, openHi)
        val problem = Problem.of(0, 2, SourceIntDomains.ofDomains(stated, modelBounds = bounds), emptyArray())
        val cols = MatrixColumns.fromProblem(problem)

        assertFalse(cols.hasIntLower(0))
        assertFalse(cols.hasIntUpper(0))
        assertTrue(cols.tightenIntLower(0, -5L))
        assertTrue(cols.tightenIntUpper(0, 3L))
        assertTrue(cols.isIntClosed(0))
        assertEquals(-5L, cols.intLower(0))
        assertEquals(3L, cols.intUpper(0))

        assertTrue(cols.tightenIntLower(1, 3L))
        assertEquals(5L, cols.intLower(1))
        assertEquals(8L, cols.intUpper(1))
        assertTrue(cols.tightenIntUpper(1, 6L))
        assertTrue(cols.isIntFixed(1))
        assertEquals(5L, cols.intFixedValue(1))
        assertNull(cols.intDomainOrNull(1))
    }

    @Test
    fun `excluding integer values shifts endpoints carves closed interiors and retains open interiors`() {
        val openHi = Bits(2).apply { set(1) }
        val bounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(4L, 10L), null, openHi)
        val problem = Problem.of(0, bounds, emptyArray())
        val cols = MatrixColumns.fromProblem(problem)

        assertEquals(IntExcludeResult.EXCLUDED, cols.excludeIntValue(0, 0L))
        assertEquals(1L, cols.intLower(0))
        assertEquals(IntExcludeResult.EXCLUDED, cols.excludeIntValue(0, 2L))
        assertEquals(IntExcludeResult.ALREADY_EXCLUDED, cols.excludeIntValue(0, 2L))
        val carved = assertNotNull(cols.intDomainOrNull(0))
        assertFalse(2L in carved)
        assertTrue(3L in carved)

        assertEquals(IntExcludeResult.EXCLUDED, cols.excludeIntValue(1, 0L))
        assertEquals(1L, cols.intLower(1))
        assertEquals(IntExcludeResult.RETAIN_OPEN_INTERIOR, cols.excludeIntValue(1, 5L))
    }

    @Test
    fun `real endpoints latch infeasibility strictly in exact mode and respect tolerance in numerical mode`() {
        val exactProblem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val exactCols = MatrixColumns.fromProblem(exactProblem)
        assertTrue(exactCols.tightenRealLower(0, 1.0))
        assertTrue(exactCols.tightenRealUpper(0, 1.0 - 1e-12))
        assertTrue(exactCols.infeasible)

        val numSemantics = SourceSemantics(
            format = SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L)),
            ),
        ).resolve(SemanticOverrides())
        val numProblem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            semantics = numSemantics,
        )
        val numCols = MatrixColumns.fromProblem(numProblem)
        assertTrue(numCols.tightenRealLower(0, 1.0))
        assertTrue(numCols.tightenRealUpper(0, 1.0 - 1e-9))
        assertFalse(numCols.infeasible)
        assertEquals(numCols.realLower(0), numCols.realUpper(0))
        assertTrue(1.0 - numCols.realLower(0) <= numCols.boundSlack(1.0))
        assertTrue(numCols.realUpper(0) - (1.0 - 1e-9) <= numCols.boundSlack(1.0 - 1e-9))

        assertTrue(numCols.tightenRealUpper(0, 0.5))
        assertTrue(numCols.infeasible)
    }

    @Test
    fun `crossing real bounds intersect tolerance bands soundly for absolute and asymmetric relative slacks`() {
        val absSemantics = SourceSemantics(
            format = SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L)),
            ),
        ).resolve(SemanticOverrides())
        val absProblem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            semantics = absSemantics,
        )
        val absCols = MatrixColumns.fromProblem(absProblem)
        assertTrue(absCols.tightenRealLower(0, 1.0))
        assertTrue(absCols.tightenRealUpper(0, 1.0 - 1.5e-7))
        assertFalse(absCols.infeasible)
        val absPoint = absCols.realLower(0)
        assertEquals(absPoint, absCols.realUpper(0))
        assertTrue(1.0 - absPoint <= absCols.boundSlack(1.0))
        assertTrue(absPoint - (1.0 - 1.5e-7) <= absCols.boundSlack(1.0 - 1.5e-7))

        val relSemantics = SourceSemantics(
            format = SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.ZERO,
                relative = SemanticRational.of(BIG_ONE, bigIntOf(10L)),
            ),
        ).resolve(SemanticOverrides())
        val relProblem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = emptyArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(100.0, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(82.0, Double.POSITIVE_INFINITY),
            semantics = relSemantics,
        )
        val relCols = MatrixColumns.fromProblem(relProblem)
        assertFalse(relCols.infeasible)
        val loadPoint = relCols.realLower(0)
        assertEquals(loadPoint, relCols.realUpper(0))
        assertTrue(100.0 - loadPoint <= relCols.boundSlack(100.0))
        assertTrue(loadPoint - 82.0 <= relCols.boundSlack(82.0))

        assertTrue(relCols.tightenRealUpper(1, 82.0))
        assertTrue(relCols.tightenRealLower(1, 100.0))
        assertFalse(relCols.infeasible)
        val tightenedPoint = relCols.realLower(1)
        assertEquals(tightenedPoint, relCols.realUpper(1))
        assertTrue(100.0 - tightenedPoint <= relCols.boundSlack(100.0))
        assertTrue(tightenedPoint - 82.0 <= relCols.boundSlack(82.0))
    }
}
