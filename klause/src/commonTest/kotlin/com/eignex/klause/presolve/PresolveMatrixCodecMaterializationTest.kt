package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.plan.executionCapabilities
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PresolveMatrixCodecMaterializationTest {
    @Test
    fun `coalesced ReifiedCardinality materializes after fixed literal edit`() {
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val b2 = Lit.make(2, true)
        val rc = ReifiedCardinality(3, intArrayOf(b0, b0, b1, b2), min = 1, max = 2)
        val problem = Problem.of(
            numBoolVars = 4,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(rc),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        matrix.pinBool(2, false)
        assertTrue(matrix.propagateFixedColumns())

        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val rebuilt = materialized.factors.filterIsInstance<ReifiedCardinality>().single()
        assertEquals(3, rebuilt.auxBoolVar)
        assertEquals(1, rebuilt.min)
        assertEquals(2, rebuilt.max)
        assertEquals(listOf(b0, b0, b1), rebuilt.literals.toList())
    }

    @Test
    fun `vacuous and contradictory reified boolean intervals materialize as unit clauses on the activator`() {
        val vacuousRow = MatrixRow.ofLong(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofLit(Lit.make(1, true))),
            longArrayOf(2L, 1L),
            hasLower = true,
            lower = 0L,
            hasUpper = true,
            upper = 3L,
            activator = 3,
        )
        val vacuousFactor = assertIs<Clause>(PresolveMatrixCodec.materializeRow(vacuousRow).single())
        assertEquals(listOf(Lit.make(3, true)), vacuousFactor.literals.toList())

        val impossibleRow = MatrixRow.ofLong(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofLit(Lit.make(1, true))),
            longArrayOf(2L, 1L),
            hasLower = true,
            lower = 4L,
            hasUpper = true,
            upper = 5L,
            activator = 3,
        )
        val impossibleFactor = assertIs<Clause>(PresolveMatrixCodec.materializeRow(impossibleRow).single())
        assertEquals(listOf(Lit.make(3, false)), impossibleFactor.literals.toList())
    }

    @Test
    fun `single sided activated mixed row materializes as an equivalent linear on its activator`() {
        val mixedActivated = MatrixRow.ofLong(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofIntVar(0)),
            longArrayOf(1L, 1L),
            hasLower = false,
            lower = 0L,
            hasUpper = true,
            upper = 2L,
            activator = 3,
        )
        val mixedFactor = assertIs<Linear>(PresolveMatrixCodec.materializeRow(mixedActivated).single())
        assertEquals(Linear.Reification.EQUIVALENT, mixedFactor.reification)
        assertEquals(3, mixedFactor.activatorBoolVar)
        assertTrue(mixedFactor.executionCapabilities().propagation != PropagationCapability.UNSUPPORTED)
    }

    @Test
    fun `two sided activated mixed interval cannot materialize as equivalent comparisons`() {
        val mixedActivatedRange = MatrixRow.ofLong(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofIntVar(0)),
            longArrayOf(1L, 1L),
            hasLower = true,
            lower = 1L,
            hasUpper = true,
            upper = 2L,
            activator = 3,
        )
        assertFailsWith<IllegalArgumentException> {
            PresolveMatrixCodec.materializeRow(mixedActivatedRange)
        }
    }

    @Test
    fun `modified mixed rows and excluded boolean rows should materialize as propagatable linear factors`() {
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val rows = listOf(
            MatrixRow.ofLong(
                intArrayOf(Term.ofLit(b0), Term.ofIntVar(0)),
                longArrayOf(2L, 3L),
                hasLower = false,
                lower = 0L,
                hasUpper = true,
                upper = 5L,
            ),
            MatrixRow.ofLong(
                intArrayOf(Term.ofLit(b0), Term.ofIntVar(0)),
                longArrayOf(1L, 2L),
                hasLower = true,
                lower = 1L,
                hasUpper = true,
                upper = 4L,
            ),
            MatrixRow.ofLong(
                intArrayOf(Term.ofLit(b0), Term.ofLit(b1)),
                longArrayOf(1L, 2L),
                hasLower = false,
                lower = 2L,
                hasUpper = false,
                upper = 0L,
                excluded = true,
            ),
            MatrixRow.ofDouble(
                intArrayOf(Term.ofLit(b0), Term.ofIntVar(0)),
                doubleArrayOf(0.5, 1.0),
                lower = Double.NEGATIVE_INFINITY,
                upper = 1.5,
            ),
            MatrixRow.ofDouble(
                intArrayOf(Term.ofLit(b0), Term.ofIntVar(0), Term.ofRealVar(0)),
                doubleArrayOf(0.5, 1.0, 2.0),
                lower = Double.NEGATIVE_INFINITY,
                upper = 3.5,
            ),
        )

        for (row in rows) {
            val emitted = PresolveMatrixCodec.materializeRow(row)
            assertTrue(emitted.isNotEmpty())
            for (factor in emitted) {
                assertIs<Linear>(factor)
                assertTrue(factor.executionCapabilities().propagation != PropagationCapability.UNSUPPORTED)
            }
        }
    }

    @Test
    fun `unconditional unit weight boolean rows materialize as Cardinality or Clause`() {
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val b2 = Lit.make(2, true)
        val b3 = Lit.make(3, true)
        val problem = Problem.of(
            numBoolVars = 5,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(
                PseudoBoolean(longArrayOf(1L, 1L, 1L, 1L), intArrayOf(b0, b1, b2, b3), PbOp.LE, 2L),
                ReifiedCardinality(4, intArrayOf(b0, b1, b2, b3), min = 0, max = 2),
                PseudoBoolean(longArrayOf(1L, 1L, 1L), intArrayOf(b0, b1, b3), PbOp.GE, 2L),
                PseudoBoolean(longArrayOf(1L, 1L, 1L), intArrayOf(b0, b1, b3), PbOp.LE, 2L),
            ),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        matrix.pinBool(4, true)
        matrix.pinBool(3, true)
        assertTrue(matrix.propagateFixedColumns())

        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix, reuseUnmodifiedOrigins = false))
        val cards = materialized.factors.filterIsInstance<Cardinality>()
        val clauses = materialized.factors.filterIsInstance<Clause>().filter { it.literals.size > 1 }
        assertEquals(2, cards.size)
        assertEquals(2, clauses.size)
        assertTrue(materialized.factors.none { it is PseudoBoolean })
        assertTrue(cards.all { it.min == 0 && it.max == 1 && it.literals.toList() == listOf(b0, b1, b2) })
        assertEquals(
            setOf(
                listOf(b0, b1),
                listOf(Lit.negate(b0), Lit.negate(b1)),
            ),
            clauses.map { it.literals.toList() }.toSet(),
        )
    }

    @Test
    fun `modified ReifiedCardinality above weight 65536 materializes without expansion cap`() {
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val b2 = Lit.make(2, true)
        val lits = IntArray(70_001) { idx ->
            when {
                idx < 50_000 -> b0
                idx < 70_000 -> b1
                else -> b2
            }
        }
        val problem = Problem.of(
            numBoolVars = 4,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(ReifiedCardinality(3, lits, min = 10_000, max = 60_000)),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        matrix.pinBool(2, false)
        assertTrue(matrix.propagateFixedColumns())

        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val rebuilt = materialized.factors.filterIsInstance<ReifiedCardinality>().single()
        assertEquals(3, rebuilt.auxBoolVar)
        assertEquals(10_000, rebuilt.min)
        assertEquals(60_000, rebuilt.max)
        assertEquals(70_000, rebuilt.literalCount)

        for (v0 in listOf(false, true)) {
            for (v1 in listOf(false, true)) {
                val expectedAux = (if (v0) 50_000 else 0) + (if (v1) 20_000 else 0) in 10_000..60_000
                val session = PropagationSession(materialized)
                assertIs<PropagationResult.Implied>(session.pinBool(0, v0))
                assertIs<PropagationResult.Implied>(session.pinBool(1, v1))
                assertEquals(expectedAux, session.boolValue(3))
            }
        }
    }

    @Test
    fun `modified ReifiedCardinality above weight 65536 with activator in body materializes cleanly`() {
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val actLit = Lit.make(2, true)
        val twoSidedLits = IntArray(65_538) { idx ->
            when {
                idx < 65_536 -> b0
                idx == 65_536 -> actLit
                else -> b1
            }
        }
        val twoSidedProblem = Problem.of(
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(ReifiedCardinality(2, twoSidedLits, min = 1, max = 65_536)),
        )
        val twoSidedMatrix = assertNotNull(PresolveMatrixCodec.load(twoSidedProblem))
        twoSidedMatrix.pinBool(1, false)
        assertTrue(twoSidedMatrix.propagateFixedColumns())

        val twoSidedOut = assertNotNull(PresolveMatrixCodec.materialize(twoSidedMatrix))
        val rebuiltCard = twoSidedOut.factors.filterIsInstance<ReifiedCardinality>().single()
        assertEquals(2, rebuiltCard.auxBoolVar)
        assertEquals(65_537, rebuiltCard.literalCount)
        assertEquals(1, rebuiltCard.min)
        assertEquals(65_536, rebuiltCard.max)
        val rx = CpToLpRelaxation(twoSidedOut, objective = null).build(PropagationSession(twoSidedOut))
        assertTrue(rx.model.m >= 2)

        val oneSidedLits = IntArray(70_002) { idx ->
            when {
                idx < 70_000 -> b0
                idx == 70_000 -> actLit
                else -> b1
            }
        }
        val oneSidedProblem = Problem.of(
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(ReifiedCardinality(2, oneSidedLits, min = 0, max = 50_000)),
        )
        val oneSidedMatrix = assertNotNull(PresolveMatrixCodec.load(oneSidedProblem))
        oneSidedMatrix.pinBool(1, false)
        assertTrue(oneSidedMatrix.propagateFixedColumns())

        val oneSidedOut = assertNotNull(PresolveMatrixCodec.materialize(oneSidedMatrix))
        val rebuiltLinear = oneSidedOut.factors.filterIsInstance<Linear>().single()
        assertTrue(rebuiltLinear.isEquivalent)
        assertEquals(2, rebuiltLinear.activatorBoolVar)
        for (v0 in listOf(false, true)) {
            for (v2 in listOf(false, true)) {
                val sum = (if (v0) 70_000 else 0) + (if (v2) 1 else 0)
                val expectedSat = v2 == (sum <= 50_000)
                val session = PropagationSession(oneSidedOut)
                val r0 = session.pinBool(0, v0)
                val sat = r0 is PropagationResult.Implied && session.pinBool(2, v2) is PropagationResult.Implied
                assertEquals(expectedSat, sat, "v0=$v0 v2=$v2")
            }
        }
    }

    @Test
    fun `reified wide and excluded Boolean rows with activator in body materialize into Linear`() {
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val huge = bigIntOf(1_000_000_000_000L) * bigIntOf(1_000_000_000_000L)
        val wideRow = MatrixRow.ofWide(
            refs = intArrayOf(Term.ofLit(b0), Term.ofLit(b1)),
            coeffs = arrayOf(huge, bigIntOf(1)),
            lower = null,
            upper = huge,
            activator = 0,
        )
        val wideFactor = assertIs<Linear>(PresolveMatrixCodec.materializeRow(wideRow).single())
        assertTrue(wideFactor.isEquivalent)
        assertTrue(wideFactor.hasWideStorage)
        assertEquals(0, wideFactor.activatorBoolVar)

        val excludedRow = MatrixRow.ofLong(
            refs = intArrayOf(Term.ofLit(b0), Term.ofLit(b1)),
            coeffs = longArrayOf(2L, 1L),
            hasLower = false,
            lower = 2L,
            hasUpper = false,
            upper = 0L,
            excluded = true,
            activator = 2,
        )
        val excludedFactor = assertIs<Linear>(PresolveMatrixCodec.materializeRow(excludedRow).single())
        assertTrue(excludedFactor.isEquivalent)
        assertEquals(LinearOp.NE, excludedFactor.op)
        assertEquals(2, excludedFactor.activatorBoolVar)
    }
}
