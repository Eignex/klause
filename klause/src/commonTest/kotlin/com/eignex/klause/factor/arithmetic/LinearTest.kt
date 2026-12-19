package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearTest {

    @Test
    fun `greater-equal canonicalisation should preserve exact signed word endpoints`() {
        for (coefficient in listOf(Long.MIN_VALUE, Long.MIN_VALUE + 2, -2L, 2L)) {
            for (bound in listOf(Long.MIN_VALUE, Long.MIN_VALUE + 2, -3L, 0L, 3L)) {
                val row = Linear(longArrayOf(coefficient), intArrayOf(0), LinearOp.GE, bound)

                val constants = checkNotNull(row.integralConstants)
                assertEquals(LinearOp.LE, row.op)
                assertEquals(-bigIntOf(coefficient), constants.exactCoeff(0))
                assertEquals(-bigIntOf(bound), constants.exactBound)
                if (coefficient == Long.MIN_VALUE || bound == Long.MIN_VALUE) {
                    assertIs<WideConstants>(constants)
                } else {
                    assertIs<IntegerConstants>(constants)
                }
            }
        }
    }

    @Test
    fun `promoted greater-equal rows should share keys with their exact negated forms`() {
        for ((coefficient, bound) in listOf(2L to Long.MIN_VALUE, Long.MIN_VALUE to 0L,
            Long.MIN_VALUE to Long.MIN_VALUE)) {
            val row = Linear(longArrayOf(coefficient), intArrayOf(0), LinearOp.GE, bound)
            val negated = Linear(intArrayOf(0), arrayOf(-bigIntOf(coefficient)), LinearOp.LE, -bigIntOf(bound))
            val mapping = VarRemap(intArrayOf(), intArrayOf(1))

            assertEquals(negated.structuralKey(), row.structuralKey())
            assertEquals(negated.remap(mapping).structuralKey(), row.remap(mapping).structuralKey())
            assertEquals(row.remap(mapping).structuralKey().hashCode(), row.remapStructuralHash(mapping))
        }
    }

    @Test
    fun `rows without canonical negation should retain minimum long constants`() {
        for (op in listOf(LinearOp.LE, LinearOp.EQ, LinearOp.NE)) {
            val row = Linear(longArrayOf(Long.MIN_VALUE), intArrayOf(0), op, Long.MIN_VALUE)

            val constants = assertIs<IntegerConstants>(row.constants)
            assertEquals(op, row.op)
            assertEquals(Long.MIN_VALUE, constants.coeff(0))
            assertEquals(Long.MIN_VALUE, constants.bound)
        }
    }

    @Test
    fun `canonicalisation should promote a coefficient coalesced to the minimum long`() {
        val row = Linear(longArrayOf(Long.MIN_VALUE + 2, -2, 3), intArrayOf(0, 0, 1), LinearOp.GE, 0L)

        val constants = assertIs<WideConstants>(row.constants)
        assertEquals(listOf(0, 1), row.vars.toList())
        assertEquals(-bigIntOf(Long.MIN_VALUE), constants.exactCoeff(0))
        assertEquals(bigIntOf(-3), constants.exactCoeff(1))
    }

    @Test
    fun `canonicalising a wide greater-equal row should negate its exact constants`() {
        val huge = bigIntOf(Long.MAX_VALUE) * bigIntOf(4)

        val row = Linear(intArrayOf(0), arrayOf(huge), LinearOp.GE, huge)

        val constants = assertIs<WideConstants>(row.constants)
        assertEquals(-huge, constants.bound)
        assertEquals(-huge, constants.coefficients.at(0))
    }

    @Test
    fun `factor rows should distinguish strict real and wide constants`() {
        val strictReal = Linear(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(0.5),
            realVars = intArrayOf(1),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.LE,
            bound = 2.5,
            strict = true,
        )
        val huge = bigIntOf(Long.MAX_VALUE) * bigIntOf(4)
        val wide = Linear(intArrayOf(0), arrayOf(huge), LinearOp.LE, huge)

        val realRow = checkNotNull(strictReal.linearForm).rows.single()
        val wideRow = checkNotNull(wide.linearForm).rows.single()

        assertTrue(realRow.strict)
        assertEquals(huge, assertIs<WideConstants>(wideRow.constants).exactCoeff(0))
        assertEquals(huge, assertIs<WideConstants>(wideRow.constants).bound)
    }

    @Test
    fun `rows should require one coefficient per term`() {
        assertFailsWith<IllegalArgumentException> {
            TaggedLinearRow(intArrayOf(), IntegerConstants(UnitConsts(1), 1L), LinearOp.LE)
        }
    }

    @Test
    fun `a binary64 form with no continuous term should stay in float storage`() {
        val row = Linear(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(3.0),
            realVars = IntArray(0),
            realCoeffs = DoubleArray(0),
            op = LinearOp.LE,
            bound = 5.0,
        )

        val constants = assertIs<RealConstants>(row.constants)
        assertEquals(5.0, constants.bound)
        assertEquals(3.0, constants.intCoefficients.at(0))
        assertNull(row.integerConstants)
        assertFalse(row.isPlainIntegerRow)
    }

    @Test
    fun `a real row should reject nonfinite constants`() {
        assertFailsWith<IllegalArgumentException> {
            Linear(
                intVars = intArrayOf(0),
                intCoeffs = doubleArrayOf(Double.NaN),
                realVars = intArrayOf(0),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 5.0,
            )
        }
    }

    @Test
    fun `wide rows should coalesce and sort variables at construction`() {
        val wide = parseBigInt("18446744073709551616")
        val vars = intArrayOf(2, 0, 2)
        val coefficients = arrayOf(wide, bigIntOf(3), wide)

        val row = Linear(vars, coefficients, LinearOp.LE, wide)
        val reified = ReifiedLinear(0, vars, coefficients, LinearOp.LE, wide)

        assertContentEquals(intArrayOf(0, 2), row.vars)
        assertContentEquals(row.vars, reified.vars)
        assertContentEquals(arrayOf(bigIntOf(3), parseBigInt("36893488147419103232")),
            row.wideConstants!!.coefficients.toTypedArray())
        assertContentEquals(row.wideConstants!!.coefficients.toTypedArray(),
            reified.wideConstants!!.coefficients.toTypedArray())
    }

    @Test
    fun `an integer row should reorder its paired terms after remapping`() {
        val row = Linear(longArrayOf(7, -3, 5), intArrayOf(2, 0, 1), LinearOp.NE, 1)

        val mapped = assertIs<Linear>(row.remap(VarRemap(intArrayOf(), intArrayOf(2, 0, 1))))

        assertContentEquals(intArrayOf(0, 1, 2), mapped.vars)
        assertContentEquals(longArrayOf(5, 7, -3), mapped.integerConstants!!.coeffs)
    }

    @Test
    fun `coalescing real terms should preserve a contribution lost in binary64 addition`() {
        val row = Linear(
            intArrayOf(),
            doubleArrayOf(),
            intArrayOf(0, 0, 0),
            doubleArrayOf(1e16, 1.0, -1e16),
            LinearOp.EQ,
            1.0,
        )

        assertEquals(BigFraction.ONE, row.realConstants!!.realCoefficients.exactAt(0))
    }

    @Test
    fun `a collapsing wide remap should retain a constant row`() {
        val coefficient = bigIntOf(Long.MAX_VALUE) * bigIntOf(4)
        val map = VarRemap(intArrayOf(0), intArrayOf(0, 0))
        val linear = Linear(
            intArrayOf(0, 1),
            arrayOf(coefficient, -coefficient),
            LinearOp.EQ,
            BIG_ZERO,
        )
        val reified = ReifiedLinear(
            0,
            intArrayOf(0, 1),
            arrayOf(coefficient, -coefficient),
            LinearOp.EQ,
            BIG_ZERO,
        )

        val remappedLinear = assertIs<Linear>(linear.remap(map))
        val remappedReified = assertIs<ReifiedLinear>(reified.remap(map))

        assertEquals(BIG_ZERO, checkNotNull(remappedLinear.wideConstants).coefficients.at(0))
        assertEquals(BIG_ZERO, checkNotNull(remappedReified.wideConstants).coefficients.at(0))
    }

    @Test
    fun `coalescing coefficients past Int range should keep the exact Long sum`() {
        val big = Int.MAX_VALUE.toLong()
        val linear = Linear(longArrayOf(big, big), intArrayOf(0, 0), LinearOp.LE, 5L)
        assertTrue(checkNotNull(linear.integerConstants).coeffs.contentEquals(longArrayOf(2 * big)))
        assertTrue(linear.vars.contentEquals(intArrayOf(0)))
        assertEquals(5L, checkNotNull(linear.integerConstants).bound)
    }

    @Test
    fun `coalescing coefficients beyond Long range should be refused`() {
        assertFailsWith<IllegalArgumentException> {
            Linear(longArrayOf(Long.MAX_VALUE, 1L), intArrayOf(0, 0), LinearOp.LE, 0L)
        }
        assertFailsWith<IllegalArgumentException> {
            ReifiedLinear(0, longArrayOf(Long.MIN_VALUE, -1L), intArrayOf(0, 0), LinearOp.LE, 0L)
        }
    }

    @Test
    fun `equivalent and implied rows should canonicalize greater-equal to less-equal and normalize negative zero`() {
        val posAct = Lit.make(0, true)
        val eqGe = Linear.reified(posAct, longArrayOf(2L), intArrayOf(1), LinearOp.GE, 4L)
        val eqLe = Linear.reified(posAct, longArrayOf(-2L), intArrayOf(1), LinearOp.LE, -4L)
        assertEquals(LinearOp.LE, eqGe.op)
        assertEquals(eqLe.structuralKey(), eqGe.structuralKey())
        assertEquals(Linear.Reification.EQUIVALENT, eqGe.reification)
        assertFalse(eqGe.isPlainIntegerRow)

        val realGeZero = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
            LinearOp.GE, 0.0, reification = Linear.Reification.EQUIVALENT, activatorLit = posAct,
        )
        val realLeZero = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(-1.0),
            LinearOp.LE, 0.0, reification = Linear.Reification.EQUIVALENT, activatorLit = posAct,
        )
        assertEquals(0.0.toRawBits(), checkNotNull(realGeZero.realConstants).bound.toRawBits())
        assertEquals(realLeZero.structuralKey(), realGeZero.structuralKey())
    }

    @Test
    fun `negative equivalent activator should normalize to positive polarity by complementing comparison`() {
        val negAct = Lit.make(0, false)
        val posAct = Lit.make(0, true)
        val fromNeg = Linear.reified(negAct, longArrayOf(1L), intArrayOf(0), LinearOp.LE, 5L)
        val direct = Linear.reified(posAct, longArrayOf(-1L), intArrayOf(0), LinearOp.LE, -6L)

        assertEquals(posAct, fromNeg.activatorLit)
        assertEquals(direct.structuralKey(), fromNeg.structuralKey())
    }

    @Test
    fun `implied linear row should hide unconditional linearForm and expose guardedForm and toleranceRows`() {
        val guard = Lit.make(0, false)
        val row = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            BigFraction.ofLong(1),
            BigFraction.ofLong(4),
            reification = Linear.Reification.IMPLIED,
            activatorLit = guard,
        )

        assertTrue(row.isImplied)
        assertTrue(row.isRange)
        assertNull(row.linearForm)
        assertTrue(row.impliedLinearRows.isEmpty())
        assertEquals(2, checkNotNull(row.guardedForm).rows.size)
        assertEquals(2, row.toleranceRows().size)
    }

    @Test
    fun `implied linear row should propagate and score only when its literal holds`() {
        val guard = Lit.make(0, true)
        val row = Linear.implied(guard, longArrayOf(1L), intArrayOf(0), LinearOp.LE, 2L)
        val problem = Problem(1, 1, arrayOf(IntDomain(5, 5)), arrayOf(row))

        val disabled = PropagationState(problem, Assumptions.None)
        disabled.pinBool(0, false)
        assertTrue(disabled.factorAt(0).propagate(disabled, 0))

        val enabled = PropagationState(problem, Assumptions.None)
        enabled.pinBool(0, true)
        assertFalse(enabled.factorAt(0).propagate(enabled, 0))

        val ls = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        ls.assignment.setBool(0, false)
        ls.assignment.setInt(0, 5)
        ls.recompute()
        assertEquals(0L, ls.cost)
        ls.assignment.setBool(0, true)
        ls.recompute()
        assertTrue(ls.cost > 0L)
    }

    @Test
    fun `exact linear rows should support boolean terms and clear rational denominators`() {
        val row = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, false)), Term.ofIntVar(0)),
            listOf(BigFraction.of(bigIntOf(1), bigIntOf(2)), BigFraction.ONE),
            LinearOp.LE,
            BigFraction.of(bigIntOf(3), bigIntOf(2)),
        )

        assertContentEquals(intArrayOf(Lit.make(0, true)), row.boolLits)
        assertContentEquals(intArrayOf(0), row.vars)
        val c = checkNotNull(row.integerConstants)
        assertEquals(-1L, c.coeff(0))
        assertEquals(2L, c.coeff(1))
        assertEquals(2L, c.bound)
    }

    @Test
    fun `unified linear codec should round-trip exact intervals and reified and implied rows`() {
        val codecs = FactorCodecs.builtin
        val samples = listOf(
            Linear.reified(Lit.make(0, true), longArrayOf(3L, -2L), intArrayOf(0, 1), LinearOp.LE, 7L),
            Linear.exactInterval(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.of(bigIntOf(1), bigIntOf(2))),
                BigFraction.of(bigIntOf(1), bigIntOf(3)),
                BigFraction.of(bigIntOf(5), bigIntOf(2)),
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, false),
            ),
            Linear.realInterval(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.5, -0.5),
                lower = -2.0, upper = 3.5,
            ),
            Linear.real(
                intArrayOf(0), doubleArrayOf(1.0), intArrayOf(), doubleArrayOf(),
                LinearOp.LE, 2.5, strict = true, reification = Linear.Reification.EQUIVALENT,
                activatorLit = Lit.make(0, true),
            ),
        )
        for (original in samples) {
            val encoded = codecs.encodeToJsonElement(original)
            val decoded = assertIs<Linear>(codecs.decodeFromJsonElement(encoded))
            assertEquals(original.structuralKey(), decoded.structuralKey())
            assertNotNull(decoded.toleranceRows())
        }
    }

    @Test
    fun `equivalent coloured intervals should hash equally after cancelled terms disappear`() {
        val lower = BigFraction.ofLong(4)
        val upper = BigFraction.ofLong(5)
        val source = Linear.exactInterval(
            IntArray(3, Term::ofIntVar),
            listOf(BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ofLong(-2)),
            lower,
            upper,
        )
        val equivalent = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            lower,
            upper,
        )
        val focalColour = 1_000_000_000
        val sourceColours = VarRemap(IntArray(0), intArrayOf(focalColour, 0, 0))
        val equivalentColours = VarRemap(IntArray(0), intArrayOf(focalColour))

        assertEquals(equivalent.remapStructuralHash(equivalentColours), source.remapStructuralHash(sourceColours))
    }

    @Test
    fun `distinct colours should keep their full ids in interval hashes`() {
        val source = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            BigFraction.ofLong(4),
            BigFraction.ofLong(5),
        )
        val firstColours = VarRemap(IntArray(0), intArrayOf(1_000_000_000))
        val secondColours = VarRemap(IntArray(0), intArrayOf(1_000_000_000 + (1 shl 30)))

        assertNotEquals(source.remapStructuralHash(firstColours), source.remapStructuralHash(secondColours))
    }

    @Test
    fun `remapped interval hashes should agree with canonical keys after aliasing and reordering`() {
        val source = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1), Term.ofIntVar(2), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ofLong(3), BigFraction.ONE),
            BigFraction.of(bigIntOf(1), bigIntOf(3)),
            BigFraction.of(bigIntOf(3), bigIntOf(2)),
        )
        val mapping = VarRemap(IntArray(0), intArrayOf(2, 0, 0))

        assertEquals(source.remap(mapping).structuralKey().hashCode(), source.remapStructuralHash(mapping))
    }
}
