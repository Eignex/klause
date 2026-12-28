package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearCanonicalFormTest {
    @Test
    fun `greater-equal canonicalisation should preserve exact signed word endpoints`() {
        for ((coefficient, bound, wide) in listOf(
            Triple(Long.MIN_VALUE, 3L, true),
            Triple(2L, Long.MIN_VALUE, true),
            Triple(Long.MIN_VALUE + 2, Long.MIN_VALUE + 2, false),
            Triple(-2L, 0L, false),
        )) {
            val row = Linear(longArrayOf(coefficient), intArrayOf(0), LinearOp.GE, bound)

            val constants = checkNotNull(row.integralConstants)
            assertEquals(LinearOp.LE, row.op)
            assertEquals(-bigIntOf(coefficient), constants.exactCoeff(0))
            assertEquals(-bigIntOf(bound), constants.exactBound)
            if (wide) assertIs<WideConstants>(constants) else assertIs<IntegerConstants>(constants)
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
    fun `wide rows should coalesce and sort variables at construction`() {
        val wide = parseBigInt("18446744073709551616")
        val vars = intArrayOf(2, 0, 2)
        val coefficients = arrayOf(wide, bigIntOf(3), wide)

        val row = Linear(vars, coefficients, LinearOp.LE, wide)
        val reified = Linear.reified(Lit.make(0, true), vars, coefficients, LinearOp.LE, wide)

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
        val reified = Linear.reified(
            Lit.make(0, true),
            intArrayOf(0, 1),
            arrayOf(coefficient, -coefficient),
            LinearOp.EQ,
            BIG_ZERO,
        )

        val remappedLinear = assertIs<Linear>(linear.remap(map))
        val remappedReified = assertIs<Linear>(reified.remap(map))

        assertTrue(remappedLinear.vars.isEmpty())
        assertEquals(BIG_ZERO, checkNotNull(remappedLinear.wideConstants).bound)
        assertTrue(remappedReified.vars.isEmpty())
        assertEquals(BIG_ZERO, checkNotNull(remappedReified.wideConstants).bound)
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

    @Test
    fun `exact row keys and remapping should retain strictness and reifying identity`() {
        val row = guardedRow(Term.ofRealVar(0), LinearOp.LE, BigFraction.ONE, strict = true)
        val mapping = VarRemap(intArrayOf(1), intArrayOf(), intArrayOf(2))

        val image = row.remap(mapping)

        assertEquals(1, image.activator)
        assertTrue(image.strict)
        assertEquals(Term.ofRealVar(2), image.ref(0))
        assertEquals(image.structuralKey().hashCode(), row.remapStructuralHash(mapping))
        val nonStrict = guardedRow(Term.ofRealVar(0), LinearOp.LE, BigFraction.ONE)
        assertNotEquals(row.structuralKey(), nonStrict.structuralKey())
    }

    @Test
    fun `an implied interval should hash equally when either symmetric body column is focal`() {
        val factor = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(BigFraction.ONE, BigFraction.ONE),
            BigFraction.ofLong(4),
            BigFraction.ofLong(5),
            reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val focalColour = 1_000_000_000
        val firstColours = VarRemap(intArrayOf(2), intArrayOf(focalColour, 0))
        val secondColours = VarRemap(intArrayOf(2), intArrayOf(0, focalColour))

        assertEquals(factor.remapStructuralHash(firstColours), factor.remapStructuralHash(secondColours))
    }

    @Test
    fun `exact mixed rows with boolean terms should hash under focal colour ids without overflowing term refs`() {
        val wide = parseBigInt("100000000000000000000")
        for (scale in listOf(BIG_ONE, wide)) {
            val coeff = BigFraction.of(scale, BIG_ONE)
            val row = Linear.exact(
                intArrayOf(
                    Term.ofLit(Lit.make(0, true)),
                    Term.ofLit(Lit.make(1, true)),
                    Term.ofIntVar(0),
                    Term.ofIntVar(1),
                ),
                listOf(coeff, coeff, coeff, coeff),
                LinearOp.LE,
                coeff,
            )
            val focalColour = 1_000_000_000
            val firstBoolFocal = VarRemap(intArrayOf(focalColour, 0), intArrayOf(1, 1))
            val secondBoolFocal = VarRemap(intArrayOf(0, focalColour), intArrayOf(1, 1))
            val firstIntFocal = VarRemap(intArrayOf(0, 0), intArrayOf(focalColour, 1))
            val secondIntFocal = VarRemap(intArrayOf(0, 0), intArrayOf(1, focalColour))

            assertEquals(row.remapStructuralHash(firstBoolFocal), row.remapStructuralHash(secondBoolFocal))
            assertEquals(row.remapStructuralHash(firstIntFocal), row.remapStructuralHash(secondIntFocal))
        }
    }

    @Test
    fun `exact mixed rows should match remapped keys when aliased boolean terms cancel`() {
        val row = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofLit(Lit.make(1, true)), Term.ofIntVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(-1), BigFraction.ofLong(2)),
            LinearOp.LE,
            BigFraction.ofLong(5),
        )
        val cancelBools = VarRemap(intArrayOf(0, 0), intArrayOf(1))
        val mergeBools = VarRemap(intArrayOf(2, 1), intArrayOf(0))

        assertEquals(row.remap(cancelBools).structuralKey().hashCode(), row.remapStructuralHash(cancelBools))
        assertEquals(row.remap(mergeBools).structuralKey().hashCode(), row.remapStructuralHash(mergeBools))
        assertFailsWith<IllegalArgumentException> { row.remap(VarRemap(intArrayOf(-1, 0), intArrayOf(0))) }
    }

    @Test
    fun `minimum long duplicate coefficients should not be classified as value symmetric`() {
        val swap01 = { v: Long ->
            when (v) {
                0L -> 1L
                1L -> 0L
                else -> v
            }
        }
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            val sumRow = Linear(longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE), intArrayOf(0, 1), op, 0L)

            assertFalse(sumRow.isValueAnonymous())
            assertNull(sumRow.remapValues(swap01))
        }
        val diffRow = Linear(longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.EQ, 0L)
        assertTrue(diffRow.isValueAnonymous())
        assertEquals(diffRow, diffRow.remapValues(swap01))
    }
}
