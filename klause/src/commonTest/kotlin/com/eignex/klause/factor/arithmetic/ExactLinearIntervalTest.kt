package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class ExactLinearIntervalTest {
    @Test
    fun `equivalent coloured intervals should hash equally after cancelled terms disappear`() {
        val lower = BigFraction.ofLong(4)
        val upper = BigFraction.ofLong(5)
        val source = ExactLinearInterval.of(
            IntArray(3, Term::ofIntVar),
            listOf(BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ofLong(-2)),
            lower,
            upper,
        )
        val equivalent = ExactLinearInterval.of(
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
        val source = ExactLinearInterval.of(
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
        val source = ExactLinearInterval.of(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1), Term.ofIntVar(2), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ofLong(3), BigFraction.ONE),
            BigFraction.of(bigIntOf(1), bigIntOf(3)),
            BigFraction.of(bigIntOf(3), bigIntOf(2)),
        )
        val mapping = VarRemap(IntArray(0), intArrayOf(2, 0, 0))

        assertEquals(source.remap(mapping).structuralKey().hashCode(), source.remapStructuralHash(mapping))
    }
}
