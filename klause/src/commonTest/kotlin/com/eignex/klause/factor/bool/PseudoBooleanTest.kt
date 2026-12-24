package com.eignex.klause.factor.bool

import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class PseudoBooleanTest {

    @Test
    fun `remapping an identified pair should combine its weights`() {
        val factor = PseudoBoolean(
            weights = longArrayOf(2, 3),
            literals = intArrayOf(Lit.make(0, true), Lit.make(1, true)),
            op = PbOp.LE,
            bound = 4,
        )
        val mapped = factor.remap(VarRemap(intArrayOf(0, 0), intArrayOf())) as PseudoBoolean

        assertContentEquals(longArrayOf(5), mapped.weights)
        assertContentEquals(intArrayOf(Lit.make(0, true)), mapped.literals)
        assertEquals(4L, mapped.bound)
    }

    @Test
    fun `coalescing weights beyond Long range should promote the sum`() {
        val literal = Lit.make(0, true)

        val factor = PseudoBoolean(longArrayOf(Long.MAX_VALUE, 1), intArrayOf(literal, literal), PbOp.LE, 0)

        assertEquals(parseBigInt("9223372036854775808"), factor.constants.exactCoeff(0))
    }

    @Test
    fun `wide remapping should preserve exact weights and their literal roles`() {
        val wide = parseBigInt("18446744073709551616")
        val factor = PseudoBoolean(arrayOf(wide, bigIntOf(-2)),
            intArrayOf(Lit.make(0, true), Lit.make(1, false)), PbOp.GE, wide)
        val mapping = VarRemap(intArrayOf(1, 1), intArrayOf())

        val mapped = assertIs<PseudoBoolean>(factor.remap(mapping))

        assertEquals(wide, mapped.constants.exactCoeff(0))
        assertContentEquals(intArrayOf(Lit.make(1, true), Lit.make(1, false)), mapped.literals)
        assertEquals(mapped.structuralKey().hashCode(), factor.remapStructuralHash(mapping))
        assertNotEquals(factor.structuralKey(), PseudoBoolean(arrayOf(wide, bigIntOf(-2)),
            factor.literals, PbOp.GE, bigIntOf(0)).structuralKey())
    }

    @Test
    fun `wide reified colorings should permit identified indicator and body colors`() {
        val wide = parseBigInt("18446744073709551616")
        val factor = ReifiedPseudoBoolean(0, arrayOf(wide), intArrayOf(Lit.make(1, true)), PbOp.EQ, wide)
        val coloring = VarRemap(intArrayOf(0, 0), intArrayOf())

        val hash = runCatching { factor.remapStructuralHash(coloring) }

        assertTrue(hash.isSuccess)
    }

    @Test
    fun `structural reduction should rewrite unit weight clause shapes to clauses`() {
        val x0 = Lit.make(0, true)
        val nx1 = Lit.make(1, false)
        val cases = listOf(
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(x0, nx1), PbOp.GE, 1) to listOf(x0, nx1),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(x0, nx1), PbOp.LE, 1) to
                listOf(Lit.negate(x0), Lit.negate(nx1)),
            PseudoBoolean(longArrayOf(1), intArrayOf(x0), PbOp.EQ, 1) to listOf(x0),
            PseudoBoolean(longArrayOf(1), intArrayOf(x0), PbOp.EQ, 0) to listOf(Lit.negate(x0)),
        )

        for ((factor, expected) in cases) {
            val rewrite = assertIs<FactorReduction.Rewrite>(factor.structuralReduce(emptyArray()))
            val clause = assertIs<Clause>(rewrite.replacement.single())
            assertEquals(expected, clause.literals.toList())
        }
    }
}
