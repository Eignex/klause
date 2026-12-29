package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

// Integer powers whose exponent has no single value, in scripts that hold a word or a free sort.
class SmtUnknownPowersTest {
    @Test
    fun `a power should give its exponent back`() {
        assertEquals("11", exponentOf("(= (** 2 (ubv_to_int w)) 8)"))
    }

    @Test
    fun `a number that no exponent reaches should be refuted`() {
        assertSolves<OpenTheoryResult.Unsat>("$WORD (assert (= (** 2 (ubv_to_int w)) 5))")
    }

    @Test
    fun `an odd power of a negative number should be negative`() {
        assertEquals("01", exponentOf("(= (** (- 3) (+ (ubv_to_int w) 2)) (- 27))"))
    }

    @Test
    fun `an even power of a negative number should be positive`() {
        assertEquals("10", exponentOf("(= (** (- 3) (ubv_to_int w)) 9)"))
    }

    @Test
    fun `a power of minus one should alternate`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$WORD (assert (= (** (- 1) (ubv_to_int w)) (- 1))) (assert (= ((_ extract 0 0) w) #b0))",
        )
    }

    @Test
    fun `a power of zero should be one only at exponent zero`() {
        assertEquals("00", exponentOf("(= (** 0 (ubv_to_int w)) 1)"))
    }

    @Test
    fun `a negative exponent should give zero`() {
        assertEquals("00", exponentOf("(= (** 2 (- (ubv_to_int w) 1)) 0)"))
    }

    @Test
    fun `an exponent of zero should give one for every base`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$WORD (declare-const b Int) (assert (distinct (** b (ubv_to_int w)) 1)) (assert (bvult w #b01))",
        )
    }

    @Test
    fun `powers with the same operands should be equal`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(declare-sort S 0) (declare-const b Int) (declare-const n Int) (assert (distinct (** b n) (** b n)))",
        )
    }

    // The bits of `w` in the model of `formula`.
    private fun exponentOf(formula: String): String {
        val parsed = admitSmt("$WORD (assert $formula)")
        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup()).assignment
        return assertIs<SmtValue.BitVector>(parsed.reconstructModel(assignment).values.single().second).bits
    }

    private companion object {
        const val WORD = "(declare-const w (_ BitVec 2))"
    }
}
