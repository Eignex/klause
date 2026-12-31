package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

// Integer powers whose exponent has no single value, in scripts that hold a word or a free sort.
class SmtUnknownPowersTest {
    @Test
    fun `a power with a unique exponent should recover its bitvector value`() {
        for ((equation, expected) in listOf(
            "(= (** 2 (ubv_to_int w)) 8)" to "11",
            "(= (** (- 3) (+ (ubv_to_int w) 2)) (- 27))" to "01",
            "(= (** (- 3) (ubv_to_int w)) 9)" to "10",
            "(= (** 0 (ubv_to_int w)) 1)" to "00",
            "(= (** 2 (- (ubv_to_int w) 1)) 0)" to "00",
        )) {
            assertEquals(expected, exponentOf(equation), equation)
        }
    }

    @Test
    fun `a number that no exponent reaches should be refuted`() {
        assertSolves<OpenTheoryResult.Unsat>("$WORD (assert (= (** 2 (ubv_to_int w)) 5))")
    }

    @Test
    fun `a power of minus one should alternate`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$WORD (assert (= (** (- 1) (ubv_to_int w)) (- 1))) (assert (= ((_ extract 0 0) w) #b0))",
        )
    }

    @Test
    fun `an exponent of zero should give one for every base`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$WORD (declare-const b Int) (assert (distinct (** b (ubv_to_int w)) 1)) (assert (bvult w #b01))",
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
