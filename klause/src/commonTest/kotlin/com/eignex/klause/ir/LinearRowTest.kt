package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LinearRowTest {
    @Test
    fun `Term references should preserve high Boolean literals and column ids`() {
        for (variable in listOf(268_435_456, 536_870_912, Int.MAX_VALUE ushr 1)) {
            for (positive in listOf(true, false)) {
                val lit = Lit.make(variable, positive)
                val ref = Term.ofLit(lit)
                assertTrue(Term.isBool(ref))
                assertFalse(Term.isInt(ref))
                assertFalse(Term.isReal(ref))
                assertEquals(lit, Term.lit(ref))
            }

            val intRef = Term.ofIntVar(variable)
            assertTrue(Term.isInt(intRef))
            assertFalse(Term.isBool(intRef))
            assertFalse(Term.isReal(intRef))
            assertEquals(variable, Term.intVar(intRef))

            val realRef = Term.ofRealVar(variable)
            assertTrue(Term.isReal(realRef))
            assertFalse(Term.isBool(realRef))
            assertFalse(Term.isInt(realRef))
            assertEquals(variable, Term.realVar(realRef))
        }
    }

    @Test
    fun `Term factories should reject out of range literals and column ids`() {
        assertFailsWith<IllegalArgumentException> { Term.ofLit(-1) }
        assertFailsWith<IllegalArgumentException> { Term.ofIntVar(-1) }
        assertFailsWith<IllegalArgumentException> { Term.ofIntVar(1 shl 30) }
        assertFailsWith<IllegalArgumentException> { Term.ofRealVar(-1) }
        assertFailsWith<IllegalArgumentException> { Term.ofRealVar(1 shl 30) }
    }
}
