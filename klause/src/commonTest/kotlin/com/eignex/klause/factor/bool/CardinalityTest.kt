package com.eignex.klause.factor.bool

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import kotlin.test.Test
import kotlin.test.assertEquals

class CardinalityTest {
    @Test
    fun `repeated literals should contribute their multiplicity to the linear row`() {
        val literal = Lit.make(1, false)
        val cardinality = Cardinality(intArrayOf(literal, Lit.make(0, true), literal), min = 1, max = 2)

        val row = cardinality.linearRows.first()
        val coefficients = (0 until row.size).associate { row.ref(it) to row.coeff(it) }

        assertEquals(mapOf(Term.ofLit(Lit.make(0, true)) to 1L, Term.ofLit(literal) to 2L), coefficients)
    }
}
