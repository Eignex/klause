package com.eignex.klause.factor.bool

import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.ir.toleranceRows
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class CardinalityTest {
    @Test
    fun `repeated literals should contribute their multiplicity to the linear row`() {
        val literal = Lit.make(1, false)
        val cardinality = Cardinality(intArrayOf(literal, Lit.make(0, true), literal), min = 1, max = 2)

        val row = cardinality.linearRows.first()
        val coefficients = (0 until row.size).associate { row.ref(it) to row.coeff(it) }

        assertEquals(mapOf(Term.ofLit(Lit.make(0, true)) to 1L, Term.ofLit(literal) to 2L), coefficients)
    }

    @Test
    fun `structural reduction should rewrite clause shaped cardinalities to clauses`() {
        val x0 = Lit.make(0, true)
        val nx1 = Lit.make(1, false)
        val x2 = Lit.make(2, true)
        val cases = listOf(
            Cardinality(intArrayOf(x0, nx1), min = 1, max = 2) to listOf(x0, nx1),
            Cardinality(intArrayOf(x0, x0, nx1), min = 1, max = 3) to listOf(x0, nx1),
            Cardinality(intArrayOf(x0, nx1, x2), min = 0, max = 2) to
                listOf(Lit.negate(x0), Lit.negate(nx1), Lit.negate(x2)),
        )

        for ((factor, expected) in cases) {
            val rewrite = assertIs<FactorReduction.Rewrite>(factor.structuralReduce(emptyArray()))
            val clause = assertIs<Clause>(rewrite.replacement.single())
            assertEquals(expected, clause.literals.toList())
        }
        assertEquals(
            FactorReduction.Unchanged,
            Cardinality(intArrayOf(x0, nx1, x2), min = 1, max = 2).structuralReduce(emptyArray()),
        )
    }

    @Test
    fun `linear form should emit only the active equality or inequality sides`() {
        val x0 = Lit.make(0, true)
        val x1 = Lit.make(1, true)
        val x2 = Lit.make(2, true)
        val lits = intArrayOf(x0, x1, x2)
        val cases = listOf(
            Cardinality.exactlyOne(lits) to listOf(LinearOp.EQ to 1L),
            Cardinality.atMostOne(lits) to listOf(LinearOp.LE to 1L),
            Cardinality.atLeastOne(lits) to listOf(LinearOp.GE to 1L),
            Cardinality(lits, min = 0, max = 3) to listOf(LinearOp.GE to 0L),
            Cardinality(lits, min = 1, max = 2) to listOf(LinearOp.GE to 1L, LinearOp.LE to 2L),
        )

        for ((factor, expected) in cases) {
            assertEquals(expected, factor.linearRows.map { it.relation to it.bound })
        }

        val repeatedEq = Cardinality(intArrayOf(x0, x0, x1), min = 2, max = 2)
        assertEquals(listOf(LinearOp.EQ to 2L), repeatedEq.linearRows.map { it.relation to it.bound })
        assertEquals(listOf(LinearOp.EQ to 2L), repeatedEq.toleranceRows.map { it.relation to it.bound })
    }
}
