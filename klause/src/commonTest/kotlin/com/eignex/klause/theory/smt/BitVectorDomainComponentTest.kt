package com.eignex.klause.theory.smt

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class BitVectorDomainComponentTest {
    private val word = SmtTermSort.BitVector(2)

    @Test
    fun `words told apart only by a function should all take different values`() {
        SmtTermSession().use { s ->
            val f = s.declareFun("f", listOf(word), SmtTermSort.Uninterpreted("U"))
            val words = List(4) { s.declareConst("x$it", word) }
            s.assertFormula(s.distinct(words.map { s.apply(f, listOf(it)) }))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            assertEquals(4, words.map { sat.model.bitVectorValue(it) }.toSet().size)
        }
    }

    @Test
    fun `more words than values should not be told apart by a function`() {
        SmtTermSession().use { s ->
            val f = s.declareFun("f", listOf(word), SmtTermSort.Uninterpreted("U"))
            val words = List(5) { s.declareConst("x$it", word) }
            s.assertFormula(s.distinct(words.map { s.apply(f, listOf(it)) }))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
        }
    }
}
