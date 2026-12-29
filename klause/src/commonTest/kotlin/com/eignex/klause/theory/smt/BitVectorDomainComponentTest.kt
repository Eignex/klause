package com.eignex.klause.theory.smt

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class BitVectorDomainComponentTest {
    private val word = SmtTermSort.BitVector(2)

    @Test
    fun `an equality past the clause budget should cost no clause`() {
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val f = s.declareFun("f", listOf(word), SmtTermSort.Uninterpreted("U"))
            val (x, y) = List(2) { s.declareConst("x$it", word) }.onEach { s.apply(f, listOf(it)) }
            val before = s.permanentClauseCount

            s.eq(x, y)

            assertEquals(before, s.permanentClauseCount)
        }
    }

    @Test
    fun `equal words past the clause budget should not differ in a bit`() {
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val f = s.declareFun("f", listOf(word), SmtTermSort.Uninterpreted("U"))
            val (x, y) = List(2) { s.declareConst("x$it", word) }.onEach { s.apply(f, listOf(it)) }
            s.assertFormula(s.eq(x, y))
            s.assertFormula(s.bvBits(x)[0])
            s.assertFormula(s.not(s.bvBits(y)[0]))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
        }
    }

    @Test
    fun `different words past the clause budget should not agree in every bit`() {
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val f = s.declareFun("f", listOf(word), SmtTermSort.Uninterpreted("U"))
            val (x, y) = List(2) { s.declareConst("x$it", word) }.onEach { s.apply(f, listOf(it)) }
            s.assertFormula(s.not(s.eq(x, y)))
            for (bit in s.bvBits(x) + s.bvBits(y)) s.assertFormula(bit)

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
        }
    }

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
