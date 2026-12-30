package com.eignex.klause.theory.smt

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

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

    @Test
    fun `wide unassigned bitvector arrangements should avoid unbudgeted equality blowup`() {
        val wide = SmtTermSort.BitVector(256)
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val f = s.declareFun("f", listOf(wide), SmtTermSort.Uninterpreted("U"))
            val words = List(32) { s.declareConst("w$it", wide) }
            for (w in words) s.apply(f, listOf(w))
            val before = s.permanentClauseCount

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            assertEquals(before, s.permanentClauseCount)
            assertEquals("0".repeat(256), sat.model.bitVectorValue(words.first()))
        }
    }

    @Test
    fun `wide disequal unassigned bitvector words past the clause budget should take distinct values`() {
        val wide = SmtTermSort.BitVector(256)
        fun run(eagerWordClauses: Long): Long = SmtTermSession(
            ExecutionControl.Never,
            recorder = null,
            eagerWordClauses = eagerWordClauses,
        ).use { s ->
            val f = s.declareFun("f", listOf(wide), SmtTermSort.Uninterpreted("U"))
            val words = List(6) { s.declareConst("w$it", wide) }
            s.assertRootDistinct(words.map { s.apply(f, listOf(it)) })
            val before = s.permanentClauseCount

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            assertEquals(words.size, words.map { sat.model.bitVectorValue(it) }.toSet().size)
            s.permanentClauseCount - before
        }

        val budgetedClauses = run(eagerWordClauses = 0L)
        val eagerClauses = run(eagerWordClauses = SmtTuning.EAGER_BV_CLAUSE_BUDGET)

        assertTrue(budgetedClauses < eagerClauses)
    }

    @Test
    fun `array bitvector equalities past the clause budget should stay bounded and refute conflicts`() {
        val wide = SmtTermSort.BitVector(64)
        val arrSort = SmtTermSort.Array(wide, wide)
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val arr = s.declareConst("a", arrSort)
            val idx1 = s.declareConst("i1", wide)
            val idx2 = s.declareConst("i2", wide)
            val value = s.declareConst("v", wide)
            val read = s.select(s.store(arr, idx1, value), idx2)
            s.assertFormula(s.eq(idx1, idx2))
            s.assertFormula(s.bvBits(value)[0])
            s.assertFormula(s.not(s.bvBits(read)[0]))
            val before = s.permanentClauseCount

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            assertTrue(s.permanentClauseCount - before < 64L)
        }
    }

    @Test
    fun `repeated disequal bitvector collisions past the clause budget should refute constrained equality`() {
        val medium = SmtTermSort.BitVector(8)
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val f = s.declareFun("f", listOf(medium), SmtTermSort.Uninterpreted("U"))
            val x = s.declareConst("x", medium)
            val y = s.declareConst("y", medium)
            s.assertFormula(s.not(s.eq(s.apply(f, listOf(x)), s.apply(f, listOf(y)))))
            val xBits = s.bvBits(x)
            val yBits = s.bvBits(y)
            for (i in xBits.indices) {
                s.assertFormula(s.or(listOf(s.not(xBits[i]), yBits[i])))
                s.assertFormula(s.or(listOf(xBits[i], s.not(yBits[i]))))
            }

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
        }
    }
}
