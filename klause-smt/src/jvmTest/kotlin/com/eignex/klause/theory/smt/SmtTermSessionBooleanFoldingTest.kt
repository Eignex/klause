package com.eignex.klause.theory.smt

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class SmtTermSessionBooleanFoldingTest(
    @Suppress("unused") private val label: String,
    private val pValue: Boolean,
    private val buildTerm: (SmtTermSession, SmtTerm) -> SmtTerm,
    private val expected: Boolean,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0} with p={1}")
        fun cases(): List<Array<Any>> {
            val ops: List<Triple<String, (SmtTermSession, SmtTerm) -> SmtTerm, (Boolean) -> Boolean>> = listOf(
                Triple("and true p", { s, p -> s.and(listOf(s.boolConst(true), p)) }, { it }),
                Triple("and false p", { s, p -> s.and(listOf(s.boolConst(false), p)) }, { false }),
                Triple("and p not p", { s, p -> s.and(listOf(p, s.not(p))) }, { false }),
                Triple("and true true", { s, _ -> s.and(listOf(s.boolConst(true), s.boolConst(true))) }, { true }),
                Triple("or true p", { s, p -> s.or(listOf(s.boolConst(true), p)) }, { true }),
                Triple("or false p", { s, p -> s.or(listOf(s.boolConst(false), p)) }, { it }),
                Triple("or p not p", { s, p -> s.or(listOf(p, s.not(p))) }, { true }),
                Triple("or false false", { s, _ -> s.or(listOf(s.boolConst(false), s.boolConst(false))) }, { false }),
                Triple("xor false p", { s, p -> s.xor(s.boolConst(false), p) }, { it }),
                Triple("xor true p", { s, p -> s.xor(s.boolConst(true), p) }, { !it }),
                Triple("xor p p", { s, p -> s.xor(p, p) }, { false }),
                Triple("xor p not p", { s, p -> s.xor(p, s.not(p)) }, { true }),
                Triple("ite p true false", { s, p -> s.ite(p, s.boolConst(true), s.boolConst(false)) }, { it }),
                Triple("ite p false true", { s, p -> s.ite(p, s.boolConst(false), s.boolConst(true)) }, { !it }),
                Triple("ite true p false", { s, p -> s.ite(s.boolConst(true), p, s.boolConst(false)) }, { it }),
                Triple("ite false p false", { s, p -> s.ite(s.boolConst(false), p, s.boolConst(false)) }, { false }),
            )
            return ops.flatMap { (name, build, eval) ->
                listOf(true, false).map { pVal -> arrayOf(name, pVal, build, eval(pVal)) }
            }
        }
    }

    @Test
    fun `boolean folding should preserve exact operator truth value`() {
        SmtTermSession().use { smt ->
            val p = smt.declareConst("p", SmtTermSort.Bool)
            val folded = buildTerm(smt, p)
            smt.assertFormula(if (pValue) p else smt.not(p))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertEquals(expected, sat.model.boolValue(folded))
        }
    }
}
