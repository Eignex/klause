package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.real.toExactRealValue
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtQfModelConformanceTest {
    @Test
    fun `function model formals cannot shadow source constructors`() {
        val constructor = "(declare-datatype Value ((x0 (field Bool))))"
        val parsed = admitSmt("$constructor (declare-fun f (Bool) Value)")
        val assignment = parsed.satisfyingAssignment()
        val rendered = parsed.reconstructModel(assignment).toSmtLib()

        val commands = SExprReader(constructor + rendered.removePrefix("(").removeSuffix(")")).readAll()
        val scope = SmtLibScope(ExecutionControl.Never, allowSolverSymbols = true)

        assertTrue(commands.all(scope::command))
    }

    @Test
    fun `retained polymorphic families construct deep array ranks without recursion`() {
        var value = requireNotNull(deepRankValue(ExecutionControl.Never))

        var depth = 0
        while (value is SmtValue.Array) {
            assertEquals(SmtSort.Bool, value.sort.index)
            assertTrue(value.entries.isEmpty())
            value = value.default
            depth++
        }
        assertEquals(4096, depth)
        assertIs<SmtValue.Boolean>(value)
    }

    @Test
    fun `retained symbolic coordinates preserve native inverse identities`() {
        val parsed = admitSmt("(declare-const x Real)")
        val exponential = smtExactArithmetic(ExecutionControl.Never)
            .function(ExactRealFunction.EXP, BigFraction.ONE.toExactRealValue())
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), symbolicReals = listOf(exponential))

        val model = parsed.reconstructSessionModel(sample)

        assertEquals("true", model.evaluate(SExprReader("(= (log x) 1.0)").readAll().single()))
        assertEquals("false", model.evaluate(SExprReader("(= x 0.0)").readAll().single()))
    }

    @Test
    fun `symbolic query syntax cannot replace unavailable native authority`() {
        val source = SExprReader("(declare-const x Real)").readAll()
        val exponential = smtExactArithmetic(ExecutionControl.Never)
            .function(ExactRealFunction.EXP, BigFraction.ONE.toExactRealValue())
        val value = SmtValue.Real(smtSymbolicTerm(exponential))
        val declaration = SmtSourceDeclaration("x", emptyList(), SmtSort.Real)
        val values = object : SmtModelValues {
            override fun checkpoint(units: Long) = Unit
            override fun boolean(name: String): Boolean = error(name)
            override fun integer(name: String): String = error(name)
            override fun real(name: String): String = value.term
            override fun value(name: String): SmtValue = value
            override fun exactReal(value: SmtValue.Real): ExactRealValue? = null
        }
        val model = SmtFixedModel(source, SmtSourceModel(listOf(declaration to value)), values, ExecutionControl.Never)

        assertFailsWith<UnsupportedSmtException> {
            model.evaluate(SExprReader("(= (log x) 1.0)").readAll().single())
        }
    }

    // Instantiates a polymorphic constant at an array of rank 4096 under `control`.
    private fun deepRankValue(control: ExecutionControl): SmtValue? {
        val parsed = admitSmt("""
            (declare-sort-parameter A)
            (declare-const a A)
            (assert (= a a))
        """.trimIndent())
        val family = parsed.originalSource!!.polymorphicModel!!
        var sort: SmtSort = SmtSort.Bool
        repeat(4096) { sort = SmtSort.Array(SmtSort.Bool, sort) }
        return withSmtModelValues(parsed, { false }, { "0" }, { "0" }, control) { values, _ ->
            family.instantiate("a", emptyList(), sort, values)
        }
    }
}
