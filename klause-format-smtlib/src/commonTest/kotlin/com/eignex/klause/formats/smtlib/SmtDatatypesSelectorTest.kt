package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.NativeSessionAssignment
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtDatatypesSelectorTest {
    @Test
    fun `wrong selector tables preserve the chosen observed value`() {
        val parsed = admitSmt("""
            (declare-datatype Option ((none) (some (field Int))))
            (assert (= (field none) 19))
        """.trimIndent())
        val assignment = parsed.satisfyingAssignment()

        val interpretation = retained(parsed, assignment) { values ->
            values.value(smtSelectorInterpretationKey("field", SmtSort.Uninterpreted("Option"), SmtSort.Int))
        }

        val table = assertIs<SmtValue.Function>(interpretation)
        assertTrue(table.entries.any { (arguments, result) ->
            arguments.single() == SmtValue.Application("none", emptyList()) && result == SmtValue.Integer("19")
        })
        assertIs<SmtValue.Integer>(table.default)
    }

    @Test
    fun `polymorphic selector tables retain separate result ranks`() {
        val parsed = admitSmt("""
            (declare-datatypes ((Option 1)) ((par (T) ((none) (some (field T))))))
            (assert (= (field (as none (Option Int))) 19))
            (assert (not (field (as none (Option Bool)))))
        """.trimIndent())
        val assignment = parsed.satisfyingAssignment()

        val tables = retained(parsed, assignment) { values ->
            listOf(SmtSort.Int, SmtSort.Bool).map { sort ->
                values.value(smtSelectorInterpretationKey("field", SmtSort.Uninterpreted("Option", listOf(sort)), sort))
            }
        }

        assertIs<SmtValue.Integer>(assertIs<SmtValue.Function>(tables[0]).default)
        assertIs<SmtValue.Boolean>(assertIs<SmtValue.Function>(tables[1]).default)
    }

    @Test
    fun `unobserved selector ranks choose a stable typed interpretation`() {
        val parsed = admitSmt("""
            (declare-datatypes ((Option 1)) ((par (T) ((none) (some (field T))))))
            (declare-const x (Option Bool))
            (assert (= x (as none (Option Bool))))
        """.trimIndent())
        val assignment = parsed.satisfyingAssignment()

        val interpretation = retained(parsed, assignment) { values ->
            smtUnobservedSelectorInterpretation(requireNotNull(parsed.originalSource?.typed?.datatypes), "field",
                SmtSort.Uninterpreted("Option", listOf(SmtSort.Int)), SmtSort.Int, values)
        }

        assertEquals(SmtValue.Function(listOf(SmtSort.Uninterpreted("Option", listOf(SmtSort.Int))),
            emptyList(), SmtValue.Integer("0")), interpretation)
    }

    private fun <T> retained(
        parsed: SmtLibProblem,
        assignment: OpenTheoryAssignment,
        action: (SmtModelValues) -> T,
    ): T {
        if (assignment is NativeSessionAssignment) {
            return action((assignment.payload as SmtSessionWitness).values(ExecutionControl.Never))
        }
        return withSmtModelValues(
            parsed,
            assignment::boolValue,
            assignment::intValue,
            { assignment.smtRealValue(it, ExecutionControl.Never) },
            ExecutionControl.Never,
            { assignment.smtExactRealValue(it, ExecutionControl.Never) },
        ) { values, _ -> action(values) }
    }
}
