package com.eignex.klause.formats.flatzinc

import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincDefinitionsTest {
    @Test
    fun `linear definition hints should preserve repeated source operand roles`() {
        val source = "var 0..2: x; var 0..4: y; " +
            "constraint int_lin_eq([1, 1, -1], [x, x, y], 0) :: defines_var(y); solve satisfy;"

        val program = parseFlatZinc(source)
        val hint = assertIs<DefinitionHint.Linear>(program.definitionHints.single())

        assertEquals(listOf(1L, 1L, -1L), hint.coefficients.toList())
        assertEquals(
            listOf("x", "x", "y").map(program.intVarsByName::getValue),
            hint.inputs.map { assertIs<DefinitionHint.Operand.Variable>(it).id },
        )
    }

    @Test
    fun `comparison definition hints should retain wide source coefficients`() {
        val source = "var 0..1: x; var bool: b; " +
            "constraint int_lin_le_reif([${Long.MAX_VALUE}], [x], 0, b) :: defines_var(b); solve satisfy;"

        val hint = assertIs<DefinitionHint.Comparison>(parseFlatZinc(source).definitionHints.single())

        assertEquals(listOf(Long.MAX_VALUE), hint.coefficients.toList())
    }

    @Test
    fun `wide constant membership retains a functional Boolean definition`() {
        val source = "var {-3,0,4}: x; var bool: b; " +
            "constraint set_in_reif(x,-2147483648..2147483647,b) :: defines_var(b); solve satisfy;"

        val hint = parseFlatZinc(source).definitionHints.single()

        val membership = assertIs<DefinitionHint.IntervalMembership>(hint)
        assertEquals(listOf(-3L, -3L, 0L, 0L, 4L, 4L), membership.runs.toList())
    }

    @Test
    fun `element definition hints should retain wide source values`() {
        val source = "var 1..2: index; var 0..${Long.MAX_VALUE}: result; " +
            "constraint array_int_element(index, [0, ${Long.MAX_VALUE}], result) :: defines_var(result); " +
            "solve satisfy;"

        val hint = assertIs<DefinitionHint.Element>(parseFlatZinc(source).definitionHints.single())

        assertEquals(listOf(0L, Long.MAX_VALUE), hint.values?.toList())
    }

    @Test
    fun `an unrelated Boolean annotation target should retain only its reference`() {
        val source = "var 0..2: x; var bool: r; var bool: s; " +
            "constraint int_eq_reif(x, 1, r) :: defines_var(s); solve satisfy;"

        val program = parseFlatZinc(source)
        val hint = assertIs<DefinitionHint.BooleanReference>(program.definitionHints.single())

        assertEquals(program.boolVarsByName.getValue("s"), hint.output)
    }

    @Test
    fun `strict comparison hints should retain the original endpoint`() {
        val source = "var 0..5: x; var bool: b; " +
            "constraint int_lt_reif(x, 3, b) :: defines_var(b); solve satisfy;"

        val hint = assertIs<DefinitionHint.Comparison>(parseFlatZinc(source).definitionHints.single())

        assertEquals(LinearOp.LE, hint.relation)
        assertTrue(hint.strict)
        assertEquals(3L, assertIs<DefinitionHint.Operand.Constant>(hint.inputs[1]).value)
        assertEquals(0L, hint.bound)
    }

    @Test
    fun `unmaterialized operations should retain their source output reference`() {
        val source = "var 0..4: x; var 1..2: y; var 0..4: q; " +
            "constraint int_div(x, y, q) :: defines_var(q); solve satisfy;"

        val program = parseFlatZinc(source)
        val hint = assertIs<DefinitionHint.IntegerReference>(program.definitionHints.single())

        assertEquals(program.intVarsByName.getValue("q"), hint.output)
    }

    @Test
    fun `Boolean value hints should retain their source target and operand`() {
        val source = "var bool: b; var 0..1: y; " +
            "constraint bool2int(b, y) :: defines_var(y); solve satisfy;"

        val program = parseFlatZinc(source)
        val hint = assertIs<DefinitionHint.BooleanValue>(program.definitionHints.single())

        assertEquals(program.intVarsByName.getValue("y"), hint.output)
        assertEquals(Lit.make(program.boolVarsByName.getValue("b"), true), hint.literal)
    }
}
