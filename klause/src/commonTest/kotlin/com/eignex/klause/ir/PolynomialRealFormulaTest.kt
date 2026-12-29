package com.eignex.klause.ir

import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class PolynomialRealFormulaTest {
    @Test
    fun `distinct formula should capture operands and preserve repeated roles when remapped`() {
        val operands = mutableListOf<PolynomialExpression>(
            PolynomialExpression.Variable(SourceRealId(0)), PolynomialExpression.Variable(SourceRealId(1)),
        )
        val source = PolynomialDistinct(operands)
        operands.clear()

        val image = source.remap(VarRemap(intArrayOf(), intArrayOf(), intArrayOf(2, 2)))

        assertEquals(PolynomialDistinct(List(2) { PolynomialExpression.Variable(SourceRealId(2)) }), image)
        assertEquals(2, source.operands.size)
        assertFailsWith<IllegalArgumentException> { image.requireVariableCounts(0, 2) }
    }

    @Test
    fun `separately built deep equal formulas should compare without call stack recursion`() {
        var first: PolynomialRealFormula = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        var second: PolynomialRealFormula = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        repeat(1000) {
            first = PolynomialRealFormula.And(listOf(first))
            second = PolynomialRealFormula.And(listOf(second))
        }

        assertEquals(first, second)
        assertEquals(first.hashCode(), second.hashCode())
    }

    @Test
    fun `unequal nested formulas should reject on cached hashes without walking the graph`() {
        val builders = listOf<(PolynomialRealFormula) -> PolynomialRealFormula>(
            { PolynomialRealFormula.Not(it) },
            { PolynomialRealFormula.And(listOf(it)) },
            { PolynomialRealFormula.Or(listOf(it)) },
            {
                PolynomialSelection(
                    SourceRealId(0),
                    it,
                    PolynomialExpression.Variable(SourceRealId(0)),
                    PolynomialExpression.Constant.of(bigIntOf(0)),
                )
            },
        )
        for (wrap in builders) {
            var first: PolynomialRealFormula = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
            var second: PolynomialRealFormula = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
            repeat(200) {
                first = wrap(first)
                second = wrap(second)
            }
            val deeper = wrap(first)
            var unequalSteps = 0
            var equalSteps = 0

            assertFalse(polynomialFormulasEqual(first, deeper) { unequalSteps++ })
            assertTrue(polynomialFormulasEqual(first, second) { equalSteps++ })
            assertNotEquals(first, deeper)
            assertEquals(first, second)

            assertEquals(0, unequalSteps)
            assertTrue(equalSteps > 0)
        }
    }

    @Test
    fun `formula remaps should preserve Boolean polarity and strict real relations`() {
        val input = PolynomialRealFormula.Or(
            listOf(
                PolynomialRealFormula.Not(PolynomialRealFormula.BooleanVariable(SourceBoolId(0))),
                PolynomialRealFormula.Atom(
                    PolynomialExpression.Variable(SourceRealId(0)),
                    PolynomialRelation.LT,
                    PolynomialExpression.Constant.of(bigIntOf(-2)),
                ),
            ),
        )
        val mapping = VarRemap(intArrayOf(3), intArrayOf(), intArrayOf(5))

        val remapped = input.remap(mapping)

        assertEquals(
            PolynomialRealFormula.Or(
                listOf(
                    PolynomialRealFormula.Not(PolynomialRealFormula.BooleanVariable(SourceBoolId(3))),
                    PolynomialRealFormula.Atom(
                        PolynomialExpression.Variable(SourceRealId(5)),
                        PolynomialRelation.LT,
                        PolynomialExpression.Constant.of(bigIntOf(-2)),
                    ),
                ),
            ),
            remapped,
        )
    }

    @Test
    fun `selection remaps should retain result guard and branch aliases`() {
        val zero = PolynomialExpression.Variable(SourceRealId(0))
        val source = PolynomialSelection(
            SourceRealId(0),
            PolynomialRealFormula.BooleanVariable(SourceBoolId(0)),
            PolynomialExpression.Variable(SourceRealId(1)),
            PolynomialExpression.Power(zero, 2),
        )

        val mapped = source.remap(VarRemap(intArrayOf(2), intArrayOf(), intArrayOf(3, 4)))

        assertEquals(
            PolynomialSelection(
                SourceRealId(3),
                PolynomialRealFormula.BooleanVariable(SourceBoolId(2)),
                PolynomialExpression.Variable(SourceRealId(4)),
                PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(3)), 2),
            ),
            mapped,
        )
    }

    @Test
    fun `formula storage should be independent of caller operand mutations`() {
        val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val operands = mutableListOf<PolynomialRealFormula>(variable, variable)
        val conjunction = PolynomialRealFormula.And(operands)
        val disjunction = PolynomialRealFormula.Or(operands)

        operands[0] = PolynomialRealFormula.Constant(false)
        (conjunction.operands as? MutableList)?.set(0, operands[0])
        (disjunction.operands as? MutableList)?.set(0, operands[0])

        assertEquals(listOf(variable, variable), conjunction.operands)
        assertEquals(listOf(variable, variable), disjunction.operands)
    }

    @Test
    fun `source variable count validation should reject out of range identities`() {
        val cases = listOf(
            PolynomialRealFormula.BooleanVariable(SourceBoolId(1)),
            PolynomialSelection(
                SourceRealId(1),
                PolynomialRealFormula.Constant(true),
                PolynomialExpression.Constant.of(bigIntOf(0)),
                PolynomialExpression.Constant.of(bigIntOf(1)),
            ),
            PolynomialSelection(
                SourceRealId(0),
                PolynomialRealFormula.BooleanVariable(SourceBoolId(1)),
                PolynomialExpression.Constant.of(bigIntOf(0)),
                PolynomialExpression.Constant.of(bigIntOf(1)),
            ),
            PolynomialSelection(
                SourceRealId(0),
                PolynomialRealFormula.Constant(false),
                PolynomialExpression.Variable(SourceRealId(1)),
                PolynomialExpression.Constant.of(bigIntOf(1)),
            ),
            PolynomialRealFormula.Atom(
                PolynomialExpression.Variable(SourceRealId(1)),
                PolynomialRelation.NE,
                PolynomialExpression.Constant.of(bigIntOf(0)),
            ),
        )
        for (formula in cases) {
            assertFailsWith<IllegalArgumentException> { formula.requireVariableCounts(1, 1) }
        }
    }
}
