package com.eignex.klause.theory.transcendental

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class TranscendentalSearchComponentTest {

    @Test
    fun `open integer coordinate should split at integral boundaries instead of fractions`() {
        val i = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, i)
        val formula = TranscendentalFormula.And(
            listOf(
                TranscendentalFormula.Atom(i, PolynomialRelation.GE, constant(0)),
                TranscendentalFormula.Atom(i, PolynomialRelation.LE, constant(1)),
                TranscendentalFormula.Atom(exp, PolynomialRelation.GT, constant(2)),
            ),
        )
        val source = TranscendentalProblem(formula, mapOf("i" to 0), emptyMap(), emptyMap())
        val root = TranscendentalCondition(
            PolynomialCondition(lower = mapOf(0 to BigFraction.ZERO), upper = mapOf(0 to BigFraction.ONE)),
        )
        val component = TranscendentalSearchComponent(
            source = source,
            service = TranscendentalTheoryService(source),
            root = root,
            depth = TranscendentalSplitDepth(maximum = 1),
            rootUnknown = true,
        )

        val branch = assertNotNull(component.nextBranch(SearchSession(emptyList())))
        assertEquals(2, branch.size)
        val left = assertIs<TranscendentalSplit>(assertIs<SearchDecision.Theory>(branch[0]).decision)
        val right = assertIs<TranscendentalSplit>(assertIs<SearchDecision.Theory>(branch[1]).decision)
        assertEquals(BigFraction.ZERO, left.boundary)
        assertEquals(BigFraction.ZERO, right.boundary)
        assertEquals(true, left.atMost)
        assertEquals(false, right.atMost)

        val session = SearchSession(listOf(component), branchers = listOf(component))
        val satisfied = assertIs<SearchResult.Satisfied>(session.solve(numBoolVars = 0))
        val witness = assertNotNull(satisfied.model.valueOf(component.witnessKey))
        assertEquals("1", witness.integers.single().toString())
    }

    @Test
    fun `strict bounds enclosing no integer should refute open integer coordinate immediately`() {
        val i = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, i)
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(exp, PolynomialRelation.GT, constant(0)),
            mapOf("i" to 0),
            emptyMap(),
            emptyMap(),
        )
        val root = TranscendentalCondition(
            PolynomialCondition(lower = mapOf(0 to BigFraction.ZERO), upper = mapOf(0 to BigFraction.ONE)),
            lowerStrict = setOf(0),
            upperStrict = setOf(0),
        )
        val component = TranscendentalSearchComponent(
            source = source,
            service = TranscendentalTheoryService(source),
            root = root,
        )

        val result = component.propagate(SearchSession(emptyList()))

        assertIs<ComponentResult.Conflict>(result)
    }

    @Test
    fun `registered session should explain boolean conflicts and solve transcendental disjunction`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val b0 = TranscendentalFormula.BooleanVariable(SourceBoolId(0))
        val b1 = TranscendentalFormula.BooleanVariable(SourceBoolId(1))
        val impossibleBranch = TranscendentalFormula.And(
            listOf(
                TranscendentalFormula.Not(b0),
                TranscendentalFormula.Atom(exp, PolynomialRelation.LE, constant(0)),
            ),
        )
        val feasibleBranch = TranscendentalFormula.And(
            listOf(
                b0,
                b1,
                TranscendentalFormula.Atom(x, PolynomialRelation.EQ, constant(0)),
                TranscendentalFormula.Atom(exp, PolynomialRelation.EQ, constant(1)),
            ),
        )
        val source = TranscendentalProblem(
            TranscendentalFormula.Or(listOf(impossibleBranch, feasibleBranch)),
            emptyMap(),
            mapOf("x" to 0),
            mapOf("b0" to 0, "b1" to 1),
        )
        val component = TranscendentalSearchComponent(
            source = source,
            service = TranscendentalTheoryService(source),
        )
        val session = SearchSession(
            listOf(component),
            branchers = listOf(component),
            atoms = SearchAtomRegistry(source.boolCount),
        )

        val satisfied = assertIs<SearchResult.Satisfied>(session.solve(numBoolVars = source.boolCount))
        val witness = assertNotNull(satisfied.model.valueOf(component.witnessKey))
        assertTrue(witness.bools[0])
        assertTrue(witness.bools[1])
    }

    private fun constant(value: Long): TranscendentalExpression.Constant =
        TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BigFraction.ofLong(value).num))
}
