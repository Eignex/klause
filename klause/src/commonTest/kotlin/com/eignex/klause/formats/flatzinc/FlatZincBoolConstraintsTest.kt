package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lowering.postBooleanOrder
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertEquals

class FlatZincBoolConstraintsTest {

    @Test
    fun `each bool_xor constraint should lower to one plain Xor factor`() {
        val cases = listOf(
            1 to "constraint bool_xor(a, b, c);",
            2 to "constraint bool_xor(a, b, b);\nconstraint bool_xor(c, b, b);",
        )
        for ((expected, constraints) in cases) {
            val src = "var bool: a;\nvar bool: b;\nvar bool: c;\n$constraints\nsolve satisfy;"
            val program = parseFlatZinc(src)
            assertEquals(expected, program.problem.factors.count { it is Xor }, constraints)
        }
    }

    @Test
    fun `Boolean element entries and results share one view across lookups`() {
        val source = """
            var 1..3: i; var 1..3: j;
            var bool: a; var bool: b;
            constraint array_var_bool_element(i, [a,b,a], b);
            constraint array_var_bool_element(j, [b,a,b], a);
            solve satisfy;
        """.trimIndent()

        val program = parseFlatZinc(source)
        val (first, second) = program.problem.factors.filterIsInstance<Element>()

        assertEquals(2, program.problem.factors.count { it is ReifiedLinear })
        assertEquals(listOf(second.result.toLong(), first.result.toLong(), second.result.toLong()), first.arr.toList())
        assertEquals(listOf(first.result.toLong(), second.result.toLong(), first.result.toLong()), second.arr.toList())
    }

    @Test
    fun `element views keep the literal polarity`() {
        val model = FlatZincParser(FlatZincLexer("solve satisfy;")).parse()
        val compiler = FlatZincCompiler(model)
        val bool = compiler.newBool()
        val positive = compiler.booleanElementView(Lit.make(bool, true))
        val negative = compiler.booleanElementView(Lit.make(bool, false))
        val problem = Problem.of(1, compiler.intDomains.size, compiler.intDomains.toTypedArray(), compiler.factors)

        val session = PropagationSession(problem)
        val bounds = listOf(false, true).map { value ->
            session.pinBool(bool, value)
            val domains = listOf(session.intDomain(positive), session.intDomain(negative))
            session.popLast()
            domains.map { it.min to it.max }
        }

        assertEquals(
            listOf(listOf(0L to 0L, 1L to 1L), listOf(1L to 1L, 0L to 0L)),
            bounds,
        )
    }

    @Test
    fun `an ordinary lookup keeps the view introduced by a symmetry breaking lookup`() {
        for (symmetryFirst in listOf(true, false)) {
            val symmetry = "constraint array_var_bool_element(i, [a,b], c) :: klause_symmetry;"
            val ordinary = "constraint array_bool_element(j, [true,false], a);"
            val constraints = if (symmetryFirst) listOf(symmetry, ordinary) else listOf(ordinary, symmetry)
            val source = """
                var 1..2: i; var 1..2: j;
                var bool: a; var bool: b; var bool: c;
                ${constraints.joinToString("\n")}
                solve satisfy;
            """.trimIndent()

            val program = parseFlatZinc(source)
            val problem = program.problem

            val implied = checkNotNull(problem.impliedFactorMask)
            val ordinaryChannelVars = problem.factors.indices.filter { !implied[it] }.mapNotNull {
                (problem.factors[it] as? ReifiedLinear)?.auxBoolVar
            }

            assertEquals(listOf(program.boolVarsByName.getValue("a")), ordinaryChannelVars, "$symmetryFirst")
            assertEquals(3, problem.factors.count { it is ReifiedLinear }, "$symmetryFirst")
        }
    }

    @Test
    fun `non-strict Boolean ordering keeps the model in Boolean coordinates`() {
        val predicates = listOf("increasing_bool", "fzn_decreasing_bool")
        for (predicate in predicates) {
            val source = """
                var bool: first;
                var bool: second;
                constraint $predicate([first, second, first]);
                solve satisfy;
            """.trimIndent()

            val program = parseFlatZinc(source)

            assertEquals(0, program.problem.numIntVars, predicate)
        }
    }

    @Test
    fun `Boolean ordering propagates signed repeated inputs in both directions`() {
        for (ascending in listOf(true, false)) {
            val compiler = FlatZincCompiler(FlatZincParser(FlatZincLexer("solve satisfy;")).parse())
            val first = compiler.newBool()
            val last = compiler.newBool()
            val positive = Lit.make(first, true)
            val negative = Lit.negate(positive)
            val literals = intArrayOf(positive, negative, negative, Lit.make(last, true))

            compiler.postBooleanOrder(literals, ascending)
            val problem = Problem.of(2, 0, emptyArray(), compiler.factors)
            val result = PropagationSession(problem)

            assertEquals(!ascending, result.boolValue(first), "ascending=$ascending")
            assertEquals(ascending, result.boolValue(last), "ascending=$ascending")
        }
    }
}
