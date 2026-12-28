package com.eignex.klause.formats.smtlib

import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SmtArithmeticReductionTest {
    private var diagnostic: String? = null

    @Test
    fun `variable integer division should keep euclidean signs`() {
        val input = admitAssertions("(= n (- 7))", "(= d (- 3))", "(= (div n d) 3)", "(= (mod n d) 2)", ints = "n d")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `zero integer division should preserve evaluated argument congruence`() {
        val input = admitAssertions("(= x y)", "(distinct (div (+ x 1) 0) (div (+ 1 y) 0))", ints = "x y")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `zero quotient and remainder should have independent total values`() {
        val input = admitSmt("(assert (= (div 4 0) 12)) (assert (= (mod 4 0) (- 9)))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `variable real division should preserve its exact rational value`() {
        val input = admitAssertions("(= n 1.0)", "(= d 2.0)", "(= (/ n d) 0.5)", reals = "n d")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `zero real division should preserve evaluated argument congruence`() {
        val input = admitAssertions("(= x y)", "(distinct (/ (+ x 1.0) 0.0) (/ (+ 1.0 y) 0.0))", reals = "x y")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `nonlinear floor should round negative arguments down`() {
        val input = admitAssertions("(= x 1.5)", "(= (to_int (- (* x x))) (- 3))", reals = "x")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `nonlinear integrality should reject a fractional square`() {
        val input = admitSmt("(declare-const x Real) (assert (= x 0.5)) (assert (is_int (* x x)))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `indexed divisibility should accept arbitrary width indices`() {
        val input = admitAssertions("(= x 18446744073709551618)", "((_ divisible 18446744073709551618) x)", ints = "x")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `indexed divisibility should refute a nonmultiple`() {
        val input = admitSmt("(declare-const x Int) (assert (= x 7)) (assert ((_ divisible 3) x))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `symbolic integer powers should have exact integer witnesses`() {
        val input = admitAssertions("(= b 2)", "(= e 3)", "(= (** b e) 8)", ints = "b e")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `fixed negative powers should preserve unit signs and zero nonunit values`() {
        val input = admitSmt("(assert (and " + negativePowers.joinToString(" ") { (power, expected) ->
            "(= $power $expected)"
        } + "))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `fixed negative powers should refute incorrect unit and nonunit values`() {
        val input = admitSmt("(assert (or " + negativePowers.joinToString(" ") { (power, expected) ->
            "(distinct $power $expected)"
        } + "))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `fixed wide negative powers should preserve an open symbolic integer base`() {
        val input = admitAssertions("(< b (- 1))", "(= (** b (- 18446744073709551618)) 0)", ints = "b")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `fixed wide negative powers should refute a nonzero result for an open nonunit base`() {
        val input = admitAssertions("(< b (- 1))", "(distinct (** b (- 18446744073709551618)) 0)", ints = "b")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `integer exponentiation should reject real exponents in dead branches`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(assert (or true (= (** 2 1.5) 2)))")
        }
    }

    @Test
    fun `divisibility should reject invalid indexes in dead branches`() {
        for (operator in listOf("(_ divisible 0)", "(_ divisible |3|)", "(|_| divisible 3)")) {
            assertFailsWith<UnsupportedSmtException> {
                admitSmt("(assert (or true ($operator 2)))")
            }
        }
    }

    @Test
    fun `qualified integer division should retain its integer result sort`() {
        val input = admitSmt("(assert (= ((as div Int) 7 3) 2))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `floor checks should retain native algebraic authority`() {
        val input = admitAssertions("(= (* x x) 2.0)", "(> x 0.0)", "(= (to_int x) 1)", reals = "x")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `source arithmetic rejection should withhold library satisfaction`() {
        val original = admitAssertions("(= b 2)", "(= e 3)", "(= (** b 3) 8)", ints = "b e")
        val input = original.copy(sourceChecks = original.sourceChecks +
            SmtArithmeticCheck(SmtArithmeticOperation.POWER, listOf("b", "e", "b")))
            .withSourceWitnessValidation()

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNKNOWN, result, diagnostic)
    }

    @Test
    fun `inactive arithmetic operands should preserve logarithm domains`() {
        val input = admitSmt("(assert (= (ite false (to_int (log (- 1.0))) 0) 0))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `active floor obligations should survive an earlier inactive occurrence`() {
        val input = admitSmt("(declare-const p Bool) (assert (not p)) " +
            "(assert (= (ite p (to_int (log 2.0)) 0) 0)) " +
            "(assert (= (ite (not p) (to_int (log 2.0)) 0) 1))")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
    }

    @Test
    fun `source integer power checks should reject an incorrect candidate`() {
        val values = object : SmtModelValues {
            override val cancellation = com.eignex.klause.util.ExecutionControl.Never
            override fun checkpoint(units: Long) = Unit
            override fun integer(name: String): String = mapOf("b" to "2", "e" to "3", "r" to "7").getValue(name)
            override fun boolean(name: String): Boolean = error("unexpected Boolean")
            override fun real(name: String): String = error("unexpected real")
            override fun value(name: String): SmtValue = SmtValue.Integer(integer(name))
        }

        val accepted = SmtArithmeticCheck(SmtArithmeticOperation.POWER, listOf("b", "e", "r")).check(values)

        assertEquals(false, accepted)
    }

    @Test
    fun `zero division interpretation should retain the selected result`() {
        val original = admitSmt("(assert (= (div 4 0) 12))")
        var interpretation: SmtValue.Function? = null
        val input = original.copy(sourceChecks = original.sourceChecks + SmtSourceCheck { values ->
            interpretation = values.value("@operation:div") as SmtValue.Function
            true
        }).withSourceWitnessValidation()

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
        assertEquals(listOf(listOf(SmtValue.Integer("4"), SmtValue.Integer("0")) to SmtValue.Integer("12")),
            interpretation?.entries)
    }

    @Test
    fun `unobserved zero division arguments should have one total default`() {
        val original = admitSmt("(declare-const |operation:div| Int) (assert (= |operation:div| 5))")
        var interpretation: SmtValue.Function? = null
        val input = original.copy(sourceChecks = original.sourceChecks + SmtSourceCheck { values ->
            interpretation = values.value("@operation:div") as SmtValue.Function
            values.integer("operation:div") == "5"
        }).withSourceWitnessValidation()

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
        assertEquals(SmtValue.Integer("0"), interpretation?.default)
        assertEquals(emptyList(), interpretation?.entries)
    }

    @Test
    fun `lexical literals should remain independent of quoted coordinate fixings`() {
        val scripts = listOf(
            "(declare-const |1| Int) (assert (= 1 2))",
            "(declare-const |1| Int) (assert (= |1| 2)) (assert (= 1 2))",
            "(declare-const |1.5| Real) (assert (= 1.5 2.5))",
            "(declare-const |1.5| Real) (assert (= |1.5| 2.5)) (assert (= 1.5 2.5))",
            "(declare-const |#b1| Int) (assert (= |#b1| 2)) (assert (= #b1 #b0))")

        for (script in scripts) {
            val result = solve(admitSmt("$script (assert (= (** 1 0) 1))"))

            assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
        }
    }

    @Test
    fun `quoted numeric coordinates should retain their independently checked source value`() {
        val original = admitSmt("(declare-const |1| Int) (declare-const |2| Int) " +
            "(assert (= |1| 2)) (assert (= |2| 3)) (assert (= (+ 1 |1| |2|) 6)) " +
            "(assert (= (** 1 0) 1))")
        val input = original.copy(sourceChecks = original.sourceChecks + SmtSourceCheck { values ->
            values.integer("1") == "2" && values.integer("2") == "3"
        }).withSourceWitnessValidation()

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `general division should retain independently refuted integer premises`() {
        for (term in listOf("(/ x x)", "(div (* x x) 2)")) {
            val input = admitAssertions("(= (* 2 x) (+ (* 2 y) 1))", "(= $term 0)", ints = "x y")

            val result = solve(input)

            assertEquals(FiniteSolveVerdict.UNSAT, result, diagnostic)
        }
    }

    @Test
    fun `zero real division should remain total in an absorbed Boolean branch`() {
        val input = admitAssertions("(= b (or true (> (/ 1.0 0.0) 0.0)))", "b", bools = "b")

        val result = solve(input)

        assertEquals(FiniteSolveVerdict.SAT, result, diagnostic)
    }

    @Test
    fun `global fixings should not overwrite shadowed let bindings`() {
        val cases = listOf(
            "shadowed constant" to
                "(declare-const x Real) (assert (= x 0.5)) (assert (let ((x 1.0)) (is_int x)))",
            "parallel sibling reads global" to
                "(declare-const x Real) (assert (= x 0.5)) " +
                "(assert (let ((x 1.0) (y x)) (and (is_int x) (not (is_int y)))))",
            "shadowed unfixed variable" to
                "(declare-const x Real) (declare-const y Real) (assert (= x 0.5)) " +
                "(assert (<= 1.0 y)) (assert (<= y 1.5)) (assert (let ((x y)) (is_int x)))",
            "shadowed inside ite and cached global" to
                "(declare-const x Real) (declare-const b Bool) (assert (= x 0.5)) " +
                "(assert (not (is_int x))) (assert (let ((x 1.0)) (ite b (is_int x) (is_int (+ x 1.0)))))",
        )
        for ((label, script) in cases) {
            val result = solve(admitSmt(script))

            assertEquals(FiniteSolveVerdict.SAT, result, "$label: $diagnostic")
        }
    }

    @Test
    fun `equality chain fixing in arithmetic reduction should propagate linearly`() {
        val n = 400
        val script = buildString {
            appendLine("(declare-const u Int)")
            for (i in 0..n) appendLine("(declare-const x$i Int)")
            appendLine("(assert (= x0 0))")
            for (i in 1..n) appendLine("(assert (= x$i x${i - 1}))")
            appendLine("(assert (= (div u 0) 1))")
        }
        val captured = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 40_000L }, WorkMeter { work += it })

        val reduced = reduceSmtArithmetic(captured, control)
        val problem = lowerReducedArithmetic(reduced)
        val sat = assertIs<OpenTheoryResult.Sat>(problem.solveThroughSetup())

        assertEquals("0", sat.assignment.intValue(problem.intVarNames.getValue("x$n")))
    }

    @Test
    fun `nonzero literal divisions should omit pairwise congruence obligations`() {
        val n = 400
        val script = buildString {
            appendLine("(declare-const u Int)")
            for (i in 0 until n) appendLine("(declare-const x$i Int)")
            appendLine("(assert (= (div u 0) 1))")
            appendLine("(assert (<= 7 x0 7))")
            appendLine("(assert (= (div x0 2) 3))")
            appendLine("(assert (= (mod x0 2) 1))")
            for (i in 1 until n) appendLine("(assert (>= (div x$i 2) 0))")
        }
        val captured = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 55_000L }, WorkMeter { work += it })

        val reduced = reduceSmtArithmetic(captured, control)
        val problem = lowerReducedArithmetic(reduced)
        val sat = assertIs<OpenTheoryResult.Sat>(problem.solveThroughSetup())

        assertEquals("7", sat.assignment.intValue(problem.intVarNames.getValue("x0")))
        assertEquals(
            FiniteSolveVerdict.UNSAT,
            solve(
                admitSmt(
                    "(declare-const u Int) (declare-const x Int) " +
                        "(assert (= (div u 0) 1)) (assert (<= 7 x 7)) (assert (= (div x 2) 4))",
                ),
            ),
            diagnostic,
        )
    }

    @Test
    fun `arithmetic reduction resolves qualified identifier against let binding`() {
        val commands = SExprReader(
            "(declare-const c Int) (assert (let ((c 5)) (= (div (as c Int) 2) 2))) (assert (= c 9))",
        ).readAll()
        val reduced = reduceSmtArithmetic(captureSmtSource(commands, ExecutionControl.Never), ExecutionControl.Never)

        assertEquals(FiniteSolveVerdict.SAT, solve(lowerReducedArithmetic(reduced)), diagnostic)
    }

    private fun lowerReducedArithmetic(reduced: SmtReduction): SmtLibProblem = lowerSmtReduction(
        reduced,
        DEFAULT_UNBOUNDED_INT_LO,
        DEFAULT_UNBOUNDED_INT_HI,
        KlauseConfig.current.problemSettings(),
        ExecutionControl.Never,
        resolveSmtLibSemantics(DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI),
        arithmeticReduced = true,
    ).withSourceWitnessValidation()

    private fun solve(input: SmtLibProblem): FiniteSolveVerdict {
        val result = input.solveThroughSetup()
        diagnostic = result.toString()
        return when (result) {
            is OpenTheoryResult.Sat -> FiniteSolveVerdict.SAT
            is OpenTheoryResult.Unsat -> FiniteSolveVerdict.UNSAT
            is OpenTheoryResult.Unknown -> FiniteSolveVerdict.UNKNOWN
        }
    }

    private val negativePowers = listOf(
        "(** (- 2) (- 3))" to "0", "(** (- 2) (- 2))" to "0",
        "(** (- 1) (- 3))" to "(- 1)", "(** (- 1) (- 2))" to "1",
        "(** 0 (- 3))" to "0", "(** 0 (- 2))" to "0",
        "(** 1 (- 3))" to "1", "(** 1 (- 2))" to "1",
        "(** 2 (- 3))" to "0", "(** 2 (- 2))" to "0",
    )
}
