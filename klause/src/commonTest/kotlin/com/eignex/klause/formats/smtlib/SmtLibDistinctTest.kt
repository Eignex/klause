package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.exactRational
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.transcendental.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtLibDistinctTest {
    @Test
    fun `open distinct integer positions should refute a repeated variable without closing bounds`() {
        val source = admitSmt("(declare-const x Int) (declare-const y Int) (assert (distinct x y x))")

        assertEquals(null, source.model.intDomainOrNull(0))
        assertIs<OpenTheoryResult.Unsat>(source.solveSource())
    }

    @Test
    fun `repeated asserted integer positions should reject every finite point`() {
        val source = admitSmt("(declare-const x Int) (assert (<= 0 x 1)) (assert (distinct x x))")

        val result = BacktrackSolver(source.model.bake()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `asserted Boolean distinct should retain literal complements without integer channels`() {
        val source = admitSmt("(declare-const b Bool) (declare-const c Bool) (assert (distinct b (not c)))")

        val points = BacktrackSolver(source.model.bake()).enumerate(BacktrackParams(randomSeed = 0L)).map {
            it.boolValue(source.boolVarNames.getValue("b")) to it.boolValue(source.boolVarNames.getValue("c"))
        }.toSet()

        assertEquals(0, source.model.numIntVars)
        assertEquals(setOf(false to false, true to true), points)
    }

    @Test
    fun `a false distinct reifier should require an original affine collision`() {
        val source = admitAssertions("(<= 0 x 1)", "(<= 0 y 1)", "(not (distinct (+ x 1) y))", ints = "x y")

        val points = BacktrackSolver(source.model.bake()).enumerate(BacktrackParams(randomSeed = 0L)).map {
            it.intValue(source.intVarNames.getValue("x")) to it.intValue(source.intVarNames.getValue("y"))
        }.toSet()

        assertEquals(setOf(0L to 1L), points)
    }

    @Test
    fun `three Boolean distinct operands should refute the original pigeonhole constraint`() {
        val source = admitAssertions("(distinct a b c)", bools = "a b c")

        val result = BacktrackSolver(source.model.bake()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
        assertEquals(0, source.model.numIntVars)
    }

    @Test
    fun `false real distinct should retain an exact rational collision`() {
        val source = admitSmt("(declare-const x Real) (assert (not (distinct x (/ 1 3))))")

        val point = source.satisfyingAssignment()
        assertEquals(BigFraction.of(BIG_ONE, bigIntOf(3)),
            exactRational(point.realValue(source.realVarNames.getValue("x"))))
    }

    @Test
    fun `mixed distinct operands should keep integer and real coordinate namespaces`() {
        val source = admitAssertions("(= i 0)", "(= x 1.0)", "(distinct i x)", ints = "i", reals = "x")

        val point = source.satisfyingAssignment()
        assertEquals("0", point.intValue(source.intVarNames.getValue("i")))
        assertEquals(BigFraction.ONE,
            exactRational(point.realValue(source.realVarNames.getValue("x"))))
    }

    @Test
    fun `wide affine distinct coefficients should retain their original integer coordinates`() {
        val coefficient = "100000000000000000000000000000000000001"
        val source = admitAssertions("(distinct (* $coefficient x) (* $coefficient y))", ints = "x y")

        assertEquals(2, source.model.numIntVars)
        val unsat = admitAssertions("(distinct (* $coefficient x) (* $coefficient y))", "(= x y)", ints = "x y")
        assertIs<OpenTheoryResult.Unsat>(unsat.solveSource())
        val sat = admitAssertions(
            "(distinct (* $coefficient x) (* $coefficient y))",
            "(= x 0)",
            "(= y 1)",
            ints = "x y",
        )
        assertIs<OpenTheoryResult.Sat>(sat.solveSource())
    }

    @Test
    fun `native polynomial distinct should reject a nonadjacent source collision`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (distinct x 1 x))")

        val result = OpenTheoryPipeline.execute(source.realSource().pipelineRequest(),
            engine = FiniteEngine.BACKTRACK).result

        assertEquals(3, assertIs<PolynomialDistinct>(source.formula).operands.size)
        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `native polynomial Boolean distinct should preserve original truth correlation`() {
        val source = SmtLibPolynomial.parse("(declare-const a Bool) (declare-const b Bool) " +
            "(assert (= a b)) (assert (distinct a b))")

        val result = OpenTheoryPipeline.execute(source.realSource().pipelineRequest(),
            engine = FiniteEngine.BACKTRACK).result

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `negated function distinct should retain invalid logarithm domains`() {
        val input = admitSmt("(assert (not (distinct (log 0) (log 0))))")
        val source = assertIs<TranscendentalProblem>(input.source.originalSource)

        val result = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `an unused Boolean distinct binding should retain its function operand domains`() {
        val input = admitSmt("(assert (let ((d (distinct (log 0) (log 0)))) true))")
        val source = assertIs<TranscendentalProblem>(input.source.originalSource)

        val result = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `binary integer and difference distinct assertions should stay compact without auxiliary booleans`() {
        val script = buildString {
            appendLine("(set-logic QF_IDL)")
            for (i in 0 until 6) {
                appendLine("(declare-const x$i Int)")
                appendLine("(assert (<= 0 x$i 4))")
            }
            for (i in 0 until 6) {
                for (j in i + 1 until 6) {
                    appendLine("(assert (distinct x$i x$j))")
                }
            }
            appendLine("(assert (distinct (- x0 x1) 2))")
            appendLine("(assert (not (= (- x2 x3) 1)))")
            appendLine("(check-sat)")
        }
        val source = admitSmt(script)

        assertEquals(0, source.model.numBoolVars)
        assertEquals(29, source.model.factors.size)
        assertIs<SolveResult.Unsat>(BacktrackSolver(source.model.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `open nonlinear distinct abs chained equality and root let should keep zero booleans`() {
        val script = """
            (set-logic QF_NIA)
            (declare-const x Int)
            (declare-const y Int)
            (declare-const z Int)
            (assert (let ((b1 (and (distinct x y) (= x y z))) (b2 (= (abs (- x y)) 0))) (and b1 b2)))
            (assert (= (* x x) (* y y)))
            (check-sat)
        """.trimIndent()
        val source = admitSmt(script)

        assertEquals(0, source.model.numBoolVars)
        assertIs<OpenTheoryResult.Unsat>(source.solveSource())
    }

    @Test
    fun `deferred root let bindings should preserve shadowing and shared disjunction semantics`() {
        val script = """
            (set-logic QF_IDL)
            (declare-const x Int)
            (declare-const y Int)
            (assert (<= 0 x 2))
            (assert (<= 0 y 2))
            (assert
              (let ((a (= x 1)))
                (let ((b (or a (= y 2))))
                  (and
                    (let ((a (= x 2))) (not a))
                    b
                    (not (= y 2))))))
            (check-sat)
        """.trimIndent()
        val source = admitSmt(script)

        val point = source.satisfyingAssignment()
        assertEquals("1", point.intValue(source.intVarNames.getValue("x")))
    }
}
