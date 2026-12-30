package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SmtArithmeticCheckTest {
    @Test
    fun `integer congruence check scales linearly on distinct applications`() {
        val count = 160
        val captured = LinkedHashMap<String, SmtValue>()
        val applications = List(count) { i ->
            captured["a$i"] = SmtValue.Integer(i.toString())
            captured["b$i"] = SmtValue.Integer("0")
            captured["q$i"] = SmtValue.Integer((i * 2).toString())
            captured["r$i"] = SmtValue.Integer((i * 3).toString())
            SmtArithmeticApplication(listOf("a$i", "b$i", "q$i", "r$i"), null)
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 4_000L }, WorkMeter { work += it })
        val values = SmtRetainedValues(captured, emptyMap(), null, control)

        assertTrue(SmtArithmeticCongruenceCheck(applications, real = false).check(values))
        assertTrue(work < 4_000L)
    }

    @Test
    fun `integer congruence check rejects conflicting results and skips inactive applications`() {
        val captured = mapOf(
            "a0" to SmtValue.Integer("5"),
            "b0" to SmtValue.Integer("0"),
            "q0" to SmtValue.Integer("1"),
            "r0" to SmtValue.Integer("2"),
            "a1" to SmtValue.Integer("5"),
            "b1" to SmtValue.Integer("0"),
            "q1" to SmtValue.Integer("1"),
            "r1" to SmtValue.Integer("3"),
            "off" to SmtValue.Boolean(false),
            "on" to SmtValue.Boolean(true),
        )
        val values = SmtRetainedValues(captured, emptyMap(), null, ExecutionControl.Never)
        val activeConflict = listOf(
            SmtArithmeticApplication(listOf("a0", "b0", "q0", "r0"), "on"),
            SmtArithmeticApplication(listOf("a1", "b1", "q1", "r1"), "on"),
        )
        val inactiveConflict = listOf(
            SmtArithmeticApplication(listOf("a0", "b0", "q0", "r0"), "on"),
            SmtArithmeticApplication(listOf("a1", "b1", "q1", "r1"), "off"),
        )

        assertFalse(SmtArithmeticCongruenceCheck(activeConflict, real = false).check(values))
        assertTrue(SmtArithmeticCongruenceCheck(inactiveConflict, real = false).check(values))
    }

    @Test
    fun `real congruence check scales linearly on distinct rational applications`() {
        val count = 80
        val captured = LinkedHashMap<String, SmtValue>()
        val applications = List(count) { i ->
            captured["n$i"] = SmtValue.Real("$i.0")
            captured["d$i"] = SmtValue.Real("0.0")
            captured["r$i"] = SmtValue.Real("${i + 1}.0")
            SmtArithmeticApplication(listOf("n$i", "d$i", "r$i"), null)
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 4_000L }, WorkMeter { work += it })
        val values = SmtRetainedValues(captured, emptyMap(), null, control)

        assertTrue(SmtArithmeticCongruenceCheck(applications, real = true).check(values))
        assertTrue(work < 4_000L)
    }

    @Test
    fun `real congruence check rejects unequal results on equivalent rational inputs`() {
        val captured = mapOf(
            "n0" to SmtValue.Real("0.5"),
            "d0" to SmtValue.Real("0.0"),
            "r0" to SmtValue.Real("1.0"),
            "n1" to SmtValue.Real("(/ 1.0 2.0)"),
            "d1" to SmtValue.Real("0"),
            "r1" to SmtValue.Real("2.0"),
        )
        val values = SmtRetainedValues(captured, emptyMap(), null, ExecutionControl.Never)
        val applications = listOf(
            SmtArithmeticApplication(listOf("n0", "d0", "r0"), null),
            SmtArithmeticApplication(listOf("n1", "d1", "r1"), null),
        )

        assertFalse(SmtArithmeticCongruenceCheck(applications, real = true).check(values))
    }

    @Test
    fun `real congruence check retains semantic fallback for algebraic and uncertified arguments`() {
        val arithmetic = AlgebraicArithmetic()
        val rootA = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val rootB = arithmetic.roots(RationalPolynomial.of(-4, 0, 0, 0, 1)).last()
        val termA = SmtValue.Real("(root-obj (+ (^ x 2) (- 2)) 2)")
        val termB = SmtValue.Real("(root-obj (+ (^ x 4) (- 4)) 2)")
        val zero = SmtValue.Real("0.0")
        val one = SmtValue.Real("1.0")
        val two = SmtValue.Real("2.0")
        val captured = mapOf(
            "na" to termA,
            "nb" to termB,
            "d" to zero,
            "r1" to one,
            "r2" to two,
        )
        val conflict = listOf(
            SmtArithmeticApplication(listOf("na", "d", "r1"), null),
            SmtArithmeticApplication(listOf("nb", "d", "r2"), null),
        )
        val certifiedValues = SmtRetainedValues(
            captured,
            emptyMap(),
            null,
            ExecutionControl.Never,
            mapOf(
                termA to ExactRealValue(ExactRealExpression.Algebraic(rootA)),
                termB to ExactRealValue(ExactRealExpression.Algebraic(rootB)),
            ),
        )
        val uncertifiedValues = SmtRetainedValues(captured, emptyMap(), null, ExecutionControl.Never)

        assertFalse(SmtArithmeticCongruenceCheck(conflict, real = true).check(certifiedValues))
        assertFailsWith<SmtSourceCheckingUnavailable> {
            SmtArithmeticCongruenceCheck(conflict, real = true).check(uncertifiedValues)
        }
    }
}
