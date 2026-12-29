package com.eignex.klause.bnb

import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.AmplNlWitnessCheck
import com.eignex.klause.formats.nl.nlHeaderRows
import com.eignex.klause.ir.ProblemSettings
import kotlin.math.exp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SpatialCarriedCasesWitnessTest {
    @Test
    fun `ampl nl independent witness checker accepts valid and rejects invalid points`() {
        val nl = nlHeaderRows("2 1 1 0 0 1", nonlinear = "1 1", nonlinearVariables = "2 0 0", nonzeros = "0 1") + """
            C0
            o2
            v0
            v1
            L0
            o29
            v0
            n0
            O0 0
            o44
            v1
            r
            0 2 6
            b
            0 0 4
            0 0 2
            G0 1
            0 1
        """.trimIndent()
        // Valid: x0 = 2, x1 = 1 -> x0*x1 = 2 in [2, 6], x0 > 0 true, obj = exp(1) + 2.
        val ok = assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nl, doubleArrayOf(2.0, 1.0)))
        assertEquals(exp(1.0) + 2.0, ok.objective!!, 1e-6)
        assertEquals(0.0, ok.maxViolation, 1e-12)

        // Violated row: x0 = 1, x1 = 1 -> x0*x1 = 1 < 2.
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nl, doubleArrayOf(1.0, 1.0)))

        // Violated logical constraint L0 (x0 > 0): x0 = 0, x1 = 2 -> rejected.
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nl, doubleArrayOf(0.0, 2.0)))

        // Violated variable bound: x0 = 5 > 4 -> rejected.
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nl, doubleArrayOf(5.0, 1.0)))
    }

    @Test
    fun `ampl nl witness checker rejects impossible strict self comparison and declines overlapping enclosures`() {
        // Logical constraint L0: v0 * v0 < v0 * v0, tested at v0 = 2.0 with zero tolerance.
        val nlSquareSelfLt = nlHeaderRows("1 0 0 0 0 1") + """
            L0
            o22
            o2
            v0
            v0
            o2
            v0
            v0
            b
            3
        """.trimIndent()
        val sqCheck = AmplNl.checkWitness(nlSquareSelfLt, doubleArrayOf(2.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Rejected>(sqCheck)

        // Logical constraint L0: sin(v0) < sin(v0) at v0 = 1.0 -> overlapping enclosures must decline.
        val nlSinSelfLt = nlHeaderRows("1 0 0 0 0 1") + """
            L0
            o22
            o41
            v0
            o41
            v0
            b
            3
        """.trimIndent()
        val sinCheck = AmplNl.checkWitness(nlSinSelfLt, doubleArrayOf(1.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Unsupported>(sinCheck)

        // Algebraic row C0: v0 * v0 <= 3.9999999999999996 at v0 = 2.0 with zero tolerance must reject.
        val nlSquareRowViolation = nlHeaderRows("1 1 0 0 0", nonlinear = "1 0") + """
            C0
            o2
            v0
            v0
            r
            1 3.9999999999999996
            b
            3
        """.trimIndent()
        val rowCheck = AmplNl.checkWitness(nlSquareRowViolation, doubleArrayOf(2.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Rejected>(rowCheck)
    }

    @Test
    fun `ampl nl free variable complementarity requires zero activity`() {
        // Constant row body 1.0 complemented with free variable v0 (bound code 3) -> invalid at v0 = 0.0.
        val nl = nlHeaderRows("1 1 0 0 0 0") + """
            C0
            n1
            r
            5 0 1
            b
            3
        """.trimIndent()
        val check = AmplNl.checkWitness(nl, doubleArrayOf(0.0), absoluteTolerance = 1e-7)
        assertIs<AmplNlWitnessCheck.Rejected>(check)
    }

    @Test
    fun `ampl nl piecewise evaluation detects cancellation error at zero tolerance`() {
        // Piecewise min(v0, 1) with slopes [1, 0], breakpoint [1], evaluated at v0 = 2^54 equals 1, not 0.
        val nl = nlHeaderRows("1 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") + """
            C0
            o64
            2
            n1
            n1
            n0
            v0
            r
            4 0
            b
            3
        """.trimIndent()
        val check = AmplNl.checkWitness(nl, doubleArrayOf(18014398509481984.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Rejected>(check)
    }

    @Test
    fun `ampl nl witness checker certifies unary domains and preserves signed zero products`() {
        // sqrt((v0*v0 - v0*v0) - 1e-20) = 0 at v0 = 2.0 is undefined (exact operand -1e-20 < 0).
        val nlNegSqrt = nlHeaderRows("1 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") + """
            C0
            o39
            o1
            o1
            o2
            v0
            v0
            o2
            v0
            v0
            n1e-20
            r
            4 0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlNegSqrt, doubleArrayOf(2.0)))

        // atan2((-0.0) * 1.0, -1.0) >= 3.0 is false (-pi < 3.0).
        val nlNegZeroMul = nlHeaderRows("1 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") + """
            C0
            o48
            o2
            o16
            n0
            n1
            n-1
            r
            2 3.0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlNegZeroMul, doubleArrayOf(0.0)))
    }

    @Test
    fun `ampl nl variable power with possibly negative base is rejected rather than falsely refuted`() {
        // v0^v1 = 4 with v0 in [-5, 5], v1 in [1, 3] admits (-2)^2 = 4; must reject unsupported input.
        val nl = nlHeaderRows("2 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "2 0 0") + """
            C0
            o5
            v0
            v1
            r
            4 4
            b
            0 -5 5
            0 1 3
        """.trimIndent()
        kotlin.test.assertFailsWith<com.eignex.klause.formats.nl.AmplNlFormatException> {
            AmplNl.parse(nl).prepare(ProblemSettings())
        }
    }

    @Test
    fun `ampl nl witness checker uses exact conditional guards and exact objective values`() {
        // (if v0 >= 0 then 0 else 1) = 0 at v0 = -5e-8 evaluates to 1, so must reject even at tol = 1e-7.
        val nlCond = nlHeaderRows("1 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") + """
            C0
            o35
            o28
            v0
            n0
            n0
            n1
            r
            4 0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlCond, doubleArrayOf(-5e-8)))

        // Piecewise objective min(v0, 1) at v0 = 2^54 has exact value 1.0 despite floating cancellation.
        val nlObj = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "0 1 0") + """
            O0 0
            o64
            2
            n1
            n1
            n0
            v0
            b
            3
        """.trimIndent()
        val objCheck = assertIs<AmplNlWitnessCheck.Accepted>(
            AmplNl.checkWitness(nlObj, doubleArrayOf(18014398509481984.0)),
        )
        assertEquals(1.0, requireNotNull(objCheck.objective), 1e-9)
    }

    @Test
    fun `ampl nl witness checker rejects a logical row violated within the absolute tolerance`() {
        // Logical row v0 >= 0 at v0 = -5e-8.
        val nlLogical = nlHeaderRows("1 0 0 0 0 1", nonlinearVariables = "1 0 0") + """
            L0
            o28
            v0
            n0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlLogical, doubleArrayOf(-5e-8)))
    }

    @Test
    fun `ampl nl witness checker short circuits a disjunction before an undefined operand`() {
        // (v0 == 0) or (6/v0 == 3) or (1/(v0 - 2) > 0) at v0 = 2.0.
        val nlOr = nlHeaderRows("1 0 0 0 0 1", nonlinearVariables = "1 0 0") + """
            L0
            o71
            3
            o24
            v0
            n0
            o24
            o3
            n6
            v0
            n3
            o29
            o3
            n1
            o1
            v0
            n2
            n0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlOr, doubleArrayOf(2.0)))
    }

    @Test
    fun `ampl nl witness checker short circuits a negated conjunction before an undefined operand`() {
        // not((v0 == 0) and (1/(v0 - 2) > 0)) at v0 = 2.0.
        val nlNotAnd = nlHeaderRows("1 0 0 0 0 1", nonlinearVariables = "1 0 0") + """
            L0
            o34
            o21
            o24
            v0
            n0
            o29
            o3
            n1
            o1
            v0
            n2
            n0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlNotAnd, doubleArrayOf(2.0)))
    }

    @Test
    fun `ampl nl witness checker evaluates integer exponents at and beyond the Int range`() {
        // pow(v0, exponent) = 1.
        for ((exponent, v0) in listOf("-2147483648" to 1.0, "2147483648" to -1.0)) {
            val nlPower = nlHeaderRows("1 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") + """
                C0
                o5
                v0
                n$exponent
                r
                4 1
                b
                3
            """.trimIndent()
            assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlPower, doubleArrayOf(v0)), exponent)
        }
    }
}
