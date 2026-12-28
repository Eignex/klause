package com.eignex.klause.bnb

import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.AmplNlWitnessCheck
import com.eignex.klause.formats.nl.nlHeaderRows
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.plan.ExecutionOperation
import kotlin.math.asinh
import kotlin.math.cos
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SpatialCarriedCasesNlTest {
    @Test
    fun `ampl nl variable pow and presolve fixed operands solve cleanly`() {
        // Minimize v0^v1 subject to v0 in [2, 3], v1 in [2, 3], v0 + v1 = 5.
        val nl = nlHeaderRows("2 1 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "2 0 0", nonzeros = "2 0") + """
            C0
            n0
            O0 0
            o5
            v0
            v1
            r
            4 5
            b
            0 2 3
            0 2 3
            k1
            1
            J0 2
            0 1
            1 1
        """.trimIndent()
        val (assignment, objVal) = executeNl(nl, ExecutionOperation.OPTIMIZE).optimization().closedGap()
        assertEquals(8.0, objVal, 2e-2)
        val x0 = parseRealDouble(requireNotNull(assignment).realValue(0))
        val x1 = parseRealDouble(assignment.realValue(1))
        val checked = AmplNl.checkWitness(nl, doubleArrayOf(x0, x1), absoluteTolerance = 1e-4)
        val accepted = assertIs<AmplNlWitnessCheck.Accepted>(checked)
        assertEquals(8.0, accepted.objective!!, 2e-2)
    }

    @Test
    fun `ampl nl variable asinh and acosh objectives close optimality gap`() {
        // Minimize asinh(x) + 0.5 * x on x in [-2, 3]: monotone increasing, min at x = -2.
        val nlAsinh = nlHeaderRows(
            "1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0", nonzeros = "0 1",
        ) + """
            O0 0
            o50
            v0
            b
            0 -2 3
            G0 1
            0 0.5
        """.trimIndent()
        val (asinhAssign, asinhVal) = executeNl(nlAsinh, ExecutionOperation.OPTIMIZE).optimization().closedGap()
        assertEquals(asinh(-2.0) - 1.0, asinhVal, 2e-2)
        val asinhPoint = doubleArrayOf(parseRealDouble(requireNotNull(asinhAssign).realValue(0)))
        val chkAsinh = AmplNl.checkWitness(nlAsinh, asinhPoint, 1e-4)
        assertIs<AmplNlWitnessCheck.Accepted>(chkAsinh)

        // Minimize acosh(x) - 0.5 * x on x in [1, 4]: derivative 1/sqrt(x^2-1) - 0.5 = 0 -> x = sqrt(5).
        val nlAcosh = nlHeaderRows(
            "1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0", nonzeros = "0 1",
        ) + """
            O0 0
            o52
            v0
            b
            0 1 4
            G0 1
            0 -0.5
        """.trimIndent()
        val (acoshAssign, acoshVal) = executeNl(nlAcosh, ExecutionOperation.OPTIMIZE).optimization().closedGap()
        assertEquals(-0.5, acoshVal, 2e-2)
        val acoshPoint = doubleArrayOf(parseRealDouble(requireNotNull(acoshAssign).realValue(0)))
        val chkAcosh = AmplNl.checkWitness(nlAcosh, acoshPoint, 1e-4)
        assertIs<AmplNlWitnessCheck.Accepted>(chkAcosh)
    }

    @Test
    fun `cosine at 1e100 and tangent near pole and tightly scaled reciprocal solve`() {
        // Cosine at fixed argument 1e100 via Payne-Hanek range reduction: minimize cos(1e100) + v0 on v0 in [0, 1].
        val nlCosHuge = nlHeaderRows(
            "1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0", nonzeros = "0 1",
        ) + """
            O0 0
            o46
            n1e100
            b
            0 0 1
            G0 1
            0 1
        """.trimIndent()
        val execCos = executeNl(nlCosHuge, ExecutionOperation.OPTIMIZE).optimization()
        val cosVal = when (val r = execCos.result) {
            is OpenTheoryOptimum.Optimal -> r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(
                    com.eignex.klause.result.TerminationReason.SearchExhausted,
                    r.reason,
                    "cos(1e100) r=$r nonrat=${execCos.evidence.nonrationalGapBound}",
                )
                assertTrue(execCos.evidence.nonrationalGapBound != null)
                execCos.evidence.nonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected cos(1e100) result: $r")
        }
        assertEquals(cos(1e100), cosVal, 1e-5)

        // Tangent near a pole: x in [1.56, 1.57], minimize tan(x).
        val nlTanPole = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0") + """
            O0 0
            o38
            v0
            b
            0 1.56 1.57
        """.trimIndent()
        val (_, tanVal) = executeNl(nlTanPole, ExecutionOperation.OPTIMIZE).optimization().closedGap()
        assertEquals(kotlin.math.tan(1.56), tanVal, 0.05)

        // Tightly scaled reciprocal: minimize 1 / x on [1e-4, 2e-4].
        val nlRecip = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0") + """
            O0 0
            o3
            n1
            v0
            b
            0 0.0001 0.0002
        """.trimIndent()
        val optRecip = executeNl(nlRecip, ExecutionOperation.OPTIMIZE).optimal()
        // Under default absolute tolerance 1e-7, x up to 2e-4 + 1e-7 = 2.001e-4 is feasible -> 1/x >= 4997.5.
        assertTrue(optRecip.value.toDouble() in 4997.0..5001.0, "got ${optRecip.value.toDouble()}")
        val recipChk = AmplNl.checkWitness(
            nlRecip,
            doubleArrayOf(parseRealDouble(optRecip.assignment.realValue(0))),
            absoluteTolerance = 1e-6,
        )
        assertIs<AmplNlWitnessCheck.Accepted>(recipChk)
    }

    @Test
    fun `guarded variable division and one variable conditional with strict distinct zero guard solve`() {
        // Guarded variable division: if (v0 != 0) then 1/v0 else 0, subject to v0 in [-2, 2], minimize result.
        // Guarded reciprocal on v0 in [0, 2] with v0 >= 0.5 or v0 = 0.
        // Minimize (if (v0 > 0) then 1/v0 else 5) on v0 in [0, 2]:
        // At v0 <= 0 -> 5; at v0 = 2 -> 0.5 -> unique minimum 0.5 at v0 = 2 even under positive tolerance!
        val nlGuarded = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0") + """
            O0 0
            o35
            o29
            v0
            n0
            o3
            n1
            v0
            n5
            b
            0 0 2
        """.trimIndent()
        val optGuarded = executeNl(nlGuarded, ExecutionOperation.OPTIMIZE).optimal()
        assertEquals(0.5, optGuarded.value.toDouble(), 1e-2)
        val xGuarded = parseRealDouble(optGuarded.assignment.realValue(0))
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlGuarded, doubleArrayOf(xGuarded), 1e-3))

        // One-variable conditional with strict distinct-zero guard:
        // minimize (if (v0 != 0) then v0 + 1 else 0) on v0 in [0, 2] -> unique min 0 at v0 = 0!
        val nlCond = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0") + """
            O0 0
            o35
            o30
            v0
            n0
            o0
            v0
            n1
            n0
            b
            0 0 2
        """.trimIndent()
        val optCond = executeNl(nlCond, ExecutionOperation.OPTIMIZE).optimal()
        assertEquals(0.0, optCond.value.toDouble(), 1e-3)
        val xCond = parseRealDouble(optCond.assignment.realValue(0))
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlCond, doubleArrayOf(xCond), 1e-3))
    }

    @Test
    fun `wide mixed analytic rational power solves to its optimum`() {
        // Minimize v0^(3/2) + exp(v1) on v0 in [1, 100], v1 in [-2, 2], v0 + v1 >= 4.
        val nlRatPow = nlHeaderRows(
            "2 1 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "2 0 0", nonzeros = "2 0",
        ) + """
            C0
            n0
            O0 0
            o0
            o5
            v0
            n1.5
            o44
            v1
            r
            2 4
            b
            0 1 100
            0 -2 2
            k1
            1
            J0 2
            0 1
            1 1
        """.trimIndent()
        val (rpAssign, rpObj) = executeNl(nlRatPow, ExecutionOperation.OPTIMIZE).optimization().closedGap()
        // Exact min of v0^1.5 + exp(v1) on v0 + v1 >= 4 is ~7.91196 near v0 ~ 3.04, v1 ~ 0.96.
        assertEquals(7.91196, rpObj, 2e-2)
        val rpChk = AmplNl.checkWitness(
            nlRatPow,
            doubleArrayOf(
                parseRealDouble(requireNotNull(rpAssign).realValue(0)), parseRealDouble(rpAssign.realValue(1)),
            ),
            1e-3,
        )
        assertIs<AmplNlWitnessCheck.Accepted>(rpChk)
    }

    @Test
    fun `tightly bounded nested quotient solves to its optimum`() {
        // Minimize 1 / (1 + 1 / v0) = v0 / (v0 + 1) on v0 in [1, 3].
        // Monotone increasing -> min at v0 = 1 -> 0.5.
        val nlQuot = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0") + """
            O0 0
            o3
            n1
            o0
            n1
            o3
            n1
            v0
            b
            0 1 3
        """.trimIndent()
        val optQuot = executeNl(nlQuot, ExecutionOperation.OPTIMIZE).optimal()
        assertEquals(0.5, optQuot.value.toDouble(), 1e-3)
        val qChk = AmplNl.checkWitness(nlQuot, doubleArrayOf(parseRealDouble(optQuot.assignment.realValue(0))), 1e-3)
        assertIs<AmplNlWitnessCheck.Accepted>(qChk)
    }

    @Test
    fun `tightly pinned real extrema solve to their optimum`() {
        // Minimize max(v0, 2 - v0) on v0 in [0, 3] -> min 1.0 at v0 = 1.0.
        val nlExt = nlHeaderRows("1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0") + """
            O0 0
            o12
            2
            v0
            o1
            n2
            v0
            b
            0 0 3
        """.trimIndent()
        val resExt = executeNl(nlExt, ExecutionOperation.OPTIMIZE)
        val extOutcome = requireNotNull(resExt.linearSource)
        assertEquals(com.eignex.klause.solver.execution.LinearSourceConclusion.OPTIMAL, extOutcome.conclusion)
        val extIncumbent = requireNotNull(extOutcome.incumbent)
        assertEquals(1.0, requireNotNull(extIncumbent.objective).toDouble(), 1e-3)
        val extChk = AmplNl.checkWitness(nlExt, doubleArrayOf(extIncumbent.values[0].toDouble()), 1e-3)
        assertIs<AmplNlWitnessCheck.Accepted>(extChk)
    }

    @Test
    fun `ampl nl atan2 with conditional negative zero preserves negative pi branch`() {
        // atan2(if v0 >= 0 then -0.0 else 1.0, -1.0) <= -3.0, v0 in [-1, 1]
        val nl = nlHeaderRows("1 1 0 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") + """
            C0
            o48
            o35
            o28
            v0
            n0
            o16
            n0
            n1
            n-1
            r
            1 -3.0
            b
            0 -1.0 1.0
        """.trimIndent()
        val res = assertPolynomial(executeNl(nl, ExecutionOperation.SATISFY))
        val sat = assertIs<OpenTheoryResult.Sat>(res)
        val v0 = parseRealDouble(sat.assignment.realValue(0))
        assertTrue(v0 >= -1e-6, "Expected v0 >= 0 to select -0.0 branch, got $v0")
        val check = AmplNl.checkWitness(nl, doubleArrayOf(v0))
        assertIs<AmplNlWitnessCheck.Accepted>(check, "Witness rejected: $check")
    }
}
