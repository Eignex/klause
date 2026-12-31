package com.eignex.klause.formats.nl

import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class AmplNlNumericalSolveTest {
    @Test
    fun `a numerical numberof objective should retain its source optimum`() {
        val header = nlHeaderRows("1 0 1 0 0", nonlinear = "0 1", nonlinearVariables = "0 1 0")
        val body = "o60\n2\nn1\nv0\nb\n0 0 2"

        for ((sense, value) in listOf(0 to 0L, 1 to 1L)) {
            val model = AmplNl.parse("${header}O0 $sense\n$body")
            val invocation = prepareSource(
                SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = sense == 1,
            )

            val result = assertNotNull(SourceSetup.execute(SourceExecutionRequest(invocation)).linearSource)

            assertEquals(LinearSourceConclusion.OPTIMAL, result.conclusion)
            assertEquals(BigFraction.ofLong(value), result.incumbent?.objective)
        }
    }

    @Test
    fun `a numerical logical row should find a witness for a strict decimal comparison`() {
        val result = solveNumericalSource(logicalModel("o29\nv0\nn0.1", "0 1 2"))

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    @Test
    fun `a numerical real comparison should compose with discrete distinctness`() {
        val text = nlHeaderRows("3 0 0 0 0 2", nonlinearVariables = "3 0 0", discrete = "0 0 0 2 0") + """
            L0
            o29
            v0
            n0.1
            L1
            o74
            2
            v1
            v2
            b
            0 1 2
            0 0 1
            0 0 1
        """.trimIndent()

        val result = solveNumericalSource(text)

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    @Test
    fun `a numerical real comparison should compose with bounded complementarity`() {
        val text = nlHeaderRows("1 1 0 0 0 1", nonlinear = "0 0 1 0 0 0", nonlinearVariables = "1 0 0") + """
            C0
            n0
            L0
            o29
            v0
            n0.1
            r
            5 3 1
            b
            0 1 2
        """.trimIndent()

        val result = solveNumericalSource(text)

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    private fun solveNumericalSource(
        text: String,
        operation: ExecutionOperation = ExecutionOperation.SATISFY,
    ): LinearSourceConclusion? {
        val model = AmplNl.parse(text)
        val invocation = prepareSource(SourceAttachment(model, ProblemSettings()), operation)
        return SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100)),
        ).linearSource?.conclusion
    }

    @Test
    fun `a numerical square root objective should be reported as its binary64 value`() {
        val model = AmplNl.parse(
            nlHeaderRows("0 0 1 0 0", nonlinear = "0 1") + """
            O0 1
            o39
            n2
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1), bigIntOf(8)),
            ), optimalityTolerance = OptimalityTolerance(absolute = ofLong(1))),
        )
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = true,
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(sqrt(2.0), assertNotNull(outcome.incumbent?.objective).toDouble())
    }

    @Test
    fun `numerical solving should ignore common expressions referenced only by free rows`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o43
            v0
            C0
            v1
            r
            3
            b
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(-1.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should retain common expressions required by the objective`() {
        val source = nlHeaderRows(
            "1 1 1 0 0", nonlinear = "1 1", nonlinearVariables = "1 1 1", commonExpressions = "1 0 0 0 0",
        ) + """
            V1 0 0
            o43
            v0
            C0
            v1
            O0 0
            v1
            r
            3
            b
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(-1.0)))
        assertEquals(
            LinearSourceConclusion.UNSATISFIABLE,
            solveNumericalSource(source, ExecutionOperation.OPTIMIZE),
        )
    }

    @Test
    fun `numerical solving should retain common expressions referenced inside folded active powers`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o43
            v0
            C0
            o5
            v1
            n0
            r
            4 1
            b
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(-1.0)))
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should preserve common dependencies referenced by atan2 signed zero`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 3 0",
        ) + """
            V1 0 1
            n-1
            V2 0 1
            v1
            V3 1 1
            2 0
            n-0.0
            C0
            o48
            v3
            n-1
            r
            1 -3.0
            b
            4 0
        """.trimIndent()

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should evaluate zero raised to a positive variable exponent`() {
        val source = singleRowModel("o5 n0 v0", "4 0", "4 2")

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should evaluate zero raised to a zero variable exponent`() {
        val source = singleRowModel("o5 n0 v0", "4 1", "4 0")

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should reject zero raised to a negative variable exponent`() {
        val source = singleRowModel("o5 n0 v0", "4 0", "4 -1")

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should reject common expression domains in taken branches`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o3
            n1
            v0
            C0
            o35
            o24
            v0
            n0
            v1
            n7
            r
            4 7
            b
            4 0
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should guard chained conditional common expressions`() {
        val source = nlHeaderRows(
            "2 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "2 0 0", commonExpressions = "0 0 0 2 0",
        ) + """
            V2 0 1
            o3
            n1
            v0
            V3 0 1
            o35
            o29
            v1
            n0
            v2
            n-1
            C0
            o35
            o29
            v3
            n0
            v2
            n0
            r
            4 0
            b
            4 0
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0, -1.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should mask inactive total unary functions inside conditional commons`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o35
            o22
            v0
            n0
            o44
            v0
            n0
            C0
            o35
            o29
            v0
            n0
            v1
            n0
            r
            4 0
            b
            4 1000
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(1000.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should preserve negative zero through sum lists before atan2`() {
        val source = singleRowModel("o48 o54 3 n-0.0 n-0.0 n-0.0 n-1", "1 0", "4 0")

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should treat empty sum lists as positive zero before atan2`() {
        val source = singleRowModel("o48 o54 0 n-1", "1 0", "4 0")

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should preserve negative zero through asinh and atanh before atan2`() {
        for (opcode in listOf(50, 47)) {
            val source = singleRowModel("o48 o$opcode n-0.0 n-1", "1 0", "4 0")

            assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0)), "o$opcode")
            assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source), "o$opcode")
        }
    }
}
