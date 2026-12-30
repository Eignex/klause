package com.eignex.klause.formats.nl

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class AmplNlNumericalDistinctTest {
    @Test
    fun `a real comparison should leave a discrete pigeonhole as one global`() {
        val n = 12
        val text = nlHeaderRows(
            "${n + 1} 0 0 0 0 2", nonlinearVariables = "${n + 1} 0 0", discrete = "0 0 0 $n 0",
        ) + buildString {
            appendLine("L0")
            appendLine("o29")
            appendLine("v0")
            appendLine("n0.1")
            appendLine("L1\no74\n$n")
            for (id in 1..n) appendLine("v$id")
            appendLine("b\n0 1 2")
            repeat(n) { appendLine("0 0 ${n - 2}") }
        }

        val source = prepareNumericalSource(AmplNl.parse(text))

        assertEquals(n, source.view.model.factors.filterIsInstance<AllDifferent>().single().operands.size)
    }

    @Test
    fun `mixed numerical search should refute a pigeonhole within the node budget`() {
        val text = nlHeaderRows("6 0 0 0 0 2", nonlinearVariables = "6 0 0", discrete = "0 0 0 5 0") + """
            L0
            o29
            v0
            n0.1
            L1
            o74
            5
            v1
            v2
            v3
            v4
            v5
            b
            0 1 2
            0 0 3
            0 0 3
            0 0 3
            0 0 3
            0 0 3
        """.trimIndent()
        val invocation = prepareSource(SourceAttachment(AmplNl.parse(text), ProblemSettings()))

        val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(16))
        val result = SourceSetup.execute(request)

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, result.linearSource?.conclusion)
    }

    @Test
    fun `parallel affine operands should settle both polarities without enumerating the domain`() {
        val header = nlHeaderRows("2 0 0 0 0 2", nonlinearVariables = "2 0 0", discrete = "0 0 0 1 0")
        for ((negation, offset) in listOf("" to 0, "o34\n" to 1)) {
            val text = header + """
                |L0
                |o29
                |v0
                |n0.1
                |L1
                |${negation}o74
                |2
                |v1
                |o0
                |v1
                |n$offset
                |b
                |0 1 2
                |0 0 1000000000
            """.trimMargin()
            val invocation = prepareSource(SourceAttachment(AmplNl.parse(text), ProblemSettings()))
            val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(16))

            val result = SourceSetup.execute(request)

            assertEquals(LinearSourceConclusion.UNSATISFIABLE, result.linearSource?.conclusion, text)
        }
    }

    @Test
    fun `a required collision should bound an otherwise unbounded integer objective`() {
        val header = nlHeaderRows(
            "2 0 1 0 0 2", nonlinearVariables = "2 0 0", discrete = "0 0 0 1 0", nonzeros = "0 1",
        )
        for ((operands, optimum) in listOf(listOf("2", "v1", "n0") to 0L, listOf("3", "v1", "n0", "n7") to 7L)) {
            val text = header + """
                |L0
                |o29
                |v0
                |n0.1
                |L1
                |o34
                |o74
                |${operands.joinToString("\n")}
                |O0 1
                |n0
                |b
                |0 1 2
                |2 0
                |G0 1
                |1 1
            """.trimMargin()
            val invocation = prepareSource(
                SourceAttachment(AmplNl.parse(text), ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = true,
            )
            val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100))

            val result = assertNotNull(SourceSetup.execute(request).linearSource)

            assertEquals(LinearSourceConclusion.OPTIMAL, result.conclusion, text)
            assertEquals(BigFraction.ofLong(optimum), result.incumbent?.objective, text)
        }
    }

    @Test
    fun `a ray crossing a forbidden value should still prove unboundedness`() {
        val text = nlHeaderRows(
            "2 0 1 0 0 2", nonlinearVariables = "2 0 0", discrete = "0 0 0 1 0", nonzeros = "0 1",
        ) + """
            L0
            o29
            v0
            n0.1
            L1
            o74
            2
            v1
            n7
            O0 1
            n0
            b
            0 1 2
            2 0
            G0 1
            1 1
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(AmplNl.parse(text), ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = true,
        )
        val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100))

        val result = SourceSetup.execute(request)

        assertEquals(LinearSourceConclusion.UNBOUNDED, result.linearSource?.conclusion)
    }

    @Test
    fun `the false branch of a discrete selection should require a collision`() {
        val text = nlHeaderRows(
            "2 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "2 0 0", discrete = "0 0 0 2 0",
        ) + """
            C0
            o35
            o74
            2
            v0
            v1
            n9
            n2
            r
            4 2
            b
            0 0 1
            0 1 2
        """.trimIndent()
        val invocation = prepareSource(SourceAttachment(AmplNl.parse(text), ProblemSettings()))
        assertTrue(assertNotNull(invocation.linearSource).view.model.factors.any { it is AllDifferent })

        val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100))
        val result = SourceSetup.execute(request)

        assertEquals(listOf(BigFraction.ONE, BigFraction.ONE), result.linearSource?.incumbent?.values?.take(2))
    }
}
