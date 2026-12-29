package com.eignex.klause.formats.nl

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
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
            appendLine("L0\no29\nv0\nn0.1")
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
        val text = nlHeaderRows("6 0 0 0 0 2", nonlinearVariables = "6 0 0", discrete = "0 0 0 5 0") +
            "L0\no29\nv0\nn0.1\nL1\no74\n5\nv1\nv2\nv3\nv4\nv5\nb\n0 1 2\n" + "0 0 3\n".repeat(5)
        val invocation = prepareSource(SourceAttachment(AmplNl.parse(text), ProblemSettings()))

        val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(16))
        val result = SourceSetup.execute(request)

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, result.linearSource?.conclusion)
    }

    @Test
    fun `parallel affine operands should settle both polarities without enumerating the domain`() {
        val header = nlHeaderRows("2 0 0 0 0 2", nonlinearVariables = "2 0 0", discrete = "0 0 0 1 0")
        for ((negation, offset) in listOf("" to 0, "o34\n" to 1)) {
            val text = header + "L0\no29\nv0\nn0.1\nL1\n${negation}o74\n2\nv1\no0\nv1\nn$offset\n" +
                "b\n0 1 2\n0 0 1000000000"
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
        for ((operands, optimum) in listOf("2\nv1\nn0" to 0L, "3\nv1\nn0\nn7" to 7L)) {
            val text = header + "L0\no29\nv0\nn0.1\nL1\no34\no74\n$operands\nO0 1\nn0\nb\n0 1 2\n2 0\nG0 1\n1 1"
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
        ) + "L0\no29\nv0\nn0.1\nL1\no74\n2\nv1\nn7\nO0 1\nn0\nb\n0 1 2\n2 0\nG0 1\n1 1"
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
        ) + "C0\no35\no74\n2\nv0\nv1\nn9\nn2\nr\n4 2\nb\n0 0 1\n0 1 2"
        val invocation = prepareSource(SourceAttachment(AmplNl.parse(text), ProblemSettings()))
        assertTrue(assertNotNull(invocation.linearSource).view.model.factors.any { it is AllDifferent })

        val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100))
        val result = SourceSetup.execute(request)

        assertEquals(listOf(BigFraction.ONE, BigFraction.ONE), result.linearSource?.incumbent?.values?.take(2))
    }
}
