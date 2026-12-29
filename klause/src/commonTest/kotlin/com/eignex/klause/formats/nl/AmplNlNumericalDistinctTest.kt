package com.eignex.klause.formats.nl

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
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
