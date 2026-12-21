package com.eignex.klause.cli
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOption
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.util.numbers.BigFraction
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class WcnfModeTest {

    @Test
    fun `weighted unit local search should find the exact zero-cost assignment`() {
        val doc = Dimacs.parseWcnf("3 1 0\n7 -2 0\n")
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(doc), ExecutionOperation.OPTIMIZE, FiniteEngine.LOCAL_SEARCH),
        )
        val solved = assertIs<SourceExecutionResult.Finite>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, ExecutionOptions(ExecutionOption.nodeLimit(500L))),
            ),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.result.outcome)
        val sample = assertNotNull(completed.bestSample)
        val exactCost = assertNotNull(invocation.exactObjectiveValue)

        assertEquals(true, sample.boolValue(0))
        assertEquals(false, sample.boolValue(1))
        assertEquals(BigFraction.ZERO, exactCost(sample))
    }

    private fun wcnf(text: String): String = File.createTempFile("wcnf", ".wcnf").apply {
        writeText(text)
        deleteOnExit()
    }.absolutePath

    @Test
    fun `a new-format weighted instance should prove the minimum-cost solution`() {
        val out = captureStdout { main(arrayOf("-e", "bt", wcnf("h 1 2 0\n3 -1 0\n1 -2 0\n"))) }
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 1" in out.lines().map { it.trim() }, "expected optimum cost 1: $out")
        val model = out.lines().last { it.startsWith("v ") }.removePrefix("v ").trim()
        assertEquals("01", model, out)
    }

    @Test
    fun `an old-format p wcnf instance should route and prove its optimum`() {
        val out = captureStdout {
            main(arrayOf("-e", "bt", wcnf("p wcnf 3 4 10\n10 1 2 3 0\n1 -1 0\n2 -2 0\n3 -3 0\n")))
        }
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 1" in out.lines().map { it.trim() }, "expected optimum cost 1: $out")
    }

    @Test
    fun `default weighted optimization should publish a source cost above double integer precision`() {
        val out = captureStdout {
            main(arrayOf(wcnf("9007199254740993 1 2 0\n9007199254740994 -1 0\n9007199254740994 -2 0\n")))
        }
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 9007199254740993" in out.lineSequence().toList(), out)
        assertEquals("v 00", out.lineSequence().last { it.startsWith("v ") }, out)
    }

    @Test
    fun `infeasible hard clauses should print s UNSATISFIABLE`() {
        val out = captureStdout { main(arrayOf(wcnf("h 1 0\nh -1 0\n2 -2 0\n"))) }
        assertTrue("s UNSATISFIABLE" in out, out)
    }

    @Test
    fun `the wcnf extension and the explicit format should both route to the WCNF front-end`() {
        val path = wcnf("h 1 0\n1 -1 0\n")
        val byExt = captureStdout { main(arrayOf("-e", "bt", path)) }
        val byFormat = captureStdout { main(arrayOf("-e", "bt", "--format", "wcnf", path)) }
        assertTrue("s OPTIMUM FOUND" in byExt && "s OPTIMUM FOUND" in byFormat, "$byExt\n---\n$byFormat")
    }
}
