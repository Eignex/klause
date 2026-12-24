package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import org.junit.Test
import kotlin.test.assertIs

class SourceExecutionProjectionTest {
    @Test
    fun `root bounds should refute an exact contradiction beyond binary64 range`() {
        val huge = "1" + "0".repeat(399) + ".0"
        val source = admitSmt("""
            (declare-const x Real)
            (assert (>= x $huge))
            (assert (<= x 1.0))
        """.trimIndent()).source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)

        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        assertIs<OpenTheoryResult.Unsat>(assertIs<OpenTheoryExecution.Satisfy>(result.result).result)
    }

    @Test(timeout = 300)
    fun `mixed search should refute an unprojectable disjunct without a solver time limit`() {
        val tiny = "(/ 1.0 1" + "0".repeat(400) + ".0)"
        val source = admitSmt("""
            (declare-const x Real)
            (declare-const n Int)
            (declare-const b Bool)
            (assert (<= 0.0 x))
            (assert (<= x 1.0))
            (assert (or b (>= (* $tiny x) 0.1)))
            (assert (=> b (> n 5)))
            (assert (=> b (< n 3)))
        """.trimIndent()).source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)

        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        assertIs<OpenTheoryResult.Unsat>(assertIs<OpenTheoryExecution.Satisfy>(result.result).result)
    }
}
