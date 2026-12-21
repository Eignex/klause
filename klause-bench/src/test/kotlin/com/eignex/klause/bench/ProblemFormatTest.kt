package com.eignex.klause.bench

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.result.MinimizeResult
import java.io.File
import kotlin.io.path.createTempFile
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ProblemFormatTest {

    private fun file(suffix: String, text: String): File = createTempFile(suffix = suffix).toFile().apply {
        writeText(text)
        deleteOnExit()
    }

    @Test
    fun `an smt-lib maximization should report its sense even with an open column`() {
        val source = file(
            ".smt2",
            "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (<= x 3))\n(maximize x)\n(check-sat)",
        )

        val ingested = SmtLibFormat.ingest(source)

        assertTrue(ingested.maximize)
        assertFailsWith<IllegalStateException> { ingested.problem }
    }

    @Test
    fun `non-unit wcnf ingestion should preserve soft clause objective costs`() {
        val source = file(
            ".wcnf",
            """
            h -1 0
            h -2 0
            5 1 2 0
            2 0
            """.trimIndent(),
        )

        val ingested = WcnfFormat.ingest(source)
        val objective = assertNotNull(ingested.objective)
        val result = assertIs<MinimizeResult.Optimal>(BacktrackSolver(ingested.problem.bake()).minimize(objective))

        assertEquals(7L, objective.evaluateLong(result.sample))
    }

    @Test
    fun `empty clause cnf and wcnf inputs should ingest as unsatisfiable benchmark models`() {
        val cnf = DimacsFormat.ingest(file(".cnf", "p cnf 1 1\n0\n"))
        val wcnf = WcnfFormat.ingest(file(".wcnf", "h 0\n3 1 0\n"))

        assertIs<SolveResult.Unsat>(BacktrackSolver(cnf.problem.bake()).solve())
        assertIs<SolveResult.Unsat>(BacktrackSolver(wcnf.problem.bake()).solve())
        assertNotNull(wcnf.objective)
    }
}
