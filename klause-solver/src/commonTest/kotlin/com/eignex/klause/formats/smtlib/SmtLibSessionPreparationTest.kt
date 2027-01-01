package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtLibSessionPreparationTest {
    @Test
    fun `inconsistent product premises should refute a validated session snapshot during preparation`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession.forSnapshots({ snapshot ->
            val invocation = prepareSource(SourceAttachment(snapshot.parse(), ProblemSettings()))
            assertIs<SourceProblemRoute.Refuted>(invocation.route)
            SmtSessionResult("unsat")
        }, replies::add)

        session.execute(SExprReader("""
            (declare-const x Int) (declare-const y Int)
            (assert (= (* x y) 0))
            (assert (= (* 2 x) (+ (* 2 y) 1)))
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("unsat"), replies)
    }
}
