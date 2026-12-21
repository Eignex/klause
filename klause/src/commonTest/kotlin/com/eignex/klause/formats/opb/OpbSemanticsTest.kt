package com.eignex.klause.formats.opb

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame

class OpbSemanticsTest {
    @Test
    fun `OPB preparation should retain exact declared policy on its document and lowered problem`() {
        val document = Opb.parse("+1 x1 >= 1 ;")

        val ready = assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
        val problem = assertIs<Problem>(ready.attachment.originalSource)

        assertEquals(opbSemantics, document.semantics.declared)
        assertEquals(opbSemantics, document.semantics.effective)
        assertSame(problem.semantics, document.semantics)
        assertFalse(document.semantics.relaxesFeasibility)
    }

    @Test
    fun `explicit OPB resource settings should remain authoritative`() {
        val settings = ProblemSettings(largeSpanThreshold = 19)
        val document = Opb.parse("+1 x1 >= 1 ;")

        val ready = assertIs<DeferredSourceOutcome.Ready>(document.prepare(settings))
        val problem = assertIs<Problem>(ready.attachment.originalSource)

        assertEquals(settings, problem.settings)
        assertEquals(opbSemantics, problem.semantics.effective)
    }
}
