package com.eignex.klause.formats.opb

import com.eignex.klause.ir.ProblemSettings
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame

class OpbSemanticsTest {
    @Test
    fun `OPB lowering should retain exact declared policy on its source wrapper`() {
        val document = Opb.parse("+1 x1 >= 1 ;")

        val source = document.toProblem()

        assertEquals(opbSemantics, source.semantics.declared)
        assertEquals(opbSemantics, source.semantics.effective)
        assertSame(source.problem.semantics, source.semantics)
        assertFalse(source.semantics.relaxesFeasibility)
    }

    @Test
    fun `explicit OPB resource settings should remain authoritative`() {
        val settings = ProblemSettings(largeSpanThreshold = 19)
        val document = Opb.parse("+1 x1 >= 1 ;")

        val source = document.toProblem(settings)

        assertEquals(settings, source.problem.settings)
        assertEquals(opbSemantics, source.semantics.effective)
    }
}
