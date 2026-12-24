package com.eignex.klause.bench.profile

import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PreparedArithmeticLearningProfileTest {
    @Test
    fun `preparation request should select numerical LP for tolerant FlatZinc models and exact for OPB`() {
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }
        val fzn = parseFlatZinc("var 0..2: x; constraint int_le(1, x); solve satisfy;").problem
        val opbOutcome = Opb.parse("* #variable= 1 #constraint= 1\n+1 x1 >= 1 ;\n").prepare(ProblemSettings(), stop)
        val opb = assertIs<DeferredSourceOutcome.Ready>(opbOutcome).attachment.originalSource as Problem

        val fznRequest = PreparedArithmeticLearningProfile.preparationRequest(fzn, stop)
        val opbRequest = PreparedArithmeticLearningProfile.preparationRequest(opb, stop)

        assertTrue(fznRequest.numericalLp)
        assertFalse(opbRequest.numericalLp)
    }
}
