package com.eignex.klause.formats

import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals

class MipExactExpressionCaptureTest {
    @Test
    fun `exact logarithm capture records positive domain guards`() {
        val x = functionVariable(0)
        for (opcode in listOf(MipExpressionOpcode.LOG, MipExpressionOpcode.LOG2, MipExpressionOpcode.LOG10)) {
            val tree = MipExpressionTree.Capture().apply {
                add(opcode, MipExpressionData.None, -1) { error(it) }
                add(MipExpressionOpcode.VARIABLE, MipExpressionData.Variable("x"), 0) { error(it) }
            }.finish { error(it) }
            val capture = MipExactExpressionCapture(1, { x }, { null }, ExecutionControl.Never)
            capture.capture(tree)
            assertEquals(
                TranscendentalFormula.Atom(x, PolynomialRelation.GT, functionConstant(BigFraction.ZERO)),
                capture.domains.first(),
                opcode.name,
            )
        }
    }
}
