package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull

class LinearSourceToleranceTest {
    @Test
    fun `canceling terms on one column should retain separate relative slack`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ONE, SemanticRational.ONE)),
            listOf(
                LinearSourceRow(
                    listOf(
                        LinearSourceTerm(0, SemanticRational.ofLong(4)),
                        LinearSourceTerm(0, SemanticRational.ofLong(-4)),
                    ),
                    upper = SemanticRational.ofLong(-1),
                ),
            ),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(4))),
            ).resolve(),
        )

        val qualification = assertNotNull(source.toleranceQualification(ExecutionControl.Never))

        assertFalse(qualification.verify())
    }
}
