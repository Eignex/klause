package com.eignex.klause.formats.mps

import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class MpsOrderedSetsTest {
    @Test
    fun `a semi integer range should accept zero and require an integral active value`() {
        val model = Mps.parse(
            """
            NAME SEMI
            ROWS
             N OBJ
            COLUMNS
              X OBJ 1
            BOUNDS
             LO BND X 2
             SI BND X 5
            ENDATA
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )

        val source = assertNotNull(model.copy().toLinearSourceProblem())
        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO)))
        assertNull(source.checkMpsWitness(listOf(BigFraction.ONE)))
        assertNull(source.checkMpsWitness(listOf(assertNotNull(BigFraction.ofDouble(2.5)))))
        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ofLong(2))))
    }
}
