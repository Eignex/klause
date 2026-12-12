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

    @Test
    fun `a fixed position SOS header should start its own set even with a numeric label`() {
        val source = assertNotNull(Mps.parse(
            """
            NAME SOS
            ROWS
             N OBJ
            COLUMNS
                A OBJ 0
                B OBJ 0
                S1 OBJ 0
            SOS
             S1 FIRST
                A 1
             S1 4
                B 1
            ENDATA
            """.trimIndent(),
        ).toLinearSourceProblem())

        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.ZERO)))
    }
}
