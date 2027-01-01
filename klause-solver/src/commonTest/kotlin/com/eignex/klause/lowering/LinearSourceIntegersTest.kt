package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LinearSourceIntegersTest {
    @Test
    fun `chained affine definitions should derive integer bounds independently of row order`() {
        val source = LinearSourceProblem(
            listOf(
                sourceVariable("x", true, 0L, 1L), LinearSourceVariable("y", false), LinearSourceVariable("z", false),
            ),
            listOf(
                sourceRow(2 to 1L, 1 to -2L, lower = 1L, upper = 1L),
                sourceRow(1 to 1L, 0 to -3L, lower = 2L, upper = 2L),
            ),
        )

        val bounds = assertNotNull(source.integralRealBounds(ExecutionControl.Never))

        assertEquals(BigFraction.ofLong(2) to BigFraction.ofLong(5), bounds[1])
        assertEquals(BigFraction.ofLong(5) to BigFraction.ofLong(11), bounds[2])
    }

    @Test
    fun `a fractional affine definition should retain its continuous column`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", true, 0L, 1L), LinearSourceVariable("z", false)),
            listOf(sourceRow(1 to 2L, 0 to -1L, lower = 0L, upper = 0L)),
        )

        val bounds = assertNotNull(source.integralRealBounds(ExecutionControl.Never))

        assertNull(bounds[1])
    }

    @Test
    fun `a guarded affine definition should retain its continuous column`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", true, 0L, 1L),
                LinearSourceVariable("z", false)),
            listOf(LinearSourceRow(sourceTerms(1 to 1L, 0 to -3L),
                SemanticRational.ofLong(2), SemanticRational.ofLong(2), LinearSourceIndicator(0, true))),
        )

        val bounds = assertNotNull(source.integralRealBounds(ExecutionControl.Never))

        assertNull(bounds[1])
    }

    @Test
    fun `an affine range outside signed word storage should retain its continuous column`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ofLong(Long.MAX_VALUE)),
                LinearSourceVariable("z", false)),
            listOf(sourceRow(1 to 1L, 0 to -2L, lower = 0L, upper = 0L)),
        )

        val bounds = assertNotNull(source.integralRealBounds(ExecutionControl.Never))

        assertNull(bounds[1])
    }

    @Test
    fun `integral affine bounds should retain integers beyond binary64 precision`() {
        val wide = SemanticRational.of(bigIntOf(10_000_000_000_000_001L), BIG_ONE)
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", true, 0L, 1L), LinearSourceVariable("z", false)),
            listOf(LinearSourceRow(sourceTerms(1 to 1L, 0 to -3L), wide, wide)),
        )

        val bounds = assertNotNull(source.integralRealBounds(ExecutionControl.Never))

        assertEquals(BigFraction.ofLong(10_000_000_000_000_001L) to BigFraction.ofLong(10_000_000_000_000_004L),
            bounds[1])
    }
}
