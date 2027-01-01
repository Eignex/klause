package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class MpsLinearSourceCaptureTest {
    @Test
    fun `exact MPS parsing should admit large decimal scales and fund expansion during preparation`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val valid = Mps.parse(
            """
            ROWS
             E R
            COLUMNS
             X R 1e-100001
            RHS
             RHS R 1e-100001
            ENDATA
            """.trimIndent(),
            exact,
        )
        val source = assertNotNull(valid.toLinearSourceProblem())
        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE)))
        assertNull(source.checkMpsWitness(listOf(BigFraction.ZERO)))

        val huge = Mps.parse(
            """
            ROWS
             G R
            COLUMNS
             X R 1e-5000000
             X R 1e-5000000
            RHS
             RHS R 1e-5000000
            RANGES
             RNG R 1e-5000000
            ENDATA
            """.trimIndent(),
            exact,
        )
        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })
        assertNull(huge.captureLinearSource(huge.semantics, tight))
    }

    @Test
    fun `numerical MPS coefficient policy should match exact rational thresholds at binary64 boundaries`() {
        val smallDrop = 1e-16
        val smallKeep = smallDrop.nextUp()
        val largeReject = 1e100
        val largeKeep = largeReject.nextDown()

        val kept = MpsModel(
            "bounds", ObjectiveSense.MINIMIZE,
            MpsObjective("COST", intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), 0.0),
            listOf(MpsVar("X", false, 0.0, null), MpsVar("Y", false, 0.0, null), MpsVar("Z", false, 0.0, null)),
            listOf(MpsConstraint("R", intArrayOf(0, 1, 2), doubleArrayOf(smallDrop, smallKeep, largeKeep), null, 1.0)),
        )
        val captured = assertNotNull(kept.captureLinearSource(kept.semantics, ExecutionControl.Never))
        assertEquals(1L, captured.droppedCoefficients)
        assertEquals(listOf(1, 2), captured.source.rows.single().terms.map { it.column })

        val rejected = MpsModel(
            "reject", ObjectiveSense.MINIMIZE,
            MpsObjective("COST", intArrayOf(0), doubleArrayOf(1.0), 0.0),
            listOf(MpsVar("X", false, 0.0, null)),
            listOf(MpsConstraint("R", intArrayOf(0), doubleArrayOf(largeReject), null, 1.0)),
        )
        assertFailsWith<MpsLoweringException> { rejected.toLinearSourceProblem() }
    }
}
