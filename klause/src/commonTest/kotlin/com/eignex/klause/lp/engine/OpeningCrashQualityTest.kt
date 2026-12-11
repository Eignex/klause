package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class OpeningCrashQualityTest {
    @Test
    fun `a coupled opening should prefer the basis whose structural values fit their bounds`() {
        val builder = LpBuilder()
        val narrow = builder.addVar(0L, 1L)
        val wide = builder.addVar(0L, 10L)
        builder.addRow(intArrayOf(narrow, wide), longArrayOf(1L, 1L), Relation.GE, 6L)
        builder.addRow(intArrayOf(wide), longArrayOf(1L), Relation.GE, 2L)
        val model = builder.build(Sense.MINIMIZE)
        val view = LpScalingView.create(model, LpScalingOptions(enabled = false))
        val status = arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.BASIC)
        val violated = booleanArrayOf(true, true)
        val original = triangularCrashBasis(model, violatedRows = violated)
        val alternate = triangularCrashBasis(model, violatedRows = violated, prioritizeViolatedSupport = true)
        val rhs = DoubleArray(view.m, view::rhsD)

        fun quality(attempt: CrashBasisAttempt): OpeningCrashQuality = assertNotNull(
            OpeningCrashQuality.project(
                view, status, rhs, attempt, DoubleArray(view.m), 1e-8, ExecutionControl.Never, { true },
            ) { values, delta, column ->
                view.forEachInColumn(column) { row, value -> values[row] += delta * value }
            },
        )

        assertTrue(quality(alternate).betterThan(quality(original)))
    }
}
