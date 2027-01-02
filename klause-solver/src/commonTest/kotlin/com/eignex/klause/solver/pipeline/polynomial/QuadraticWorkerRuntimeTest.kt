package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertSame

class QuadraticWorkerRuntimeTest {
    @Test
    fun `a failed publication callback should be removed before another slice`() {
        val native = QuadraticNativeScope(PolynomialTheoryParams())
        val partial = undecided(native.reason())
        val runtime = minimizing(native) { partial }
        val point = QuadraticIncumbent(Sample(booleanArrayOf(), longArrayOf()),
            AlgebraicArithmetic().rational(BigFraction.ZERO))
        val handle = runtime.completeHandle({ 0L }) { _, _, _ -> runtime.publish(point) }
        val failure = IllegalArgumentException("failed publication")

        val thrown = assertFailsWith<IllegalArgumentException> {
            handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { throw failure }
        }
        runtime.publish(point)
        var published = 0
        handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { published++ }

        assertSame(failure, thrown)
        assertEquals(1, published)
        assertFalse(handle.isDone)
    }

    private fun undecided(reason: TerminationReason) =
        QuadraticOptimizationResult.Unknown(null, reason, ObjectiveSense.MINIMIZE, SolveStats.EMPTY)

    private fun minimizing(
        native: QuadraticNativeScope,
        partial: () -> QuadraticOptimizationResult,
    ) = QuadraticWorkerRuntime(native, ObjectiveSense.MINIMIZE, { SolveStats.EMPTY }, partial) {}
}
