package com.eignex.klause.solver

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.SolverParams
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.lifetimeCancellation
import com.eignex.klause.util.workScheduled
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SolverCancellationTest {
    @Test
    fun `work scheduling should survive dynamic scoped and composite cancellation`() {
        val diagnostic = object : ExecutionControl() {
            override val workScheduled = true
            override fun isCancelled() = false
        }
        val adapted = cancelledWhen(diagnostic::deadline, diagnostic::workScheduled) { diagnostic() }
        val params = BacktrackParams(randomSeed = 0L).withLifetimeCancellation(adapted)
            .withCancellation(ExecutionControl.Never or diagnostic)

        assertTrue(params.cancellation.workScheduled())
        assertTrue(params.cancellation.lifetimeCancellation().workScheduled())
        assertFalse(params.cancellation())
    }

    @Test
    fun `withCancellation should not replace a lifetime cancellation`() {
        for (params in listOf<SolverParams>(BacktrackParams(randomSeed = 0L), LocalSearchParams(randomSeed = 0L))) {
            val bound = params.withLifetimeCancellation(ExecutionControl { true })
                .withCancellation(ExecutionControl.Never)
            val token = when (bound) {
                is BacktrackParams -> bound.cancellation
                is LocalSearchParams -> bound.cancellation
                else -> error("unsupported parameters")
            }

            assertTrue(token())
            assertTrue(token.lifetimeCancellation()())
        }
    }

    @Test
    fun `constructor cancellation should not be a lifetime cancellation`() {
        val token = BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { true }).cancellation

        assertTrue(token())
        assertFalse(token.lifetimeCancellation()())
    }
}
