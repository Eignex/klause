package com.eignex.klause.portfolio

import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodRepair
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NeighborhoodAlnsWorkerTest {
    private fun refutingWorker(onCheck: () -> Unit = {}) = neighborhoodAlnsWorker(
        label = "alns/exact-neighborhood",
        armId = 0,
        family = ArmFamily.Lns,
        objective = null,
        lifetime = ExecutionControl.Never,
        exhausted = { false },
    ) {
        var nativeWork = 0L
        NeighborhoodAlns(
            boolCount = 0,
            centers = listOf(BigFraction.ZERO),
            repair = NeighborhoodRepair { _, _ ->
                onCheck()
                nativeWork += 10
                NeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            nativeWork = { nativeWork },
        )
    }

    @Test
    fun `satisfaction handle should charge search work as instructions`() {
        val handle = assertIs<InstructionSlicedSolve>(refutingWorker().newResumableSolve())

        handle.use {
            it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 10L))

            assertEquals(it.work, it.chargedInstructions)
            assertTrue(it.chargedInstructions > 1L)
        }
    }

    @Test
    fun `portfolio satisfaction run should budget exact neighborhood work in search units`() {
        var checks = 0
        val worker = refutingWorker { checks++ }

        val result = Portfolio.thompson(
            listOf(worker),
            baseSliceWork = 10L,
            maxSliceWork = 10L,
            diagnostics = PortfolioDiagnostics(workLimit = 25L),
        ).use { it.solve() }

        assertIs<SolveResult.Unknown>(result)
        assertTrue(checks <= 4, "expected bounded checks within work limit, got $checks")
    }
}
