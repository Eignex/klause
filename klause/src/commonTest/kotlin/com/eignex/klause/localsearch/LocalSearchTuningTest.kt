package com.eignex.klause.localsearch

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.propagation.bake
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LocalSearchTuningTest {
    @Test
    fun `schedule window should saturate when window exceeds remaining long range`() {
        val wide = IntDomain(10L, 1L shl 32)
        assertEquals(wide, scheduleWindow(wide, Long.MAX_VALUE))
    }

    @Test
    fun `objective seed should terminate without overflow at large max step`() {
        val wideProblem = intProblem(arrayOf(IntDomain(0L, 1L shl 32))).bake()
        val wideState = LocalSearchState(
            wideProblem,
            Random(0),
            LocalSearchTuning.DEFAULT.copy(objectiveSeedMaxStep = 1 shl 30),
        )
        wideState.assignment.setInt(0, 1L shl 31)
        wideState.initializeFactors()
        wideState.shaping.objective = FunctionalObjective(
            objectiveVar = 0,
            minimize = true,
            leafVars = intArrayOf(0),
        )
        val wideSink = MoveSink()
        ObjectiveSeed().generate(wideState, wideSink)
        assertTrue(wideSink.size > 0)
    }
}
