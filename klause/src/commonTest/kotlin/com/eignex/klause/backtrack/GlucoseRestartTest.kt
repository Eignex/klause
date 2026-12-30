package com.eignex.klause.backtrack

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class GlucoseRestartTest {

    @Test
    fun `Glucose restart should be blocked by a trail size spike`() {
        fun restartsAfter(trailSize: Int): Boolean {
            val g = GlucoseRestart(lbdWindow = 4, trailWindow = 4, restartMargin = 0.8, blockingFactor = 1.4)
            repeat(20) { g.recordConflict(lbd = 2, trailSize = 10) }
            g.recordConflict(lbd = 50, trailSize = trailSize)
            return g.shouldRestart(decisionsThisRun = 0L)
        }
        assertTrue(restartsAfter(trailSize = 10))
        assertFalse(restartsAfter(trailSize = 100))
    }
}
