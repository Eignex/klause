package com.eignex.klause.lp.bounding

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpComponentReuseTest {
    @Test
    fun `component guidance stays withheld when early refutations dominate optimal points`() {
        val evidence = LpComponentGuidanceEvidence()
        repeat(9) { evidence.recordRefutation(false) }
        evidence.permitsPoint(false, true) { _, _, _ -> }

        assertFalse(evidence.permitsPoint(true, true) { _, _, _ -> })
    }

    @Test
    fun `component guidance accepts a close lead in early refutations`() {
        val evidence = LpComponentGuidanceEvidence()
        repeat(12) { evidence.permitsPoint(false, true) { _, _, _ -> } }
        repeat(15) { evidence.recordRefutation(false) }

        assertTrue(evidence.permitsPoint(true, true) { _, _, _ -> })
    }

    @Test
    fun `resetting the search scope clears the guidance decision`() {
        val evidence = LpComponentGuidanceEvidence()
        evidence.permitsPoint(false, true) { _, _, _ -> }
        assertTrue(evidence.permitsPoint(true, true) { _, _, _ -> })

        evidence.reset()

        assertFalse(evidence.permitsPoint(true, true) { _, _, _ -> })
    }
}
