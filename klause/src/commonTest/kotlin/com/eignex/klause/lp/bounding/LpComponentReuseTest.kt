package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.LpComponentShape
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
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

    @Test
    fun `owner setup must fit a quarter of the total lp funding`() {
        assertTrue(componentReuseFundingAvailable(null))
        assertTrue(componentReuseFundingAvailable(64_000_000L))
        assertFalse(componentReuseFundingAvailable(63_999_999L))
        assertFalse(componentReuseFundingAvailable(0L))
        assertFalse(componentReuseFundingAvailable(null, deadlineBounded = true))
        assertTrue(componentReuseFundingAvailable(null, 64_000_000L, deadlineBounded = true))
        assertFalse(componentReuseFundingAvailable(Long.MAX_VALUE, 63_999_999L, deadlineBounded = true))
    }

    @Test
    fun `numerical reuse is enabled independently of root component guidance`() {
        assertTrue(LpPlan().componentReuse)
        assertEquals(false, LpPlan().componentOwnership)
    }

    @Test
    fun `owner preparation stays bounded by the cumulative lp grant`() {
        assertEquals(16_000_000L, componentReusePreparationWork(null))
        assertEquals(16_000_000L, componentReusePreparationWork(100_000_000L))
        assertEquals(7L, componentReusePreparationWork(7L))
        assertEquals(1L, componentReusePreparationWork(0L))
    }

    @Test
    fun `inspection declines small or oversized owners before partition allocation`() {
        assertEquals("SMALL_MODEL", componentReuseInspection(8, 8, 16))
        assertEquals("STORAGE", componentReuseInspection(10_000, 10_000, 200_000))
        assertNull(componentReuseInspection(32, 128, 256))
    }

    @Test
    fun `admission declines shapes whose retained cost cannot repay splitting`() {
        for ((shape, expected) in listOf(
            LpComponentShape(2, 4096, 2048, 4096) to "ADMITTED",
            LpComponentShape(1, 4096, 2048, 4096) to "COMPONENT_COUNT",
            LpComponentShape(1025, 4096, 2048, 4096) to "COMPONENT_COUNT",
            LpComponentShape(2, 4095, 2048, 4096) to "SMALL_MODEL",
            LpComponentShape(2, 4096, 2048, 16L * 1024 * 1024 + 1L) to "STORAGE",
            LpComponentShape(2, 4096, 3073, 4096) to "DOMINANT_COMPONENT",
        )) {
            assertEquals(expected, componentReuseAdmission(shape))
        }
    }

    @Test
    fun `numerical reuse does not request an lp technique`() {
        for (enabled in listOf(false, true)) {
            assertTrue(LpPlan(componentReuse = enabled).hasDefaultNumericalSettings())
        }
    }
}
