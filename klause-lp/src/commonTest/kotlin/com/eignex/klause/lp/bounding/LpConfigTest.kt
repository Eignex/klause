package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.relaxation.LpSourcePreparation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpConfigTest {
    @Test
    fun `an explicit preparation ceiling should override the arm policy`() {
        val arm = LpConfig(sourcePreparation = LpSourcePreparation.INDEX)
        val ceiling = LpConfig(sourcePreparation = LpSourcePreparation.DISABLED)

        assertEquals(LpSourcePreparation.DISABLED, arm.cappedUnder(ceiling).sourcePreparation)
    }

    @Test
    fun `all enables every technique and removed sparse tokens are rejected`() {
        val all = LpConfig.parse("all")
        assertTrue(LpTechnique.entries.all { all.resolved(it) })
        assertFailsWith<IllegalStateException> { LpConfig.parse("default,+sparse-trial") }
        assertFailsWith<IllegalStateException> { LpConfig.parse("default,+automatic-sparse") }
    }

    @Test
    fun `parse of a technique list should force only those on`() {
        val cfg = LpConfig.parse("cuts,cumulative-flow")
        assertTrue(cfg.resolved(LpTechnique.CUTS))
        assertTrue(cfg.resolved(LpTechnique.CUMULATIVE_FLOW))
        assertFalse(cfg.resolved(LpTechnique.BOUNDING))
        assertFalse(cfg.resolved(LpTechnique.ENERGETIC))
    }

    @Test
    fun `parse of emphasis plus deltas should toggle individual techniques`() {
        val minusCuts = LpConfig.parse("aggressive,-cuts")
        assertEquals(LpEmphasis.AGGRESSIVE, minusCuts.emphasis)
        assertFalse(minusCuts.resolved(LpTechnique.CUTS))
        assertTrue(minusCuts.resolved(LpTechnique.BOUNDING))
        val justFlow = LpConfig.parse("off,+cumulative-flow")
        assertEquals(LpEmphasis.OFF, justFlow.emphasis)
        assertTrue(justFlow.resolved(LpTechnique.CUMULATIVE_FLOW))
        assertFalse(justFlow.resolved(LpTechnique.BOUNDING))
        assertFailsWith<IllegalStateException> { LpConfig.parse("aggressive,cuts") }
        assertFailsWith<IllegalStateException> { LpConfig.parse("default,+nonsense") }
    }

    @Test
    fun `cappedUnder should lower the emphasis and apply the ceiling overrides`() {
        val arm = LpConfig(LpEmphasis.AGGRESSIVE)
        assertEquals(LpEmphasis.DEFAULT, arm.cappedUnder(LpConfig(LpEmphasis.DEFAULT)).emphasis)
        assertEquals(LpEmphasis.AGGRESSIVE, arm.cappedUnder(LpConfig(LpEmphasis.AGGRESSIVE)).emphasis)
        val capped = arm.cappedUnder(LpConfig.parse("aggressive,-cuts"))
        assertFalse(capped.resolved(LpTechnique.CUTS))
        assertTrue(capped.resolved(LpTechnique.BOUNDING))
    }
}
