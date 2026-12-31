package com.eignex.klause.bench.lab

import kotlin.test.Test
import kotlin.test.assertFailsWith

class LabTuningTest {
    @Test
    fun `lab settings should reject unknown or out of range tune overrides at plan time`() {
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("tune.bnb.not-a-key" to "1"))
        }
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("tune.bnb.root-cut-slice-fraction" to "0.0"))
        }
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("tune.unknown.key" to "1"))
        }
    }
}
