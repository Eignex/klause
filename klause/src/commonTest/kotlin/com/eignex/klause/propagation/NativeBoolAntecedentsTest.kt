package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class NativeBoolAntecedentsTest {
    @Test
    fun `clearing the first sole page reason preserves a later reason`() {
        val antecedents = NativeBoolAntecedents(250)
        val remaining = intArrayOf(3)
        antecedents[2] = intArrayOf(1)
        antecedents[249] = remaining

        antecedents[2] = null

        assertSame(remaining, antecedents[249])
    }

    @Test
    fun `clearing the last sole page reason releases its reference capacity`() {
        val antecedents = NativeBoolAntecedents(250)
        antecedents[2] = intArrayOf(1)
        antecedents[249] = intArrayOf(3)
        antecedents[2] = null
        val occupiedSlots = referenceCapacity(antecedents)

        antecedents[249] = null

        assertEquals(250L, occupiedSlots - referenceCapacity(antecedents))
    }

    private fun referenceCapacity(antecedents: NativeBoolAntecedents): Long {
        val sample = SharingMemoryObservation(1024L, 128, { false }, {})
        val measurement = sample.snapshot { antecedents.sharingMemory(sample) }
        return assertNotNull(measurement.completeValues).getValue("ownedReferenceSlots")
    }
}
