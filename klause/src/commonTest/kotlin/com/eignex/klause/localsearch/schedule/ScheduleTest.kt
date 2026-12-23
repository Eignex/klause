package com.eignex.klause.localsearch.schedule

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class ScheduleTest {

    @Test
    fun `geometric should cool by the rate each step and floor at the minimum`() {
        val s = Geometric(initialTemperature = 100.0, coolingRate = 0.5, minTemperature = 1.0)
        assertEquals(100.0, s.temperature, 1e-9)
        s.step()
        assertEquals(50.0, s.temperature, 1e-9)
        s.step()
        assertEquals(25.0, s.temperature, 1e-9)
        repeat(100) { s.step() }
        assertEquals(1.0, s.temperature, 1e-9)
    }

    @Test
    fun `geometric reset should restore the start temperature`() {
        val s = Geometric(initialTemperature = 100.0, coolingRate = 0.5, minTemperature = 1.0)
        s.step()
        s.reset()
        assertEquals(100.0, s.temperature, 1e-9)
    }

    @Test
    fun `degenerate temperature bounds should be rejected`() {
        assertFailsWith<IllegalArgumentException> { Geometric(initialTemperature = -1.0) }
        assertFailsWith<IllegalArgumentException> { Geometric(initialTemperature = 1.0, minTemperature = 2.0) }
    }
}
