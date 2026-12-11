package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.lp.LpUpwardPriceCensus.Band
import com.eignex.klause.backtrack.lp.LpUpwardPriceCensus.Price
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpUpwardPriceCensusTest {
    @Test
    fun `a restored numerical box supplies no second price`() {
        val band = Band(Price(0, 1, 23, 4.0))

        assertFalse(band.record(Price(0, 2, 23, 5.0)))
        assertNull(band.projected(0, 3, 0.75))
    }

    @Test
    fun `a stable upward band projects the current distance`() {
        val band = Band(Price(0, 1, 23, 4.0))
        assertTrue(band.record(Price(0, 2, 25, 6.0)))

        val projection = assertNotNull(band.projected(0, 3, 0.75))

        assertEquals(3.0, projection.start)
        assertEquals(4.5, projection.endInclusive)
    }
}
