package com.eignex.klause.util.rows

import kotlin.test.Test
import kotlin.test.assertEquals

class LinearRowActivityTest {
    @Test
    fun `signed row terms should select the corresponding endpoint for each extremum`() {
        val coefficients = longArrayOf(-2L, 0L, 3L)
        val lower = mapOf(0 to 1L, 2 to 2L)
        val upper = mapOf(0 to 4L, 2 to 9L)

        val extremes = listOf(false, true).map { maximum ->
            linearRowActivity(
                coefficients.size, 10L, maximum, coefficients::get,
                bound = { index, takeUpper -> (if (takeUpper) upper else lower).getValue(index) },
            ) { total, coefficient, endpoint -> total + coefficient * endpoint }
        }

        assertEquals(listOf(8L, 35L), extremes)
    }
}
