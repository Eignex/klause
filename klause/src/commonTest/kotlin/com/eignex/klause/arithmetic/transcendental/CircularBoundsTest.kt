package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.util.CircularFunction
import kotlin.math.atan
import kotlin.math.tan
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CircularBoundsTest {
    @Test
    fun `a cosine box should include its interior minimum`() {
        val image = assertNotNull(circularImage(CircularFunction.COS, 2.8, 3.4) {})

        assertEquals(-1.0, image.lo)
    }

    @Test
    fun `a sine box should include a maximum beyond the first period`() {
        val image = assertNotNull(circularImage(CircularFunction.SIN, 6.0, 8.0) {})

        assertEquals(1.0, image.hi)
    }

    @Test
    fun `a tangent box should leave the image open across a pole`() {
        val image = circularImage(CircularFunction.TAN, 1.5, 1.7) {}

        assertNull(image)
    }

    @Test
    fun `a tangent box should enclose values on a negative branch`() {
        val image = assertNotNull(circularImage(CircularFunction.TAN, 2.0, 2.5) {})

        assertTrue(tan(2.0) in image && tan(2.5) in image && image.hi < 0.0, image.toString())
    }

    @Test
    fun `an inverse cosine image should include the closed upper argument endpoint`() {
        val image = assertNotNull(circularImage(CircularFunction.ACOS, 1.0, 1.0) {})

        assertTrue(image.isSingleton && image.lo == 0.0, image.toString())
    }

    @Test
    fun `an inverse tangent image should enclose an argument outside the unit interval`() {
        val image = assertNotNull(circularImage(CircularFunction.ATAN, 2.0, 2.0) {})

        assertTrue(atan(2.0) in image && image.width < 1e-10, image.toString())
    }
}
