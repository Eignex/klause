package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class GenerationMarksTest {

    @Test
    fun `clear should discard previous marks without affecting later additions`() {
        val marks = GenerationMarks(4)
        assertTrue(marks.add(1))
        assertFalse(marks.add(1))
        assertTrue(1 in marks)

        marks.clear()

        assertFalse(1 in marks)
        assertTrue(marks.add(1))
        assertTrue(1 in marks)
    }

    @Test
    fun `ensureCapacity should preserve current marks and leave grown entries unmarked`() {
        val marks = GenerationMarks(2)
        assertTrue(marks.add(1))

        marks.ensureCapacity(6)

        assertTrue(1 in marks)
        assertFalse(0 in marks)
        assertFalse(5 in marks)
        assertTrue(marks.add(5))
        assertTrue(5 in marks)
    }

    @Test
    fun `clear should wipe stale marks when generation wraps at Int MAX_VALUE`() {
        val marks = GenerationMarks(4)
        assertTrue(marks.add(1))
        marks.generation = Int.MAX_VALUE
        assertFalse(1 in marks)
        assertTrue(marks.add(2))

        marks.clear()

        assertFalse(0 in marks)
        assertFalse(1 in marks)
        assertFalse(2 in marks)
        assertTrue(marks.add(1))
        assertFalse(marks.add(1))
    }
}
