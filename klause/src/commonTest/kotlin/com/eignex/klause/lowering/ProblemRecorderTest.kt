package com.eignex.klause.lowering

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ProblemRecorderTest {
    @Test
    fun `a fixed literal should leave the clauses that follow`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        val c = recorder.allocate()

        recorder.add(intArrayOf(a))
        recorder.add(intArrayOf(a xor 1, b, c))

        assertContentEquals(intArrayOf(b, c), assertIs<Clause>(recorder.factors().last()).literals)
    }

    @Test
    fun `a clause reduced to one literal should fix it`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val one = recorder.allocate()
        val a = recorder.allocate()

        recorder.add(intArrayOf(one))
        recorder.add(intArrayOf(one xor 1, a xor 1))

        assertEquals(one xor 1, recorder.resolve(a, one))
    }

    @Test
    fun `a clause of a fixed literal should not be recorded`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        recorder.add(intArrayOf(a))

        assertTrue(recorder.add(intArrayOf(a, b)))

        assertEquals(1, recorder.factors().size)
    }

    @Test
    fun `a clause whose literals are all fixed the other way should be refuted`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        recorder.add(intArrayOf(a))
        recorder.add(intArrayOf(b xor 1))

        assertFalse(recorder.add(intArrayOf(a xor 1, b)))
    }
}
