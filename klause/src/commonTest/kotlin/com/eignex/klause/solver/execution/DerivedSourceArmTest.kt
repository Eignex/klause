package com.eignex.klause.solver.execution

import com.eignex.klause.formats.smtlib.admitAssertions
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame

class DerivedSourceArmTest {
    @Test
    fun `a point should reach the completion in the columns the derived problem still holds`() {
        val completion = RecordingCompletion()

        script.decideIn(SourcePlaces(IntArray(0), intArrayOf(-1, 0), IntArray(0)), completion)

        assertEquals(mapOf(0 to bigIntOf(9)), completion.asked?.ints)
    }

    @Test
    fun `a point should be withheld when preparation does not tell what became of the columns`() {
        val completion = RecordingCompletion()

        val result = script.decideIn(null, completion)

        assertIs<SolveResult.Unknown>(result)
        assertNull(completion.asked)
    }

    @Test
    fun `a stopped completion should be asked about the same point again`() {
        val completion = RecordingCompletion(SourceCompletion.Stopped)
        val places = SourcePlaces(IntArray(0), intArrayOf(0, 1), IntArray(0))

        DerivedSourceArm(script, null) { places }.open(TheoryParams(), completion).use {
            repeat(2) { _ -> assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)) }
        }

        assertSame(completion.points.first(), completion.points.last())
        assertEquals(2, completion.points.size)
    }

    private val script = admitAssertions("(= x 7)", "(= y 9)", ints = "x y").source.solveArms.first()

    private fun SourceSolveArm.decideIn(
        places: SourcePlaces?,
        completion: SourcePointCompletion,
    ): SolveResult? = DerivedSourceArm(this, null) { places }
        .open(TheoryParams(), completion).use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }

    private class RecordingCompletion(
        private val outcome: SourceCompletion = SourceCompletion.Withheld,
    ) : SourcePointCompletion {
        val points = ArrayList<SourcePoint>()
        val asked: SourcePoint? get() = points.lastOrNull()
        override val work: Long get() = 0L
        override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion {
            points += point
            return outcome
        }
        override fun close() = Unit
    }
}
