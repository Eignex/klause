package com.eignex.klause.solver.objective

import com.eignex.klause.localsearch.Move
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.util.concurrent.parallelRun
import com.eignex.util.numbers.BigFraction
import java.util.concurrent.CyclicBarrier
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ObjectiveScorerOverlapTest {
    @Test
    fun `lanes sharing an objective should call its methods one at a time`() {
        val objective = OverlapDetector(yields = 50)

        callFromEveryLane(objective)

        assertFalse(objective.overlapped.get())
    }

    @Test
    fun `lanes sharing a concurrent objective should not wait for each other`() {
        val objective = object : OverlapDetector(yields = 1_000_000), ConcurrentObjective {}

        callFromEveryLane(objective)

        assertTrue(objective.overlapped.get())
    }

    // One lane per method, all released together.
    private fun callFromEveryLane(objective: Objective) {
        val scorer = ObjectiveScorer(objective)
        val sample = Sample(BooleanArray(1), LongArray(0))
        val calls = listOf<() -> Unit>(
            { scorer.incumbentScore(sample) },
            { scorer.admits(sample) },
            { scorer.guideScores(listOf(sample)) },
            { checkNotNull(scorer.incremental).deltaIfApplied(Assignment(1, 0), Move.BoolFlip(0)) },
            { scorer.lowerBound(EmptyBox) },
            { scorer.exactLowerBound(EmptyBox) },
        )
        val start = CyclicBarrier(calls.size)
        parallelRun(calls.map { call ->
            {
                start.await()
                repeat(3) { call() }
            }
        })
    }
}

// Every method stays in flight for a bounded number of yields, or until it meets another call.
internal open class OverlapDetector(private val yields: Int) :
    SelectiveObjective, BatchObjective, BoundedObjective, IncrementalObjective, ExactObjective {
    val overlapped = AtomicBoolean(false)
    private val inFlight = AtomicInteger(0)

    override val batchLimit: Int get() = 1

    override fun evaluate(sample: Sample): Double = 0.0.also { linger() }
    override fun evaluateExact(sample: Sample): BigFraction = BigFraction.ZERO.also { linger() }
    override fun exactLowerBound(box: ObjectiveBox): BigFraction = BigFraction.ZERO.also { linger() }
    override fun admits(sample: Sample): Boolean = true.also { linger() }
    override fun evaluateBatch(samples: List<Sample>, scores: DoubleArray) = linger()
    override fun lowerBound(box: ObjectiveBox): Double = 0.0.also { linger() }
    override fun deltaIfApplied(assignment: Assignment, move: Move): Double = 0.0.also { linger() }

    private fun linger() {
        inFlight.incrementAndGet()
        var left = yields
        while (left-- > 0 && !overlapped.get()) {
            if (inFlight.get() > 1) overlapped.set(true) else Thread.yield()
        }
        inFlight.decrementAndGet()
    }
}

private object EmptyBox : ObjectiveBox {
    override fun boolValue(variable: Int): Boolean? = null
    override fun intLowerBound(variable: Int): Long = 0L
    override fun intUpperBound(variable: Int): Long = 0L
    override fun realLowerBound(variable: Int): Double = 0.0
    override fun realUpperBound(variable: Int): Double = 0.0
}
