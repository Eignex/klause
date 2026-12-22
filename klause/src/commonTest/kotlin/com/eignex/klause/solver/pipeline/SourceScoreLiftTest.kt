package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.Move
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.BatchObjective
import com.eignex.klause.solver.objective.BoundedObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.ObjectiveBox
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class SourceScoreLiftTest {
    // Search decides z in [0, 3] alone: y = 5 - 2z, then x = y + 1 and b = (x >= 4), over declarations of [0, 6].
    private val source = Problem(1, 3, Array(3) { IntDomain(0, 6) }, emptyArray())
    private val chained = mapping(
        RebuildStep.AffineValue(1, 5, intArrayOf(2), longArrayOf(-2), 1),
        RebuildStep.AffineValue(0, 1, intArrayOf(1), longArrayOf(1), 1),
        RebuildStep.ComparisonValue(0, 0, LinearOp.GE, 4),
    )

    @Test
    fun `a score should read rebuilt columns of the source`() {
        val scorer = sourceScorer({ it.intValue(0) * 10.0 + it.intValue(1) }, source.semantics, chained, null)

        assertEquals(43.0, scorer.evaluate(reduced(1)))
    }

    @Test
    fun `a point rebuilt outside its declaration should rank last without reaching the score`() {
        var asked = 0
        val scorer = sourceScorer({
            asked++
            0.0
        }, source.semantics, chained, null)

        assertEquals(Double.POSITIVE_INFINITY, scorer.guideScore(reduced(3)))
        assertEquals(0, asked)
    }

    @Test
    fun `an uneven division should rank last`() {
        val halved = mapping(RebuildStep.AffineValue(0, 1, intArrayOf(2), longArrayOf(1), 2))

        val scorer = sourceScorer({ 0.0 }, source.semantics, halved, null)

        assertEquals(Double.POSITIVE_INFINITY, scorer.guideScore(reduced(2)))
    }

    @Test
    fun `a batch should keep each score at the index of its sample`() {
        val batched = object : BatchObjective {
            override val batchLimit = 8
            override fun evaluate(sample: Sample): Double = sample.intValue(1).toDouble()
            override fun evaluateBatch(samples: List<Sample>, scores: DoubleArray) {
                for (i in samples.indices) scores[i] = evaluate(samples[i])
            }
        }

        val scores = sourceScorer(batched, source.semantics, chained, null)
            .guideScores(listOf(reduced(3), reduced(1), reduced(2)))

        assertContentEquals(doubleArrayOf(Double.POSITIVE_INFINITY, 3.0, 1.0), scores)
    }

    @Test
    fun `move changes should be read only while columns keep their ids`() {
        val incremental = object : IncrementalObjective {
            override fun evaluate(sample: Sample): Double = 0.0
            override fun deltaIfApplied(assignment: Assignment, move: Move): Double = 0.0
        }

        assertNull(sourceScorer(incremental, source.semantics, chained, null).incremental)
        assertNotNull(sourceScorer(incremental, source.semantics, mapping(), null).incremental)
    }

    @Test
    fun `support should name the columns search decides`() {
        val scoped = object : ScopedObjective {
            override val support = ObjectiveSupport(bools = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = 0.0
        }

        val support = assertNotNull(sourceScorer(scoped, source.semantics, chained, null).support)

        assertContentEquals(intArrayOf(2), support.ints)
        assertEquals(0, support.bools.size)
    }

    @Test
    fun `a box should bound rebuilt columns from the columns search decides`() {
        assertEquals(listOf(4L, 6L), chained.rangeOf(0, 0L..1L))
        assertEquals(true, chained.truthOf(0L..1L))
        assertNull(chained.truthOf(0L..2L))
    }

    @Test
    fun `a box should stay within the source declaration`() {
        assertEquals(listOf(0L, 6L), chained.rangeOf(0, 0L..3L))
    }

    @Test
    fun `a column two steps write should keep its declared range`() {
        val shared = mapping(
            RebuildStep.IntegerFromLiteral(0, Lit.make(0, true)),
            RebuildStep.AffineValue(0, 1, intArrayOf(2), longArrayOf(1), 1),
        )

        assertEquals(listOf(0L, 6L), shared.rangeOf(0, 1L..1L))
    }

    @Test
    fun `a score should read samples in the frame of its caller`() {
        val frame = Any()
        var seen: Any? = null

        sourceScorer({
            seen = it.coordinateFrame
            0.0
        }, source.semantics, null, frame).evaluate(reduced(1))

        assertSame(frame, seen)
    }

    private fun reduced(z: Long) = Sample(booleanArrayOf(false), longArrayOf(0, 0, z))

    private fun mapping(vararg steps: RebuildStep) = SourceMapping(
        source, source.withFactors(emptyArray()), TransformationGuarantees.COVERING, SourceRebuilds(steps.toList()),
    )

    private fun SourceMapping.rangeOf(variable: Int, z: LongRange): List<Long> {
        lateinit var range: List<Long>
        bounded { range = listOf(it.intLowerBound(variable), it.intUpperBound(variable)) }.lowerBoundOver(z)
        return range
    }

    private fun SourceMapping.truthOf(z: LongRange): Boolean? {
        var truth: Boolean? = null
        bounded { truth = it.boolValue(0) }.lowerBoundOver(z)
        return truth
    }

    private fun SourceMapping.bounded(read: (ObjectiveBox) -> Unit) = sourceScorer(object : BoundedObjective {
        override fun evaluate(sample: Sample): Double = 0.0
        override fun lowerBound(box: ObjectiveBox): Double {
            read(box)
            return 0.0
        }
    }, source.semantics, this, null)

    private fun ObjectiveScorer.lowerBoundOver(z: LongRange): Double =
        lowerBound(object : ObjectiveBox {
            override fun boolValue(variable: Int): Boolean? = null
            override fun intLowerBound(variable: Int): Long = z.first
            override fun intUpperBound(variable: Int): Long = z.last
            override fun realLowerBound(variable: Int): Double = Double.NEGATIVE_INFINITY
            override fun realUpperBound(variable: Int): Double = Double.POSITIVE_INFINITY
        })
}
