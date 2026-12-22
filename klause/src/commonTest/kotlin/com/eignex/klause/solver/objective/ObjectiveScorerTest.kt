package com.eignex.klause.solver.objective

import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.Sample
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ObjectiveScorerTest {
    private val point = Sample(BooleanArray(0), longArrayOf(3))

    @Test
    fun `a plain score should be given no capability it lacks`() {
        val scorer = ObjectiveScorer(Objective { 0.0 })

        assertNull(scorer.incremental)
        assertNull(scorer.support)
        assertFalse(scorer.selects)
        assertFalse(scorer.bounds)
        assertEquals(0, scorer.batchLimit)
    }

    @Test
    fun `an engine given a scorer should share it`() {
        val scorer = ObjectiveScorer(Objective { 0.0 })

        assertSame(scorer, ObjectiveScorer.of(scorer))
    }

    @Test
    fun `exact scores should order points that tie in binary64`() {
        val scorer = ObjectiveScorer(WideScore())

        val better = assertNotNull(scorer.incumbentScore(Sample(BooleanArray(0), longArrayOf(2))))
        val worse = assertNotNull(scorer.incumbentScore(point))

        assertEquals(better.value, worse.value)
        assertTrue(better < worse)
    }

    @Test
    fun `a model with a feasibility tolerance should be scored in binary64`() {
        val objective = object : WideScore() {
            override fun evaluate(sample: Sample): Double = 7.0
        }

        val score = assertNotNull(ObjectiveScorer(objective, numericalSemantics).incumbentScore(point))

        assertEquals(7.0, score.value)
        assertNull(score.exact)
    }

    @Test
    fun `an exact score past the finite doubles should stay reportable`() {
        val objective = WideScore(base = BIG_ONE shl 2_000)

        val score = assertNotNull(ObjectiveScorer(objective).incumbentScore(point))

        assertEquals(Double.MAX_VALUE, score.value)
        assertEquals(objective.evaluateExact(point), score.exact)
    }
}

// Every point ties in binary64 while the tail stays small, so only exact comparison orders them.
internal open class WideScore(
    private val base: BigInt = bigIntOf(1L shl 60),
    private val tail: (Sample) -> Long = { it.intValue(0) },
) : ExactObjective {
    override fun evaluate(sample: Sample): Double = evaluateExact(sample).toDouble()
    override fun evaluateExact(sample: Sample): BigFraction = exact(tail(sample))
    fun exact(tail: Long): BigFraction = BigFraction.of(base + bigIntOf(tail), BIG_ONE)
}

internal val numericalSemantics = SourceSemantics(
    SourceFormat.IR,
    floats = FloatSemantics.Continuous,
    feasibilityTolerance = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(1_000_000))),
).resolve()
