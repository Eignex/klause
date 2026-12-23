package com.eignex.klause.solver.objective

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertSame

class ObjectiveScorerTest {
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
}
