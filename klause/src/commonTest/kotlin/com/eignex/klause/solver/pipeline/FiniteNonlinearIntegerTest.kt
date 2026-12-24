package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.solver.pipeline.integer.FiniteNonlinearIntegerWork
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class FiniteNonlinearIntegerTest {
    @Test
    fun `a caller candidate limit should fund one pass over new candidates`() {
        val work = FiniteNonlinearIntegerWork(1000L, nodeBudget = null)

        assertEquals(1000L, work.leafCandidates)
    }

    @Test
    fun `a leaf that used its share should be continued even when a candidate was declined`() {
        val work = FiniteNonlinearIntegerWork(Long.MAX_VALUE, nodeBudget = null)
        val share = work.leafCandidates

        work.undecided(share, PolynomialResource.DENSE_COEFFICIENTS)

        assertTrue(work.deepen())
        assertTrue(work.leafCandidates > share)
    }

    @Test
    fun `a leaf that ended before its share should not be repeated`() {
        val work = FiniteNonlinearIntegerWork(Long.MAX_VALUE, nodeBudget = null)

        work.undecided(work.leafCandidates - 1, resource = null)

        assertFalse(work.deepen())
    }
}
