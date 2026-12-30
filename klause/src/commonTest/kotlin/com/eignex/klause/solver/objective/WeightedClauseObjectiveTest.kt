package com.eignex.klause.solver.objective

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class WeightedClauseObjectiveTest {
    private fun emptyProblem(numBoolVars: Int): Problem = Problem(
        numBoolVars = numBoolVars,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = emptyArray(),
    )

    @Test
    fun `source cost evaluation should reject out of range soft literals`() {
        val problem = emptyProblem(numBoolVars = 1)
        val invalidClauses = listOf(
            intArrayOf(Lit.make(1, true)),
            intArrayOf(Lit.make(0, true), Lit.make(1, true)),
            intArrayOf(Lit.NONE),
        )
        val sample = Sample(booleanArrayOf(true), longArrayOf())

        for (clause in invalidClauses) {
            val source = WeightedClauseSource(problem, 1, arrayOf(clause), longArrayOf(1L), fixedCost = 0L)
            assertFailsWith<IllegalArgumentException> { source.evaluateCost(sample) }
        }

        val valid = WeightedClauseSource(
            problem, 1, arrayOf(intArrayOf(Lit.make(0, true))), longArrayOf(1L), fixedCost = 0L,
        )
        assertEquals(BigFraction.ZERO, valid.evaluateCost(sample))
        assertEquals(BigFraction.ONE, valid.evaluateCost(Sample(booleanArrayOf(false), longArrayOf())))
    }

    @Test
    fun `source cost evaluation should reject negative penalties`() {
        val problem = emptyProblem(numBoolVars = 1)
        val clauses = arrayOf(intArrayOf(Lit.make(0, true)))
        val invalid = WeightedClauseSource(problem, 1, clauses, longArrayOf(-1L), fixedCost = 0L)

        assertFailsWith<IllegalArgumentException> {
            invalid.evaluateCost(Sample(booleanArrayOf(false), longArrayOf()))
        }
        assertFailsWith<IllegalArgumentException> {
            invalid.evaluateCost(Sample(booleanArrayOf(true), longArrayOf()))
        }

        val valid = WeightedClauseSource(problem, 1, clauses, longArrayOf(1L), fixedCost = 0L)
        assertEquals(BigFraction.ONE, valid.evaluateCost(Sample(booleanArrayOf(false), longArrayOf())))
    }

    @Test
    fun `weighted clause source should reject a negative fixed cost`() {
        val problem = emptyProblem(numBoolVars = 1)

        assertFailsWith<IllegalArgumentException> {
            WeightedClauseSource(problem, 1, emptyArray(), longArrayOf(), fixedCost = -1L)
        }

        val valid = WeightedClauseSource(problem, 1, emptyArray(), longArrayOf(), fixedCost = 0L)
        assertEquals(BigFraction.ZERO, valid.evaluateCost(Sample(booleanArrayOf(false), longArrayOf())))
    }

    @Test
    fun `source cost evaluation should reject samples with mismatched Boolean widths`() {
        val settings = KlauseConfig.current.problemSettings()
        val denseReady = assertIs<DeferredSourceOutcome.Ready>(Dimacs.parseWcnf("1 1 0\n1 2 0\n").prepare(settings))
        val dense = assertNotNull(denseReady.attachment.weightedClauses)

        assertFailsWith<IllegalArgumentException> {
            dense.evaluateCost(Sample(booleanArrayOf(false), longArrayOf()))
        }
        assertEquals(
            BigFraction.of(2L, 1L),
            dense.evaluateCost(Sample(booleanArrayOf(false, false), longArrayOf())),
        )

        val sparseReady = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf("p wcnf 3 1 10\n1 3 0\n").prepare(settings),
        )
        val sparse = assertNotNull(sparseReady.attachment.weightedClauses)

        assertFailsWith<IllegalArgumentException> {
            sparse.evaluateCost(Sample(booleanArrayOf(false, false), longArrayOf()))
        }
        assertEquals(
            BigFraction.ONE,
            sparse.evaluateCost(Sample(booleanArrayOf(true, false, false), longArrayOf())),
        )
        assertEquals(
            BigFraction.ZERO,
            sparse.evaluateCost(Sample(booleanArrayOf(false, false, true), longArrayOf())),
        )
    }
}
