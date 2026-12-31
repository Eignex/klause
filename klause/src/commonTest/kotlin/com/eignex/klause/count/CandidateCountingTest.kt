package com.eignex.klause.count

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.backtrack.LpBacktrackRelaxationProvider
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.coreguided.CoreGuidedSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.theory.completion.LeafRealCompletion
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CandidateCountingTest {
    @Test
    fun `local search exact count should use configured completion on mixed real models`() {
        val model = tripledRealProblem(IntDomain(1, 2)).bake()

        LeafRealCompletion(model, null).use { completion ->
            val count = LocalSearchSolver(model, completion = completion).exactCount().last()

            assertTrue(count.exact)
            assertEquals(1L, count.estimate)
        }
    }

    @Test
    fun `local search approximate count should use configured completion with integer channelling`() {
        val model = tripledRealProblem(IntDomain(1, 2)).bake()

        LeafRealCompletion(model, null).use { completion ->
            val count = LocalSearchSolver(model, completion = completion).approximateCount(
                ApproxCountConfig(samplingSet = intArrayOf(), intSamplingSet = intArrayOf(0), seed = 0L),
            )

            assertTrue(count.exact)
            assertEquals(1L, count.estimate)
        }
    }

    @Test
    fun `local search accurate sampling should return completed real witnesses`() {
        val model = tripledRealProblem(IntDomain(1, 2)).bake()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)

        LeafRealCompletion(model, null).use { completion ->
            val sample = LocalSearchSolver(model, completion = completion)
                .samples(config, LocalSearchParams())
                .first()

            assertEquals(1L, sample.intValue(0))
            assertEquals(1.0 / 3.0, sample.reals[0], 1e-9)
        }
    }

    @Test
    fun `local search open accurate sampling should return completed real witnesses`() {
        val model = tripledRealProblem(IntDomain(1, 2)).bake()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)

        LeafRealCompletion(model, null).use { completion ->
            val sample = LocalSearchSolver(model, completion = completion)
                .openSamples(config, LocalSearchParams())
                .use { it.next() }

            assertEquals(1L, sample.intValue(0))
            assertEquals(1.0 / 3.0, sample.reals[0], 1e-9)
        }
    }

    @Test
    fun `local search session should preserve configured completion for scoped counts`() {
        val model = tripledRealProblem(IntDomain(1, 2), numBoolVars = 2).bake()

        LeafRealCompletion(model, null).use { completion ->
            LocalSearchSolver(model, completion = completion).session().use { session ->
                session.push(Assumptions(bools = mapOf(1 to true)))
                val exact = session.exactCount().last()
                val approx = session.approximateCount(ApproxCountConfig(seed = 0L))
                val combined = session.count(CountConfig(exactBudget = 1, seed = 0L))

                assertTrue(exact.exact)
                assertEquals(1L, exact.estimate)
                assertTrue(approx.exact)
                assertEquals(1L, approx.estimate)
                assertTrue(combined.exact)
                assertEquals(1L, combined.estimate)
            }
        }
    }

    @Test
    fun `local search session should preserve configured completion for scoped accurate sampling`() {
        val model = tripledRealProblem(IntDomain(1, 2), numBoolVars = 2).bake()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)

        LeafRealCompletion(model, null).use { completion ->
            LocalSearchSolver(model, completion = completion).session().use { session ->
                session.push(Assumptions(bools = mapOf(1 to true)))
                val sample = session.samples(config, LocalSearchParams()).first()
                val opened = session.openSamples(config, LocalSearchParams()).use { it.next() }

                assertTrue(sample.boolValue(1))
                assertEquals(1L, sample.intValue(0))
                assertEquals(1.0 / 3.0, sample.reals[0], 1e-9)
                assertTrue(opened.boolValue(1))
                assertEquals(1L, opened.intValue(0))
                assertEquals(1.0 / 3.0, opened.reals[0], 1e-9)
            }
        }
    }

    @Test
    fun `custom candidate completion should count witnesses and retain undecided mass on point refutations`() {
        val model = realProblem(
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val completion = CandidateCompletion { candidate, _ ->
            when (candidate.intValue(0)) {
                0L -> Completion.Witness(candidate.copy(reals = doubleArrayOf(2.5)))
                1L -> Completion.Refuted()
                else -> Completion.Undecided()
            }
        }

        val count = LocalSearchSolver(model, completion = completion).exactCount().last()

        assertEquals(1L, count.lower)
        assertEquals(3L, count.upper)
        assertFalse(count.exact)
    }

    @Test
    fun `point-only candidate completion refutation should not claim zero count on feasible real models`() {
        val model = realProblem(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        ).bake()
        val validator = CandidateCompletion { candidate, _ ->
            if (candidate.reals[0] >= 1.0) Completion.Witness(candidate) else Completion.Refuted()
        }
        val solver = LocalSearchSolver(model, completion = validator)

        val exact = solver.exactCount().last()
        val approx = solver.approximateCount(ApproxCountConfig(seed = 0L))

        assertEquals(0L, exact.lower)
        assertEquals(1L, exact.upper)
        assertFalse(exact.exact)
        assertFalse(approx.exact)
        assertEquals(0.0, approx.confidence)
    }

    @Test
    fun `alns session should preserve inner local search completion for scoped counts`() {
        val model = tripledRealProblem(IntDomain(1, 2), numBoolVars = 2).bake()

        LeafRealCompletion(model, null).use { completion ->
            val alns = Alns(LocalSearchSolver(model, completion = completion))
            alns.session().use { session ->
                session.push(Assumptions(bools = mapOf(1 to true)))
                val count = session.exactCount().last()

                assertTrue(count.exact)
                assertEquals(1L, count.estimate)
            }
        }
    }

    @Test
    fun `core guided session should preserve LP relaxation for scoped counts`() {
        val model = tripledRealProblem(IntDomain(1, 2), numBoolVars = 2).bake()
        val solver = CoreGuidedSolver(model, relaxation = LpBacktrackRelaxationProvider(LpSolveContext.Production))

        solver.session().use { session ->
            session.push(Assumptions(bools = mapOf(1 to true)))
            val count = session.exactCount().last()

            assertTrue(count.exact)
            assertEquals(1L, count.estimate)
        }
    }
}
