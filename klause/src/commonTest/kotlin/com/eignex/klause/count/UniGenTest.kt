package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class UniGenTest {

    private fun accurateSamples(model: Problem, seed: Long = 0L) = BacktrackSolver(model.bake())
        .samples(SamplingConfig(quality = SampleQuality.ACCURATE, seed = seed), BacktrackParams(randomSeed = 0L))

    private fun projectionKey(s: Sample, n: Int): List<Boolean> = (0 until n).map { s.bools[it] }

    @Test
    fun `accurate sampling on a hashed instance should return valid distinct models`() {
        // 64 models is the smallest power of two above the un-hashed cell band, and the default count
        // threshold still counts them exactly, so only the draws hash.
        val samples = accurateSamples(boolProblem(6), seed = 3L).take(6).toList()
        assertTrue(samples.size == 6)
        val distinct = samples.map { projectionKey(it, 6) }.toHashSet().size
        assertTrue(distinct >= 3, "expected good spread, got $distinct distinct out of 6")
    }

    @Test
    fun `accurate samples should retain unconstrained real declarations`() {
        for (max in listOf(1L, 2L)) {
            val model = realProblem(
                numBoolVars = 1,
                intDomains = arrayOf(IntDomain(1, max)),
                realLower = doubleArrayOf(2.0, Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(3.0, Double.POSITIVE_INFINITY),
            )

            val sample = accurateSamples(model).first()

            assertEquals(2, sample.numRealVars)
            assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(model, sample))
        }
    }

    @Test
    fun `accurate samples should retain exact rational witnesses for mixed models`() {
        for (max in listOf(1L, 2L)) {
            val model = tripledRealProblem(IntDomain(1, max))

            val sample = accurateSamples(model).first()

            assertEquals(1, sample.numBoolVars)
            assertEquals(1L, sample.intValue(0))
            assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), sample.exactReals)
            assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(model, sample))
        }
    }

    @Test
    fun `empty real interval should have no accurate samples`() {
        for (max in listOf(1L, 2L)) {
            val model = realProblem(
                intDomains = arrayOf(IntDomain(1, max)),
                realLower = doubleArrayOf(2.0),
                realUpper = doubleArrayOf(1.0),
            )

            assertTrue(accurateSamples(model).none())
        }
    }

    @Test
    fun `conditioned accurate real witnesses should retain the captured scope`() {
        val model = tripledRealProblem(IntDomain(0, 2), numBoolVars = 2).bake()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(1 to false)))
        BacktrackSolver(model).session().use { session ->
            session.push(Assumptions(bools = mapOf(1 to true)).withIntHole(0, 0L))
            val captured = session.samples(config, params)
            session.push(Assumptions(ints = mapOf(0 to 2L)))
            assertTrue(session.samples(config, params).none())

            val sample = captured.first()

            assertTrue(sample.boolValue(1))
            assertEquals(1L, sample.intValue(0))
            assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), sample.exactReals)
            assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(model, sample))
            session.pop()
            assertEquals(1L, session.samples(config, params).first().intValue(0))
        }
    }

    @Test
    fun `accurate sampling should stop with a reason when the count stays undecided`() {
        val model = realProblem(
            Product.real(0, 0, 1),
            numBoolVars = 1,
            realLower = doubleArrayOf(1.0, 2.0),
            realUpper = doubleArrayOf(1.0, 2.0),
        ).bake()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)
        val local = LocalSearchSolver(model)

        val stops = listOf(
            assertFailsWith<SamplingStoppedException> {
                BacktrackSolver(model).samples(config, BacktrackParams(randomSeed = 0L)).first()
            },
            assertFailsWith<SamplingStoppedException> {
                local.openSamples(config, LocalSearchParams(maxFlips = 2L, randomSeed = 0L)).use { it.next() }
            },
        )

        assertEquals(List(2) { SamplingStopReason.CountUndecided }, stops.map { it.reason })
    }

    @Test
    fun `accurate sampling on unsat should yield nothing`() {
        val p = boolProblem(1, Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false))))
        val samples = accurateSamples(p).take(5).toList()
        assertTrue(samples.isEmpty())
    }

    @Test
    fun `accurate sampling should stop with CountUndecided when caller cancels during counting`() {
        val model = boolProblem(7).bake()
        var polls = 0
        val stop = ExecutionControl { ++polls > 10 }
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)

        val stopped = assertFailsWith<SamplingStoppedException> {
            BacktrackSolver(model).samples(config, BacktrackParams(randomSeed = 0L, cancellation = stop)).first()
        }

        assertEquals(SamplingStopReason.CountUndecided, stopped.reason)
    }

    @Test
    fun `accurate sampling should spend caller budget past 64 rejected draws and stop with NoUsableCell`() {
        val model = boolProblem(7).bake()
        // For 128 models, countEpsilon = 0.4 counts exactly in one cell (thresh = 156), while tolerance = 0.26
        // requires cell sizes in [75, 121], which every single-hash cell of size 64 misses.
        var work = 0L
        var callerCancelled = false
        val probe = SamplingConfig(
            quality = SampleQuality.ACCURATE,
            seed = 0L,
            tolerance = 0.26,
            countEpsilon = 0.4,
            cancellation = ExecutionControl(
                cancellationPredicate = Cancellation {
                    val triggered = work > 30_000L
                    if (triggered) callerCancelled = true
                    triggered
                },
                accounting = WorkMeter { work += it },
            ),
        )

        val stopped = assertFailsWith<SamplingStoppedException> {
            BacktrackSolver(model).samples(probe, BacktrackParams(randomSeed = 0L)).first()
        }

        assertEquals(SamplingStopReason.NoUsableCell, stopped.reason)
        assertTrue(callerCancelled, "sampling stopped before caller cancellation fired")
    }

    @Test
    fun `accurate sampling should sample past 63 free Booleans when count saturates`() {
        var polls = 0
        val model = boolProblem(68).bake()
        val config = SamplingConfig(
            quality = SampleQuality.ACCURATE,
            seed = 0L,
            countDelta = 0.9,
            cancellation = ExecutionControl { ++polls > 50_000 },
        )

        val sample = BacktrackSolver(model).samples(config, BacktrackParams(randomSeed = 0L)).first()

        assertEquals(68, sample.numBoolVars)
    }

    @Test
    fun `accurate sampling should draw only needed hashes on wide projections`() {
        val total = 40_006
        val units = Array<Factor>(40_000) { Clause(intArrayOf(Lit.make(it + 6, true))) }
        val model = Problem(total, 0, emptyArray(), units).bake()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)

        val sample = BacktrackSolver(model).samples(config, BacktrackParams(randomSeed = 0L)).first()

        assertEquals(total, sample.numBoolVars)
        assertTrue(sample.boolValue(6))
    }

    @Test
    fun `accurate sampling should support sparse integers wider than 31 bits`() {
        val widePair = intDomainFromSurvivors(longArrayOf(0L, 4_294_967_296L))
        val model = intColumns(widePair)

        val sample = accurateSamples(model, seed = 0L).first()

        assertTrue(sample.intValue(0) == 0L || sample.intValue(0) == 4_294_967_296L)
    }
}
