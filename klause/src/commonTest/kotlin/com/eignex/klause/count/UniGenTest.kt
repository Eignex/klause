package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class UniGenTest {

    private fun unconstrained(n: Int) =
        Problem(numBoolVars = n, numIntVars = 0, intDomains = emptyArray(), factors = arrayOf<Factor>())

    private fun projectionKey(s: Sample, n: Int): List<Boolean> = (0 until n).map { s.bools[it] }

    @Test
    fun `accurate sampling on a hashed instance should return valid distinct models`() {
        // 64 models is the smallest power of two above the un-hashed cell band, and the default count
        // threshold still counts them exactly, so only the draws hash.
        val p = unconstrained(6)
        val samples = BacktrackSolver(p.bake())
            .samples(SamplingConfig(quality = SampleQuality.ACCURATE, seed = 3L), BacktrackParams(randomSeed = 0L))
            .take(6).toList()
        assertTrue(samples.size == 6)
        val distinct = samples.map { projectionKey(it, 6) }.toHashSet().size
        assertTrue(distinct >= 3, "expected good spread, got $distinct distinct out of 6")
    }

    @Test
    fun `accurate samples should retain unconstrained real declarations`() {
        for (max in listOf(1L, 2L)) {
            val model = Problem(
                numBoolVars = 1,
                numIntVars = 1,
                intDomains = arrayOf(IntDomain(1, max)),
                factors = emptyArray(),
                numRealVars = 2,
                realLower = doubleArrayOf(2.0, Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(3.0, Double.POSITIVE_INFINITY),
            )

            val sample = BacktrackSolver(model.bake()).samples(
                SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L),
                BacktrackParams(randomSeed = 0L),
            ).first()

            assertEquals(2, sample.numRealVars)
            assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(model, sample))
        }
    }

    @Test
    fun `accurate samples should retain exact rational witnesses for mixed models`() {
        for (max in listOf(1L, 2L)) {
            val model = Problem(
                numBoolVars = 1,
                numIntVars = 1,
                intDomains = arrayOf(IntDomain(1, max)),
                factors = arrayOf(
                    Clause(intArrayOf(Lit.make(0, true))),
                    Linear.reified(
                        Lit.make(0, true),
                        intArrayOf(0),
                        doubleArrayOf(-1.0),
                        intArrayOf(0),
                        doubleArrayOf(3.0),
                        LinearOp.LE,
                        0.0,
                    ),
                    Linear.reified(
                        Lit.make(0, true),
                        intArrayOf(0),
                        doubleArrayOf(-1.0),
                        intArrayOf(0),
                        doubleArrayOf(3.0),
                        LinearOp.GE,
                        0.0,
                    ),
                ),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(0.5),
            )

            val sample = BacktrackSolver(model.bake()).samples(
                SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L),
                BacktrackParams(randomSeed = 0L),
            ).first()

            assertEquals(1, sample.numBoolVars)
            assertEquals(1L, sample.intValue(0))
            assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), sample.exactReals)
            assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(model, sample))
        }
    }

    @Test
    fun `empty real interval should have no accurate samples`() {
        for (max in listOf(1L, 2L)) {
            val model = Problem(
                0,
                1,
                arrayOf(IntDomain(1, max)),
                emptyArray(),
                numRealVars = 1,
                realLower = doubleArrayOf(2.0),
                realUpper = doubleArrayOf(1.0),
            )

            val samples = BacktrackSolver(model.bake()).samples(
                SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L),
                BacktrackParams(randomSeed = 0L),
            )

            assertTrue(samples.none())
        }
    }

    @Test
    fun `conditioned accurate real witnesses should retain the captured scope`() {
        val model = Problem(
            2,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Linear.reified(
                    Lit.make(0, true),
                    intArrayOf(0),
                    doubleArrayOf(-1.0),
                    intArrayOf(0),
                    doubleArrayOf(3.0),
                    LinearOp.LE,
                    0.0,
                ),
                Linear.reified(
                    Lit.make(0, true),
                    intArrayOf(0),
                    doubleArrayOf(-1.0),
                    intArrayOf(0),
                    doubleArrayOf(3.0),
                    LinearOp.GE,
                    0.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(0.5),
        ).bake()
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
        val model = Problem(
            1,
            0,
            emptyArray(),
            arrayOf(Product.real(0, 0, 1)),
            numRealVars = 2,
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
        val p = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(0, false))),
            ),
        )
        val samples = BacktrackSolver(p.bake())
            .samples(SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L), BacktrackParams(randomSeed = 0L))
            .take(5).toList()
        assertTrue(samples.isEmpty())
    }
}
