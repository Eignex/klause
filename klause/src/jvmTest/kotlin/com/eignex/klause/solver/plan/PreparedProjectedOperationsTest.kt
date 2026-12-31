package com.eignex.klause.solver.plan

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.codec.factorCodecSamples
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.lp.RelaxationProjectionProvider
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.inertPropagation
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.transcendental.FiniteTranscendentalWorkerTest
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class PreparedProjectedOperationsTest(
    private val name: String,
    private val factor: Factor,
    private val value: Int,
) {
    companion object {
        @JvmStatic
        @BeforeClass
        fun initializeRuntime() = FiniteTranscendentalWorkerTest.initializeRuntime()

        @JvmStatic
        @Parameterized.Parameters(name = "{0} value={2}")
        fun cases(): List<Array<Any>> = factorCodecSamples().filter { it.second.variables.reals.isEmpty() }
            .flatMapIndexed { index, (key, factor) ->
                listOf(0, 1).map { value -> arrayOf("$key-$index", factor, value) }
            }
    }

    private val source = Problem(
        6, 6, Array(6) { if (it == 0) IntDomain(0, 1) else IntDomain(value.toLong(), value.toLong()) },
        (listOf(factor) + (1 until 6).map { Clause(intArrayOf(Lit.make(it, value != 0))) }).toTypedArray(),
    )

    private val providers = mapOf(
        "native" to FactorProjectionProviders.default(),
        "no-scoring" to FactorProjectionProviders(scoring = ScoringProjectionProvider { null }),
        "no-arithmetic" to FactorProjectionProviders(
            relaxation = RelaxationProjectionProvider { null },
            encoder = EncoderProvider { _, _ -> Encoder(EncoderSupport.UNSUPPORTED) },
        ),
        "inert-propagation" to FactorProjectionProviders(propagation = PropagationProjectionProvider {
            inertPropagation("The original relation checks each complete finite point.")
        }),
    )

    private fun expected(): Set<Pair<List<Boolean>, List<Long>>> {
        val solutions = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L)).map(::key).toList()

        val distinct = solutions.toSet()
        assertEquals(solutions.size, distinct.size, name)
        return distinct
    }

    private fun key(sample: Sample): Pair<List<Boolean>, List<Long>> =
        (0 until 6).map { sample.boolValue(it) } to (0 until 6).map { sample.intValue(it) }

    @Test
    fun `enumeration should preserve the complete native solution set with selected mechanisms`() {
        val expected = expected()

        for ((mechanisms, selection) in providers - "native") {
            val context = "$name $mechanisms"
            val plan = source.prepareExecutionPlan(selection, preferFinite = true)
            val admission = plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.ENUMERATE)
            assertTrue(admission.runnable, context)

            val actual = BacktrackSolver(source.bake(selection)).enumerate(BacktrackParams(randomSeed = 0L))
                .map(::key).toList()

            assertEquals(expected, actual.toSet(), context)
            assertEquals(expected.size, actual.size, context)
        }
    }

    @Test
    fun `exact counting should preserve the native projection independently of scoring and relaxation`() {
        val expected = expected()

        for ((mechanisms, selection) in providers) {
            val context = "$name $mechanisms"
            val plan = source.prepareExecutionPlan(selection, preferFinite = true)
            for (engine in FiniteEngine.entries) {
                assertTrue(plan.capabilities.admission(engine, ExecutionOperation.EXACT_COUNT).runnable, context)
            }

            val count = BacktrackSolver(source.bake(selection)).exactCount(
                ExactCountConfig(samplingSet = intArrayOf(0), intSamplingSet = intArrayOf(0))).last()

            assertTrue(count.exact, context)
            assertEquals(expected.size.toLong(), count.lower, context)
            assertEquals(count.lower, count.upper, context)
        }
    }

    @Test
    fun `approximate counting should retain exact small cells under selected mechanisms`() {
        val expected = expected()

        for ((mechanisms, selection) in providers) {
            val context = "$name $mechanisms"
            val plan = source.prepareExecutionPlan(selection, preferFinite = true)
            for (engine in FiniteEngine.entries) {
                assertTrue(plan.capabilities.admission(engine, ExecutionOperation.APPROXIMATE_COUNT).runnable, context)
            }

            val count = BacktrackSolver(source.bake(selection)).approximateCount(
                ApproxCountConfig(samplingSet = intArrayOf(0), intSamplingSet = intArrayOf(0), seed = 0))

            assertTrue(count.exact, context)
            assertEquals(expected.size.toLong(), count.lower, context)
            assertEquals(count.lower, count.upper, context)
        }
    }

    @Test
    fun `uniform sampling should publish only native source witnesses under selected mechanisms`() {
        val expected = expected()

        for ((mechanisms, selection) in providers) {
            val context = "$name $mechanisms"
            val plan = source.prepareExecutionPlan(selection, preferFinite = true)
            for (engine in FiniteEngine.entries) {
                assertTrue(plan.capabilities.admission(engine, ExecutionOperation.UNIFORM_SAMPLE).runnable, context)
            }

            val config = SamplingConfig(
                quality = SampleQuality.ACCURATE, samplingSet = intArrayOf(0), intSamplingSet = intArrayOf(0), seed = 0,
            )
            val samples = BacktrackSolver(source.bake(selection)).samples(config, BacktrackParams(randomSeed = 0L))
                .take(3).map(::key).toList()

            assertEquals(expected.isEmpty(), samples.isEmpty(), context)
            assertTrue(samples.all { it in expected }, context)
        }
    }

    @Test
    fun `native sampling should retain source checks under selected mechanisms`() {
        val expected = expected()

        for ((mechanisms, selection) in providers) {
            val context = "$name $mechanisms"
            val plan = source.prepareExecutionPlan(selection, preferFinite = true)
            val admission = plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SAMPLE)
            assertTrue(admission.runnable, context)

            val samples = BacktrackSolver(source.bake(selection)).samples(BacktrackParams(randomSeed = 0))
                .take(3).map(::key).toList()

            assertEquals(expected.isEmpty(), samples.isEmpty(), context)
            assertTrue(samples.all { it in expected }, context)
        }
    }
}
