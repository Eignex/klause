package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuild
import com.eignex.klause.bnb.SpatialColumnSpec
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.SpatialObjective
import com.eignex.klause.bnb.SpatialOpNode
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalSpatialNeighborhoodTest {

    private data class BilinearFixture(
        val build: SpatialBnbGraphBuild,
        val n: Int,
        val objective: (DoubleArray) -> Double,
        val initialIncumbent: Sample,
        val initialObjective: Double,
    )

    // Nonconvex bilinear QP over n continuous variables in [0, 2] with all pairwise products w_ij = x_i * x_j
    // and coupled linear bounds so each spatial node triggers multi-pivot LP solves and root cuts.
    private fun denseBilinearFixture(n: Int): BilinearFixture {
        val columns = ArrayList<SpatialColumnSpec>()
        for (i in 0 until n) {
            columns += SpatialColumnSpec("x$i", BnbColumnKind.REAL, 0.0, 2.0)
        }
        val ops = ArrayList<SpatialOpNode>()
        val objCoeffs = ArrayList<Double>()
        for (i in 0 until n) objCoeffs += -0.25
        var opId = 0
        for (i in 0 until n) {
            for (j in i + 1 until n) {
                val wCol = columns.size
                columns += SpatialColumnSpec("w_${i}_$j", BnbColumnKind.REAL, 0.0, 4.0)
                ops += SpatialOpNode(opId++, NonlinearOperator.Product, intArrayOf(i, j), wCol)
                objCoeffs += if ((i + j) % 2 == 0) -1.0 else 1.0
            }
        }
        val linearRows = listOf(
            SpatialLinearRow(
                columns = IntArray(n) { it },
                coefficients = DoubleArray(n) { 1.0 },
                lower = n * 0.5,
                upper = n * 1.5,
            ),
            SpatialLinearRow(
                columns = IntArray(n) { it },
                coefficients = DoubleArray(n) { if (it % 2 == 0) 1.0 else -1.0 },
                lower = -1.0,
                upper = 1.0,
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = columns,
            linearRows = linearRows,
            ops = ops,
            objective = SpatialObjective(objCoeffs.toDoubleArray()),
        )
        val build = SpatialBnbGraphBuild(
            graph = graph,
            boolOffset = 0,
            intOffset = 0,
            realOffset = 0,
            sourceBoolCount = 0,
            sourceIntCount = 0,
            sourceRealCount = n,
        )
        val evalObj: (DoubleArray) -> Double = { point ->
            var sum = 0.0
            for (i in 0 until n) sum += objCoeffs[i] * point[i]
            var k = n
            for (i in 0 until n) {
                for (j in i + 1 until n) {
                    sum += objCoeffs[k++] * point[i] * point[j]
                }
            }
            sum
        }
        val initPoint = DoubleArray(columns.size)
        for (i in 0 until n) initPoint[i] = 1.0
        var k = n
        for (i in 0 until n) {
            for (j in i + 1 until n) {
                initPoint[k++] = initPoint[i] * initPoint[j]
            }
        }
        val initSample = requireNotNull(build.toSample(initPoint, 1e-6))
        return BilinearFixture(build, n, evalObj, initSample, evalObj(initPoint))
    }

    private fun openNeighborhood(
        fixture: BilinearFixture,
        budget: NodeBudget,
        config: SpatialBnbConfig,
        acceptWitnesses: Boolean = true,
    ): Pair<NumericalSpatialNeighborhood, () -> Pair<Sample, Double>> {
        var bestSample = fixture.initialIncumbent
        var bestObj = fixture.initialObjective
        val neighborhood = NumericalSpatialNeighborhood(
            build = fixture.build,
            bakedFinite = null,
            backtrack = BacktrackParams(randomSeed = 7L),
            config = config,
            budget = budget,
            stop = ExecutionControl.Never,
            makeChecker = { subBuild ->
                SpatialWitnessChecker { point, _, _ ->
                    if (!acceptWitnesses) return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                    val n = fixture.n
                    var sum = 0.0
                    var alt = 0.0
                    for (i in 0 until n) {
                        val v = point[i]
                        if (v < -1e-6 || v > 2.0 + 1e-6) return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                        sum += v
                        alt += if (i % 2 == 0) v else -v
                    }
                    if (sum < n * 0.5 - 1e-6 || sum > n * 1.5 + 1e-6 || abs(alt) > 1.0 + 1e-6) {
                        return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                    }
                    val obj = fixture.objective(point)
                    val sample = subBuild.toSample(point, 1e-6)
                        ?: return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                    if (obj < bestObj - 1e-7) {
                        bestSample = sample
                        bestObj = obj
                    }
                    SpatialWitnessOutcome.Accepted(obj, null, sample)
                }
            },
            readIncumbentWithObjective = { bestSample to bestObj },
            readReducedIncumbent = { bestSample },
            readCutoff = { bestObj },
            readExactCutoff = { null },
        )
        return neighborhood to { bestSample to bestObj }
    }

    @Test
    fun `spatial alns repair should stay bounded by shared node budget under high lp work per node`() {
        val fixture = denseBilinearFixture(6)
        val budget = NodeBudget(24)
        val config = SpatialBnbConfig(
            tuning = BnbTuning(
                bnbLpWorkPerNode = 200L,
                spatialAlnsSubproblemNodes = 64L,
            ),
        )
        val (neighborhood, _) = openNeighborhood(fixture, budget, config, acceptWitnesses = false)

        neighborhood.open(
            seed = 1L,
            maximumMoves = 100L,
            maximumInstructions = Long.MAX_VALUE,
            stopOnFirstWitness = false,
        ).use { alns ->
            assertTrue(alns.advance(ExecutionControl.Never, Long.MAX_VALUE))
        }

        assertTrue(budget.exhausted())
        assertTrue(
            budget.spent <= 48L,
            "expected shared budget spend near 24, got ${budget.spent}",
        )
    }

    @Test
    fun `spatial alns repair should cap a single subproblem by spatialAlnsSubproblemNodes`() {
        val fixture = denseBilinearFixture(6)
        val budget = NodeBudget(200)
        val config = SpatialBnbConfig(
            tuning = BnbTuning(
                bnbLpWorkPerNode = 200L,
                spatialAlnsSubproblemNodes = 16L,
            ),
        )
        val (neighborhood, _) = openNeighborhood(fixture, budget, config, acceptWitnesses = false)

        neighborhood.open(
            seed = 2L,
            maximumMoves = 1L,
            maximumInstructions = Long.MAX_VALUE,
            stopOnFirstWitness = false,
        ).use { alns ->
            assertTrue(alns.advance(ExecutionControl.Never, Long.MAX_VALUE))
        }

        assertFalse(budget.exhausted())
        assertTrue(
            budget.spent <= 36L,
            "expected single subproblem spend capped near 16, got ${budget.spent}",
        )
    }

    @Test
    fun `spatial alns repair should pause across small instruction slices and resume to completion`() {
        val fixture = denseBilinearFixture(6)
        val budget = NodeBudget(160)
        val config = SpatialBnbConfig(
            tuning = BnbTuning(
                bnbLpWorkPerNode = 200L,
                spatialAlnsSubproblemNodes = 36L,
            ),
        )
        val (neighborhood, _) = openNeighborhood(fixture, budget, config, acceptWitnesses = false)

        neighborhood.open(
            seed = 3L,
            maximumMoves = 1L,
            maximumInstructions = Long.MAX_VALUE,
            stopOnFirstWitness = false,
        ).use { alns ->
            val firstDone = alns.advance(ExecutionControl.Never, 8L)
            val spentAfterFirst = budget.spent
            assertFalse(firstDone, "expected first small slice to pause instead of finishing")
            assertTrue(
                spentAfterFirst <= 24L,
                "expected first small slice to stay near 8 instructions, got $spentAfterFirst",
            )
            var slices = 1
            var done = false
            while (!done && slices < 30) {
                done = alns.advance(ExecutionControl.Never, 8L)
                slices++
            }
            assertTrue(done, "expected resumed subproblem to finish within 30 small slices")
            assertTrue(budget.spent >= spentAfterFirst)
            assertTrue(
                budget.spent <= 64L,
                "expected resumed single repair to remain near subproblem cap, got ${budget.spent}",
            )
        }
    }

    @Test
    fun `spatial alns repair should remain deterministic and find improving witnesses under a node budget`() {
        fun runOnce(): Triple<Double, Long, List<BigFraction>?> {
            val fixture = denseBilinearFixture(4)
            val budget = NodeBudget(48)
            val config = SpatialBnbConfig(
                tuning = BnbTuning(
                    bnbLpWorkPerNode = 500L,
                    spatialAlnsSubproblemNodes = 24L,
                ),
            )
            val (neighborhood, readBest) = openNeighborhood(fixture, budget, config, acceptWitnesses = true)
            neighborhood.open(
                seed = 7L,
                maximumMoves = 16L,
                maximumInstructions = Long.MAX_VALUE,
                stopOnFirstWitness = false,
            ).use { alns ->
                var steps = 0
                while (!alns.advance(ExecutionControl.Never, 12L) && steps < 32) {
                    steps++
                }
            }
            val (sample, obj) = readBest()
            return Triple(obj, budget.spent, sample.exactReals)
        }

        val first = runOnce()
        val second = runOnce()

        assertEquals(first.first, second.first)
        assertEquals(first.second, second.second)
        assertEquals(first.third, second.third)
        assertNotNull(first.third)
        assertTrue(first.first < denseBilinearFixture(4).initialObjective - 1e-4)
        assertTrue(first.second <= 64L, "expected deterministic spend near budget 48, got ${first.second}")
    }
}
