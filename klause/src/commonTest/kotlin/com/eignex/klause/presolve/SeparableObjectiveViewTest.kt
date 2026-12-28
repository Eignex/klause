package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SeparableObjectiveViewTest {
    @Test
    fun `shared unit definitions should retain one orientation and combine leaf costs`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1),
            IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 4),
        ), listOf(
            Linear(longArrayOf(1, -1, -1), intArrayOf(5, 3, 4), LinearOp.EQ, 0),
            Linear(longArrayOf(1, -1, -1), intArrayOf(3, 0, 1), LinearOp.EQ, 0),
            Linear(longArrayOf(1, -1, -1), intArrayOf(4, 0, 2), LinearOp.EQ, 0),
        )).bake()
        val source = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 0, 0, 1))

        val view = checkNotNull(SeparableObjectiveView.create(problem, source))

        assertEquals(listOf(2L, 1L, 1L, 0L, 0L, 0L), view.objective.intCoefficients.toList())
        for (x in 0L..1L) {
            for (y in 0L..1L) {
                for (z in 0L..1L) {
                    val point = Sample(booleanArrayOf(), longArrayOf(x, y, z, x + y, x + z, 2 * x + y + z))
                    assertEquals(source.evaluateExact(point), view.objective.evaluateExact(point))
                }
            }
        }
    }

    @Test
    fun `nested signed definitions should combine costs and offsets on every source point`() {
        val problem = intProblem(
            arrayOf(IntDomain(-1, 1), IntDomain(-1, 3), IntDomain(-1, 5), IntDomain(-2, 8)),
            Linear(longArrayOf(1, -1, -1), intArrayOf(3, 1, 2), LinearOp.EQ, 0),
            Linear(longArrayOf(1, -2), intArrayOf(1, 0), LinearOp.EQ, 1),
            Linear(longArrayOf(-1, 3), intArrayOf(2, 0), LinearOp.EQ, -2),
        ).bake()
        for (scale in listOf(-3L, 2L)) {
            val source = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, scale), constant = 7)

            val view = checkNotNull(SeparableObjectiveView.create(problem, source))

            assertSame(problem, view.problem)
            assertSame(source, view.sourceObjective)
            assertEquals(LinearObjective(intCoefficients = longArrayOf(5 * scale, 0, 0, 0),
                constant = 7 + 3 * scale), view.objective)
            for (x in -1L..1L) {
                val point = Sample(booleanArrayOf(), longArrayOf(x, 2 * x + 1, 3 * x + 2, 5 * x + 3))
                assertEquals(source.evaluateExact(point), view.objective.evaluateExact(point))
            }
        }
    }

    @Test
    fun `normal preparation should retain a hidden binary sum for the existing core consumer`() {
        val source = Problem(
            3, 4, arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3)),
            listOf(
                Linear(longArrayOf(1, 1, 1, -1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 0),
                Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
                Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            ) + List(3) { Linear.reified(Lit.make(it, true), longArrayOf(1), intArrayOf(it), LinearOp.EQ, 1) },
        )
        val original = LinearObjective(boolWeights = LongArray(3), intCoefficients = longArrayOf(0, 0, 0, 1))
        val prepared = PresolvePipeline.run(source, original, PresolveConfig.DEFAULT, false)
        val authority = checkNotNull(prepared.objective)
        val problem = prepared.problem.bake()
        val view = checkNotNull(SeparableObjectiveView.create(problem, authority))
        val floors = mutableListOf<Double>()
        val search = CoreGuidedSearch(problem, authority, BacktrackParams(
            randomSeed = 0L,
            objectiveLowerBoundSink = { floors += it },
        ),
            LpSolveContext.Production)

        val result = search.use {
            assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})
        }

        assertEquals(original, authority)
        assertEquals(3, authority.singleIntObjective()?.varId)
        assertTrue(view.objective.intCoefficients.take(3).all { it == 1L })
        assertFalse(CoreGuidedSearch.eligible(problem, authority))
        assertEquals(2L, result.stats.coreGuided.cores)
        assertEquals(2, result.stats.coreGuided.largestCore)
        assertEquals(2.0, floors.last())
        assertEquals(2L, original.evaluateLong(prepared.reconstruct(result.sample)))
        assertEquals(problem.numBoolVars, result.sample.numBoolVars)
        assertEquals(4, result.sample.numIntVars)
    }

    @Test
    fun `signed floors should use the original objective units and caller scope`() {
        val problem = Problem(
            0, 3, arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(2, 4)),
            listOf(Linear(longArrayOf(1, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, -2)),
        ).bake()
        for (scale in listOf(-3L, 2L)) {
            val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, scale), constant = 7)
            val search = CoreGuidedSearch(problem, objective, BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(ints = mapOf(0 to 1L)),
            ), LpSolveContext.Production)

            val result = search.use {
                assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})
            }

            assertEquals(if (scale > 0) 13L else -5L, objective.evaluateLong(result.sample))
            assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
            assertEquals(1L, result.sample.intValue(0))
        }
    }

    @Test
    fun `retained finite sum aliases should consume overlapping cheap term cores`() {
        val source = Problem(0, 4, arrayOf(
            intDomainFromSurvivors(longArrayOf(0, 3, 8)),
            intDomainFromSurvivors(longArrayOf(0, 3, 10)),
            intDomainFromSurvivors(longArrayOf(0, 3, 11)), IntDomain(0, 29),
        ), listOf(
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
            Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 3),
            Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 3),
            Linear(longArrayOf(1, 1, 1, -1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 0),
        ))
        val original = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1))
        val prepared = PresolvePipeline.run(source, original, PresolveConfig.DEFAULT, false)
        val objective = prepared.objective ?: original
        val floors = mutableListOf<Double>()
        val search = CoreGuidedSearch(prepared.problem.bake(), objective,
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { floors += it }), LpSolveContext.Production)

        val result = search.use {
            assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})
        }

        assertEquals(original, objective)
        assertEquals(listOf(3.0, 6.0), floors)
        assertEquals(2L, result.stats.coreGuided.cores)
        assertEquals(6L, original.evaluateLong(prepared.reconstruct(result.sample)))
    }

    @Test
    fun `inequalities conditional definitions and nonunit pivots should have no authority`() {
        for (factor in listOf(
            Linear(longArrayOf(1, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
            Linear(longArrayOf(1, 1, -2), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
            Linear.reified(Lit.make(0, true), longArrayOf(1, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
        )) {
            val problem = Problem(1, 3, Array(3) { IntDomain(0, 2) }, listOf(factor)).bake()

            assertNull(SeparableObjectiveView.create(problem, LinearObjective(intCoefficients = longArrayOf(0, 0, 1))))
        }
    }

    @Test
    fun `cyclic definitions should decline the complete view`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(longArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 0),
            Linear(longArrayOf(1, -1), intArrayOf(2, 0), LinearOp.EQ, 0),
        ).bake()

        assertNull(SeparableObjectiveView.create(problem, LinearObjective(intCoefficients = longArrayOf(1))))
    }

    @Test
    fun `coefficient overflow should decline without changing the source objective`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 1) },
            listOf(Linear(longArrayOf(1, -2), intArrayOf(1, 0), LinearOp.EQ, 0)),
        ).bake()
        val source = LinearObjective(intCoefficients = longArrayOf(0, Long.MAX_VALUE))

        assertNull(SeparableObjectiveView.create(problem, source))
        assertEquals(Long.MAX_VALUE, source.intCoefficients[1])
    }

    @Test
    fun `deep chains and wide sums should expand without fixed depth or term caps`() {
        val chain = Problem(0, 18, Array(18) { IntDomain(0, 1L shl it) }, List(17) {
            Linear(longArrayOf(1, -2), intArrayOf(it + 1, it), LinearOp.EQ, 0)
        }).bake()
        val chainObjective = LinearObjective(intCoefficients = LongArray(18) { if (it == 17) 1L else 0L })
        val chainView = checkNotNull(SeparableObjectiveView.create(chain, chainObjective))
        assertEquals(1L shl 17, chainView.objective.intCoefficients[0])
        assertTrue((1 until 18).all { chainView.objective.intCoefficients[it] == 0L })

        val wide = Problem(0, 258, Array(258) { IntDomain(0, 514) }, listOf(
            Linear(LongArray(258) { if (it == 257) -1L else 2L }, IntArray(258) { it }, LinearOp.EQ, 0),
        )).bake()
        val wideObjective = LinearObjective(intCoefficients = LongArray(258) { if (it == 257) 1L else 0L })
        val wideView = checkNotNull(SeparableObjectiveView.create(wide, wideObjective))
        assertTrue((0 until 257).all { wideView.objective.intCoefficients[it] == 2L })
        assertEquals(0L, wideView.objective.intCoefficients[257])
    }

    @Test
    fun `models past 4096 variables and weights should expand`() {
        val numInts = 4200
        val numBools = 4200
        val large = Problem(
            numBools,
            numInts,
            Array(numInts) { IntDomain(0, if (it == numInts - 1) 10L else 1L) },
            listOf(
                Linear(
                    LongArray(11) { if (it == 10) -1L else 1L },
                    IntArray(11) { if (it == 10) numInts - 1 else it },
                    LinearOp.EQ,
                    0,
                ),
            ),
        ).bake()
        val largeObjective = LinearObjective(
            boolWeights = LongArray(numBools),
            intCoefficients = LongArray(numInts) { if (it == numInts - 1) 1L else 0L },
            realCoefficients = DoubleArray(4200),
        )

        val largeView = checkNotNull(SeparableObjectiveView.create(large, largeObjective))

        assertTrue((0 until 10).all { largeView.objective.intCoefficients[it] == 1L })
        assertEquals(0L, largeView.objective.intCoefficients[numInts - 1])
    }

    @Test
    fun `shared diamond dags should expand without exponential blowup`() {
        val depth = 40
        val numDiamondVars = 3 * depth + 1
        val diamondDomains = Array(numDiamondVars) { idx ->
            val level = if (idx == 0) 0 else (idx - 1) / 3 + 1
            IntDomain(0, 1L shl level)
        }
        val diamondFactors = buildList {
            for (k in 0 until depth) {
                val xPrev = if (k == 0) 0 else 3 * k
                val a = 3 * k + 1
                val b = 3 * k + 2
                val xNext = 3 * k + 3
                add(Linear(longArrayOf(1, -1), intArrayOf(a, xPrev), LinearOp.EQ, 0))
                add(Linear(longArrayOf(1, -1), intArrayOf(b, xPrev), LinearOp.EQ, 0))
                add(Linear(longArrayOf(1, -1, -1), intArrayOf(xNext, a, b), LinearOp.EQ, 0))
            }
        }
        val diamond = Problem(0, numDiamondVars, diamondDomains, diamondFactors).bake()
        val diamondObjective = LinearObjective(
            intCoefficients = LongArray(numDiamondVars) { if (it == numDiamondVars - 1) 1L else 0L },
        )

        val diamondView = checkNotNull(SeparableObjectiveView.create(diamond, diamondObjective))

        assertEquals(1L shl depth, diamondView.objective.intCoefficients[0])
        assertTrue((1 until numDiamondVars).all { diamondView.objective.intCoefficients[it] == 0L })
    }

    @Test
    fun `work metered cancellation should stop cleanly and resumable preparation should finish across slices`() {
        val wide = Problem(0, 258, Array(258) { IntDomain(0, 514) }, listOf(
            Linear(LongArray(258) { if (it == 257) -1L else 2L }, IntArray(258) { it }, LinearOp.EQ, 0),
        )).bake()
        val objective = LinearObjective(intCoefficients = LongArray(258) { if (it == 257) 1L else 0L })

        var singleSpent = 0L
        val tightStop = ExecutionControl(Cancellation { singleSpent >= 50L }, WorkMeter { singleSpent += it })
        assertNull(SeparableObjectiveView.create(wide, objective, tightStop))

        val preparer = SeparableObjectiveView.prepare(wide, objective)
        var slices = 0
        while (!preparer.isDone) {
            var sliceSpent = 0L
            val sliceControl = ExecutionControl(Cancellation { sliceSpent >= 50L }, WorkMeter { sliceSpent += it })
            preparer.advance(sliceControl)
            slices++
            assertTrue(slices <= 100)
        }
        assertTrue(slices > 1)
        val resumed = checkNotNull(preparer.result)
        assertTrue((0 until 257).all { resumed.objective.intCoefficients[it] == 2L })
        assertEquals(0L, resumed.objective.intCoefficients[257])
    }

    @Test
    fun `core guided search should resume objective expansion across small work slices`() {
        val numInts = 4200
        val wideTerms = 260
        val problem = Problem(
            0,
            numInts,
            Array(numInts) {
                when {
                    it < wideTerms -> IntDomain(0, 1)
                    it == wideTerms -> IntDomain(0, wideTerms.toLong())
                    else -> IntDomain(0, 0)
                }
            },
            listOf(
                Linear(
                    LongArray(wideTerms + 1) { if (it == wideTerms) -1L else 1L },
                    IntArray(wideTerms + 1) { it },
                    LinearOp.EQ,
                    0,
                ),
                Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
                Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(numInts) { if (it == wideTerms) 1L else 0L })
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        var slices = 0
        var sliceNodes = 1L
        val result = search.use {
            var outcome: MinimizeResult? = null
            while (outcome == null && slices < 30) {
                outcome = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes) {}
                slices++
                sliceNodes = minOf(sliceNodes * 2L, 10_000L)
            }
            assertIs<MinimizeResult.Optimal>(outcome)
        }

        assertTrue(slices > 2)
        assertEquals(2L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `approximation and missing finite bounds should decline`() {
        val definition = Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)
        val approximate = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(definition))
            .withSourceSemantics(SourceSemantics(SourceFormat.IR,
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ofLong(1)),
            ).resolve()).bake()
        val open = BakedProblem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf(definition),
            openIntHi = booleanArrayOf(false, true))
        for (problem in listOf(approximate, open)) {
            assertNull(SeparableObjectiveView.create(problem, LinearObjective(intCoefficients = longArrayOf(1))))
        }
    }
}
