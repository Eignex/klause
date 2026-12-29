package com.eignex.klause.factor.objective

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.LINEAR_REPAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ObjectiveBoundFactorTest {

    @Test
    fun `objective overlay should apply deductions from a custom propagation provider`() {
        val source = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true)))))
        val providers = FactorProjectionProviders(propagation = PropagationProjectionProvider { factor ->
            if (factor is ObjectiveBoundFactor) {
                PropagationProjection(PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.UNSUPPORTED) {
                    object : Propagator {
                        override fun propagate(state: PropagationState, factorId: Int): Boolean =
                            state.pinBool(1, false)
                    }
                }
            } else {
                BuiltInPropagationProjectionProvider.select(factor)
            }
        })
        val base = source.bake(providers)

        val (overlay) = assertNotNull(objectiveBoundOverlay(base, LinearObjective(boolWeights = longArrayOf(0, 1))))

        assertEquals(false, assertIs<PropagationResult.Implied>(overlay.baked).boolValueOrNull(1))
    }

    @Test
    fun `Boolean objective bound repairs should backsolve maintained unit penalties`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
        )
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(1, intArrayOf(Lit.make(0, false)), true),
                ),
            ),
        )
        for (weight in listOf(3L, (1L shl 62) + 1)) {
            val objective = LinearObjective(boolWeights = longArrayOf(0, weight))
            val (overlay, bound) = assertIs<Pair<BakedProblem, MutableObjectiveBound>>(
                objectiveBoundOverlay(problem.bake(), objective),
            )
            val state = LocalSearchState(overlay, Random(3))
            state.invariants = sweep.network(0, 2)
            sweep.sweep(state.assignment, state.rootDomains, overlay.factors)
            bound.tightenBelow(3.0)
            state.recompute()
            val proposals = MoveSink().also { it.setInvariants(state.invariants) }

            state.factors[overlay.numFactors - 1].proposeRepairMoves(state, overlay.numFactors - 1, proposals)
            state.apply(proposals.list.single())

            assertEquals(true, state.assignment.boolValue(0))
            assertEquals(false, state.assignment.boolValue(1))
            assertEquals(0L, state.cost)
            assertEquals(0L, objective.evaluateLong(state.assignment))
        }
    }

    @Test
    fun `a bool flip should read the flipped variable's own weight`() {
        val clause = Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false)))
        val problem = Problem(3, 0, emptyArray<IntDomain>(), listOf(clause))
        val (overlay, bound) = assertIs<Pair<BakedProblem, MutableObjectiveBound>>(
            objectiveBoundOverlay(problem.bake(), LinearObjective(boolWeights = longArrayOf(1, 5, 9))),
        )
        val state = LocalSearchState(overlay, Random(0))
        state.recompute()
        bound.tightenBelow(1.0)
        state.recompute()

        val deltas = (0 until 3).map { state.netDelta(Move.BoolFlip(it)) }

        assertEquals(listOf(1L, 5L, 9L), deltas)
    }

    @Test
    fun `int set deltas should match the cost the applied move produces`() {
        val problem = intProblem(
            Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.GE, bound = 2),
            IntDomain(0, 4), IntDomain(0, 4),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(3, -2))
        val (overlay, bound) = assertIs<Pair<BakedProblem, MutableObjectiveBound>>(
            objectiveBoundOverlay(problem.bake(), objective),
        )
        val state = LocalSearchState(overlay, Random(0))
        state.assignAndRecompute(4, 0)
        bound.tightenBelow(10.0)
        val boundFactorId = overlay.numFactors - 1

        for (move in listOf(Move.IntSet(0, 1), Move.IntSet(1, 4), Move.IntSet(0, 0))) {
            state.assignAndRecompute(4, 0)
            assertTrue(state.violated.contains(boundFactorId), "$move")
            val predicted = state.netDelta(move)
            val before = state.cost
            state.apply(move)
            assertEquals(state.cost - before, predicted, "$move")
            assertTrue(!state.violated.contains(boundFactorId), "$move")
            val incremental = state.cost
            state.recompute()
            assertEquals(state.cost, incremental, "$move")
        }
    }

    @Test
    fun `repair should step an objective variable across a hole`() {
        val problem = intProblem(
            Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.LE, bound = 10),
            IntDomain(0, 5).excludeValue(3), IntDomain(0, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, -1))
        val (overlay, bound) = assertIs<Pair<BakedProblem, MutableObjectiveBound>>(
            objectiveBoundOverlay(problem.bake(), objective),
        )
        val state = LocalSearchState(overlay, Random(0))
        state.assignment.setInt(0, 2)
        state.recompute()
        bound.tightenBelow(-2.0)
        val boundFactorId = overlay.numFactors - 1
        val sink = MoveSink()

        state.factors[boundFactorId].proposeRepairMoves(state, boundFactorId, sink)

        val xTargets = sink.list.filterIsInstance<Move.IntSet>().filter { it.varId == 0 }.map { it.newValue }
        assertEquals(listOf(4L), xTargets)
    }

    @Test
    fun `wide objective repairs should share a bounded sample across term types`() {
        val size = LINEAR_REPAIR_SAMPLE_CAP
        for (reals in listOf(0, size)) {
            val problem = Problem(
                size, size, Array(size) { IntDomain(0, 1) }, emptyList(),
                numRealVars = reals, realLower = DoubleArray(reals), realUpper = DoubleArray(reals) { 1.0 },
            )
            val objective = LinearObjective(
                boolWeights = LongArray(size) { -1L },
                intCoefficients = LongArray(size) { -1L },
                realCoefficients = DoubleArray(reals) { -1.0 },
            )
            val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem, objective))
            val state = LocalSearchState(LocalSearchModel.open(overlay), Random(0))
            bound.tightenBelow(0.0)
            state.recompute()
            val sink = MoveSink()

            state.factors[0].proposeRepairMoves(state, 0, sink)

            val moves = sink.list
            assertTrue(moves.size in 1..LINEAR_REPAIR_SAMPLE_CAP)
            assertTrue(moves.any { it is Move.BoolFlip })
            assertTrue(moves.any { it is Move.IntSet })
            assertEquals(reals > 0, moves.any { it is Move.RealSet })
        }
    }

    @Test
    fun `small mixed objectives should offer each lowering move in term order`() {
        val problem = Problem(
            1, 1, arrayOf(IntDomain(0, 1)), emptyList(),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(longArrayOf(-1), longArrayOf(-1), realCoefficients = doubleArrayOf(-1.0))
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem, objective))
        val state = LocalSearchState(LocalSearchModel.open(overlay), Random(0))
        bound.tightenBelow(-1.0)
        state.recompute()
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertEquals(listOf(Move.BoolFlip(0), Move.IntSet(0, 1), Move.RealSet(0, 1.0)), sink.list)
    }

    @Test
    fun `a wide ratchet should retain sparse lowering moves as the assignment changes`() {
        val size = LINEAR_REPAIR_SAMPLE_CAP * 2
        for (reals in listOf(0, 1)) {
            val problem = Problem(
                size, 1, arrayOf(IntDomain(0, 1)), emptyList(),
                numRealVars = reals, realLower = DoubleArray(reals), realUpper = DoubleArray(reals) { 1.0 },
            )
            val objective = LinearObjective(
                LongArray(size) { 1L }, longArrayOf(1), realCoefficients = DoubleArray(reals) { 1.0 },
            )
            val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem, objective))
            val state = LocalSearchState(LocalSearchModel.open(overlay), Random(0))
            state.assignment.setBool(0, true)
            state.assignment.setBool(size - 1, true)
            state.recompute()
            bound.tightenBelow(1.0)

            state.apply(Move.BoolFlip(0))
            state.apply(Move.BoolFlip(1))
            state.apply(Move.IntSet(0, 1))
            if (reals > 0) state.apply(Move.RealSet(0, 1.0))
            val sink = MoveSink()
            state.factors[0].proposeRepairMoves(state, 0, sink)

            val expected = buildList<Move> {
                add(Move.BoolFlip(1))
                add(Move.BoolFlip(size - 1))
                add(Move.IntSet(0, 0))
                if (reals > 0) add(Move.RealSet(0, 0.0))
            }
            assertEquals(expected, sink.list)
        }
    }
}
