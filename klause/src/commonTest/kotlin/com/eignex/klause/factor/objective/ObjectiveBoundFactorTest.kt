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
import com.eignex.klause.localsearch.factor.objective.FloatObjectiveBoundInvariant
import com.eignex.klause.localsearch.factor.objective.ObjectiveBoundInvariant
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.objectiveBoundOverlay
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.FactorProjectionProviders
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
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

    @Test
    fun `inactive objective bound should have zero degree and zero move deltas on negative sums`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(3, 9)),
            factors = emptyList(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(-5L), intCoefficients = longArrayOf(-1L))
        val (overlay) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val state = LocalSearchState(overlay, Random(0))
        state.assignment.setBool(0, true)
        state.assignment.setInt(0, 5L)
        state.recompute()
        val factorId = overlay.numFactors - 1
        val invariant = state.factors[factorId]
        val sink = MoveSink()

        invariant.proposeRepairMoves(state, factorId, sink)

        assertEquals(0L, state.cost)
        assertFalse(state.violated.contains(factorId))
        assertFalse(invariant.isViolated(state, factorId))
        assertEquals(0, invariant.violationDegree(state, factorId))
        assertEquals(0L, state.netDelta(Move.IntSet(0, 9L)))
        assertEquals(0L, state.netDelta(Move.BoolFlip(0)))
        assertTrue(sink.list.isEmpty())
    }

    @Test
    fun `integer objective bound degree should not overflow near Long extremes`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(-10, 10)),
            factors = emptyList(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L), intCoefficients = longArrayOf(1L))
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val state = LocalSearchState(overlay, Random(0))
        val invariant = assertIs<ObjectiveBoundInvariant>(state.factors[0])

        for (value in longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1L, -2L, 0L, Long.MAX_VALUE)) {
            state.assignment.setInt(0, value)
            state.recompute()
            assertFalse(invariant.isViolated(state, 0), "inactive at $value")
            assertEquals(0, invariant.violationDegree(state, 0), "inactive degree at $value")
            assertEquals(0, invariant.deltaIfIntSet(state, 0, 0, 0L), "inactive int delta at $value")
            assertEquals(0, invariant.deltaIfBoolFlipped(state, 0, 0), "inactive bool delta at $value")
        }

        bound.tightenBelowSum(Long.MAX_VALUE)
        for (value in longArrayOf(Long.MIN_VALUE, -2L, Long.MAX_VALUE - 1L)) {
            state.assignment.setInt(0, value)
            state.recompute()
            assertFalse(invariant.isViolated(state, 0), "below MAX at $value")
            assertEquals(0, invariant.violationDegree(state, 0), "below MAX degree at $value")
        }
        state.assignment.setInt(0, Long.MAX_VALUE)
        state.recompute()
        assertTrue(invariant.isViolated(state, 0))
        assertEquals(1, invariant.violationDegree(state, 0))

        bound.tightenBelowSum(0L)
        state.assignment.setInt(0, Long.MIN_VALUE)
        state.recompute()
        assertFalse(invariant.isViolated(state, 0))
        assertEquals(0, invariant.violationDegree(state, 0))
        state.assignment.setInt(0, Long.MAX_VALUE)
        state.recompute()
        assertTrue(invariant.isViolated(state, 0))
        assertTrue(invariant.violationDegree(state, 0) > 0)

        bound.tightenBelowSum(Long.MIN_VALUE)
        for (value in longArrayOf(Long.MIN_VALUE, 0L, Long.MAX_VALUE)) {
            state.assignment.setInt(0, value)
            state.recompute()
            assertTrue(invariant.isViolated(state, 0), "below MIN at $value")
            assertTrue(invariant.violationDegree(state, 0) > 0, "below MIN degree at $value")
        }
        state.assignment.setInt(0, Long.MIN_VALUE)
        state.recompute()
        assertEquals(1, invariant.violationDegree(state, 0))
    }

    @Test
    fun `float objective bound deltas should not overflow across Long extremes`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)),
            factors = emptyList(),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val state = LocalSearchState(overlay, Random(0))
        val invariant = assertIs<FloatObjectiveBoundInvariant>(state.factors[0])
        state.assignment.setInt(0, Long.MIN_VALUE)
        state.recompute()
        assertFalse(invariant.isViolated(state, 0))
        assertEquals(0, invariant.violationDegree(state, 0))
        assertEquals(0, invariant.deltaIfIntSet(state, 0, 0, Long.MAX_VALUE))

        bound.tightenBelowRealSum(0.0)
        state.recompute()
        val predicted = state.netDelta(Move.IntSet(0, Long.MAX_VALUE))
        val before = state.cost
        state.apply(Move.IntSet(0, Long.MAX_VALUE))

        assertTrue(predicted > 0L)
        assertEquals(state.cost - before, predicted)
    }

    @Test
    fun `tightenBelowSum should strictly reject an incumbent above 2 to the 53`() {
        val base = 1L shl 53
        val cases = listOf(
            Problem(0, 2, arrayOf(IntDomain(0, 3), IntDomain(0, 3)), emptyList()) to
                LinearObjective(intCoefficients = longArrayOf(1L, 1L), constant = base),
            Problem(1, 2, arrayOf(IntDomain(0, 3), IntDomain(0, 3)), emptyList()) to
                LinearObjective(boolWeights = longArrayOf(base), intCoefficients = longArrayOf(1L, 1L)),
        )
        for ((problem, objective) in cases) {
            val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
            val state = LocalSearchState(overlay, Random(0))
            if (problem.numBoolVars > 0) state.assignment.setBool(0, true)
            state.assignment.setInt(0, 2L)
            state.assignment.setInt(1, 1L)
            state.recompute()
            val factorId = overlay.numFactors - 1

            state.reevaluateFactor(factorId) {
                bound.tightenBelowSum(state.longPayload[factorId])
            }

            assertTrue(state.cost > 0L)
            assertTrue(state.factors[factorId].isViolated(state, factorId))
            assertEquals(1, state.factors[factorId].violationDegree(state, factorId))

            state.apply(Move.IntSet(0, 1L))
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `reevaluateFactor should keep cached Boolean break and make counts aligned on tighten`() {
        val problem = boolProblem(2)
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L))
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val state = LocalSearchState(overlay, Random(0))
        state.assignment.setBool(0, true)
        state.assignment.setBool(1, false)
        state.recompute()
        val factorId = overlay.numFactors - 1
        // Prime the break/make cache while the bound is still inactive.
        assertEquals(0, state.breakScore(Move.BoolFlip(0)))
        assertEquals(0, state.makeScore(Move.BoolFlip(0)))

        state.reevaluateFactor(factorId) {
            bound.tightenBelowSum(state.longPayload[factorId])
        }

        assertEquals(0, state.breakScore(Move.BoolFlip(0)))
        assertEquals(1, state.makeScore(Move.BoolFlip(0)))
        assertEquals(1, state.breakScore(Move.BoolFlip(1)))
        assertEquals(0, state.makeScore(Move.BoolFlip(1)))
    }

    @Test
    fun `float objective bound should preserve unit integer steps above 2 to the 53`() {
        val base = 1L shl 53
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(base + 3L, base + 4L)),
            factors = emptyList(),
            numRealVars = 1,
            realLower = doubleArrayOf(-base.toDouble()),
            realUpper = doubleArrayOf(0.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L), realCoefficients = doubleArrayOf(1.0))
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem, objective))
        val state = LocalSearchState(LocalSearchModel.open(overlay), Random(0))
        state.assignment.setInt(0, base + 4L)
        state.assignment.setReal(0, -base.toDouble())
        state.recompute()
        val invariant = assertIs<FloatObjectiveBoundInvariant>(state.factors[0])
        bound.tightenBelowRealSum(invariant.currentSum(state, 0), objective.evaluate(state.assignment))
        state.recompute()

        val move = Move.IntSet(0, base + 3L)
        val predicted = state.netDelta(move)
        val before = state.cost
        state.apply(move)

        assertTrue(before > 0L)
        assertEquals(state.cost - before, predicted)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `float objective bound margin should follow the smaller objective scale`() {
        val cases = listOf(
            Triple(-1_000_000_000_000L, 1_000_000_999_999.0, 1_000_001_000_000.0),
            Triple(1L shl 53, 2.0, 3.0),
        )
        for ((constant, lower, upper) in cases) {
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = 0,
                intDomains = emptyArray(),
                factors = emptyList(),
                numRealVars = 1,
                realLower = doubleArrayOf(lower),
                realUpper = doubleArrayOf(upper),
            )
            val objective = LinearObjective(constant = constant, realCoefficients = doubleArrayOf(1.0))
            val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem, objective))
            val state = LocalSearchState(LocalSearchModel.open(overlay), Random(0))
            state.assignment.setReal(0, upper)
            state.recompute()
            val invariant = assertIs<FloatObjectiveBoundInvariant>(state.factors[0])

            bound.tightenBelowRealSum(invariant.currentSum(state, 0), objective.evaluate(state.assignment))
            state.recompute()
            assertTrue(state.cost > 0L, "constant=$constant")

            state.apply(Move.RealSet(0, lower))
            assertEquals(0L, state.cost, "constant=$constant")
        }
    }
}
