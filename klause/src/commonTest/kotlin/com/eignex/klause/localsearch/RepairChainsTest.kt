package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RepairChainsTest {

    @Test
    fun `a chain without regressions should retain seeded scoring weights`() {
        val problem = Problem(
            2, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))),
            impliedFactorMask = booleanArrayOf(true),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.recompute()

        state.buildRepairChain(Move.BoolFlip(1), maxDepth = 2, propose = MoveSink())

        assertEquals(-IMPLIED_FACTOR_INITIAL_WEIGHT, state.inspectMove(Move.BoolFlip(0)).weightedNetDelta)
    }

    @Test
    fun `interrupted cumulative repair chains should restore the committed search state`() {
        val far = 1L shl 21
        val problem = Problem(
            0,
            2,
            Array(2) { IntDomain(0, far) },
            arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
                Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignment.setInt(1, 1L)
        state.recompute()
        val assignment = state.assignment.snapshot()
        val degrees = state.factorDegree.copyOf()
        val step = state.step
        val cost = state.cost
        val first = Move.IntSet(0, 1L)

        val chosen = state.scoringPick(ExecutionControl { state.assignment.intValue(0) == 1L }) {
            state.buildRepairChain(first, maxDepth = 2, propose = MoveSink())
            first
        }

        assertNull(chosen)
        assertEquals(assignment, state.assignment.snapshot())
        assertContentEquals(degrees, state.factorDegree)
        assertEquals(step, state.step)
        assertEquals(cost, state.cost)
    }

    @Test
    fun `clause repair ranking should include maintained Boolean consequences`() {
        val problem = Problem(
            5,
            0,
            emptyArray(),
            arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(4, true))),
                Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))),
            ),
        )
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(1, intArrayOf(Lit.make(0, false)), true),
                ),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(0, 5)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        val proposals = MoveSink().also { it.setInvariants(state.invariants) }

        val picked = state.pickChainRepair(0, IntHashSet(), proposals)

        assertEquals(Move.BoolFlip(0), picked)
        state.apply(assertNotNull(picked))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `chain repair scoring should match clause deltas after real moves`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
            ),
        ).bake()
        for (mask in 0 until 8) {
            val state = LocalSearchState(problem, Random(mask))
            for (v in 0 until 3) state.assignment.setBool(v, mask and (1 shl v) != 0)
            state.recompute()
            state.apply(Move.BoolFlip(1))
            state.apply(Move.BoolFlip(0))
            for (fid in state.factors.indices) {
                val proposals = MoveSink()
                state.factors[fid].proposeRepairMoves(state, fid, proposals)
                val expectedDelta = proposals.list.minOfOrNull { state.netDelta(it) }

                val picked = state.pickChainRepair(fid, IntHashSet(), MoveSink())

                assertEquals(expectedDelta, picked?.let { state.netDelta(it) }, "mask=$mask fid=$fid")
            }
        }
    }

    @Test
    fun `successive chain proposals should restore activity and factor degrees`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 6), IntDomain(0, 6)),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 4),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 6),
            ),
        )
        val state = LocalSearchState(problem.bake(), Random(3))
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 6)
        state.recompute()
        state.apply(Move.IntSet(1, 5))
        val degrees = state.factorDegree.copyOf()
        val touched = state.tabu.lastTouched.copyOf()
        val counts = state.tabu.touchCount.copyOf()
        val conf = state.intConfChange.copyOf()
        val step = state.step
        val best = state.bestCostSeen
        val cost = state.cost

        repeat(12) { state.proposeRepairChains(0, 4, 4, MoveSink()) }

        assertEquals(0L, state.assignment.intValue(0))
        assertEquals(5L, state.assignment.intValue(1))
        assertEquals(cost, state.cost)
        assertEquals(step, state.step)
        assertEquals(best, state.bestCostSeen)
        assertContentEquals(degrees, state.factorDegree)
        assertContentEquals(touched, state.tabu.lastTouched)
        assertContentEquals(counts, state.tabu.touchCount)
        assertContentEquals(conf, state.intConfChange)
    }

    @Test
    fun `chain primitives should step across a hole and keep the endpoints`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 6).excludeValue(3), IntDomain(0, 6)),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 20),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 20),
            ),
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignment.setInt(0, 4)
        state.recompute()
        val sink = MoveSink()

        state.emitFactorPrimitives(seed = 0, nf = 1, seenFactors = IntHashSet(), sink = sink)

        val xTargets = sink.list.filterIsInstance<Move.IntSet>().filter { it.varId == 0 }.map { it.newValue }
        assertEquals(setOf(0L, 2L, 5L, 6L), xTargets.toSet(), "the step below 4 must skip the hole at 3")
    }

    private fun chainProblem(): Problem = Problem(
        numBoolVars = 0,
        numIntVars = 2,
        intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
        factors = arrayOf<Factor>(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 2),
        ),
    )

    private fun stateAt(
        problem: Problem,
        vals: IntArray,
        assumptions: Assumptions = Assumptions.None,
    ): LocalSearchState {
        val state = LocalSearchState(problem.bake(), Random(7), assumptions)
        for (i in vals.indices) state.assignment.setInt(i, vals[i].toLong())
        state.recompute()
        return state
    }

    @Test
    fun `builder should grow the directed two-step chain and leave the state untouched`() {
        val state = stateAt(chainProblem(), intArrayOf(0, 2))
        assertEquals(2L, state.cost, "fixture must start at cost 2 (F0 degree)")
        val costBefore = state.cost
        val stepBefore = state.step
        val sink = MoveSink()

        val emitted = state.proposeRepairChains(seedFactor = 0, maxDepth = 4, firstMoveCap = 4, sink = sink)

        assertTrue(emitted >= 1, "the F0 repair must seed at least one chain (got $emitted)")
        val expected = listOf(Move.IntSet(0, 2), Move.IntSet(1, 0))
        val chain = sink.list.filterIsInstance<Move.Compound>().firstOrNull { it.parts == expected }
        assertTrue(chain != null, "the directed repair chain $expected must be emitted (got ${sink.list})")
        assertEquals(costBefore, state.cost, "cost must be restored")
        assertEquals(stepBefore, state.step, "step must be restored")
        assertEquals(0, state.assignment.intValue(0), "x0 must be restored")
        assertEquals(2, state.assignment.intValue(1), "x1 must be restored")
        state.apply(chain)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `reused chain pools should respect a newly frozen variable`() {
        val state = stateAt(chainProblem(), intArrayOf(0, 2))
        state.proposeRepairChains(seedFactor = 0, maxDepth = 4, firstMoveCap = 4, sink = MoveSink())
        state.assumptions = Assumptions(ints = mapOf(1 to 2))

        val emitted = state.proposeRepairChains(seedFactor = 0, maxDepth = 4, firstMoveCap = 4, sink = MoveSink())

        assertEquals(0, emitted)
    }
}
