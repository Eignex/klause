package com.eignex.klause.factor.table

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.structural.StreamingKeySink
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lowering.Automaton
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.pipeline.solveSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class MddTest {

    private fun enumerate(mdd: Mdd, d0: IntDomain, d1: IntDomain): Set<List<Int>> {
        val problem = Problem(numBoolVars = 0, numIntVars = 2, intDomains = arrayOf(d0, d1), factors = arrayOf(mdd))
        val params = BacktrackParams(randomSeed = 1L, variableSelector = Vsids(), maxLearnedClauses = 1_000)
        return BacktrackSolver(
            problem.bake(),
        ).enumerate(params).take(100_000).map { it.ints.map { v -> v.toInt() } }.toHashSet()
    }

    @Test
    fun `streamed keys should match materialized keys for plain and weighted diagrams`() {
        val weighted = Mdd(
            seq = intArrayOf(1),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 8),
            transitions = longArrayOf(0, Long.MIN_VALUE, 0, -2, 0, Long.MAX_VALUE, 0, 5),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 0,
        )
        for (diagram in listOf(pairMdd(), weighted)) assertStreamedKeyMatches(diagram, diagram::writeStructuralKey)
    }

    @Test
    fun `a domain-dead state should be dropped while the diagram stays solution-equivalent`() {
        val d0 = IntDomain(1, 1)
        val d1 = IntDomain(1, 2)
        val r = pairMdd().structuralReduce(arrayOf(d0, d1))
        assertTrue(r is FactorReduction.Rewrite)
        val reduced = r.replacement.single() as Mdd
        assertTrue(reduced.numStatesPerLayer.sum() < pairMdd().numStatesPerLayer.sum())
        assertEquals(setOf(listOf(1, 2)), enumerate(reduced, d0, d1))
    }

    @Test
    fun `interval labeled diagram should accept wide ranges and prune outside intervals`() {
        val diagram = Mdd(
            seq = intArrayOf(0, 1),
            numStatesPerLayer = intArrayOf(1, 2, 1),
            layerStarts = intArrayOf(0, 6, 12),
            transitions = longArrayOf(
                0, -2147483648L, 0,
                0, 100L, 1,
                0, 10L, 0,
                1, 20L, 0,
            ),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 3,
            symbolHi = longArrayOf(2147483647L, 200L, 10L, 20L),
        )
        val problem = intProblem(diagram, IntDomain(0, 0), IntDomain(0, 30))
        val result =
            assertIs<SolveResult.Sat>(BacktrackSolver.source(problem).solveSample(BacktrackParams(randomSeed = 0L)))
        assertEquals(0L, result.assignment.intValue(0))
        assertEquals(10L, result.assignment.intValue(1))

        val decoded = intProblem(
            FactorCodecs.builtin.decodeFromJsonElement(FactorCodecs.builtin.encodeToJsonElement(diagram)),
            IntDomain(0, 0),
            IntDomain(0, 30),
        )
        val roundTripped =
            assertIs<SolveResult.Sat>(BacktrackSolver.source(decoded).solveSample(BacktrackParams(randomSeed = 0L)))
        assertEquals(0L, roundTripped.assignment.intValue(0))
        assertEquals(10L, roundTripped.assignment.intValue(1))

        assertStreamedKeyMatches(diagram, diagram::writeStructuralKey)
    }

    @Test
    fun `interval labeled diagram should prune gaps and refute conflicting wide domains under CDCL and local search`() {
        val diagram = Mdd(
            seq = intArrayOf(0, 1),
            numStatesPerLayer = intArrayOf(1, 1, 1),
            layerStarts = intArrayOf(0, 6, 9),
            transitions = longArrayOf(
                0, -2147483648L, 0,
                0, 1L, 0,
                0, 5L, 0,
            ),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 3,
            symbolHi = longArrayOf(-1L, 2147483647L, 5L),
        )
        val unsat = intProblem(diagram, IntDomain(0, 0), IntDomain(5, 5))
        assertIs<SolveResult.Unsat>(BacktrackSolver.source(unsat).solveSample(BacktrackParams(randomSeed = 0L)))

        val sat = intProblem(diagram, IntDomain(-2147483648L, 2147483647L), IntDomain(5, 5))
        val ls = assertIs<SolveResult.Sat>(
            LocalSearchSolver(sat.bake()).solve(LocalSearchParams(maxFlips = 200L, randomSeed = 1L)),
        )
        assertTrue(ls.assignment.intValue(0) != 0L)
        assertEquals(5L, ls.assignment.intValue(1))
    }

    @Test
    fun `flatzinc mdd with full 32 bit range label should accept zero without expanding`() {
        val inlineModel = """
            var 0..0: x;
            constraint fzn_mdd([x], 1, [1], 1, [1], [-2147483648..2147483647], [0]);
            solve satisfy;
        """.trimIndent()
        val paramModel = """
            array [1..1] of set of int: labels = [-2147483648..2147483647];
            var 0..0: x;
            constraint fzn_mdd([x], 1, [1], 1, [1], labels, [0]);
            solve satisfy;
        """.trimIndent()
        for (source in listOf(inlineModel, paramModel)) {
            val program = parseFlatZinc(source)
            val mdd = program.problem.factors.filterIsInstance<Mdd>().single()
            assertEquals(1, mdd.transitions.size / mdd.recordStride)
            val sat = assertIs<SolveResult.Sat>(BacktrackSolver.source(program.problem)
                .solveSample(BacktrackParams(randomSeed = 0L)))
            assertEquals(0L, sat.assignment.intValue(program.intVarsByName.getValue("x")))
        }
    }

    @Test
    fun `interval labeled diagram enumeration and cost bounds should match exact solutions under learning`() {
        // Accepts (x, y) where (x in 1..3 && y in 4..5, cost 3) or (x in 5..6 && y in 1..2, cost 7).
        val costMdd = Mdd(
            seq = intArrayOf(0, 1),
            numStatesPerLayer = intArrayOf(1, 2, 1),
            layerStarts = intArrayOf(0, 8, 16),
            transitions = longArrayOf(
                0, 1L, 0, 1L,
                0, 5L, 1, 3L,
                0, 4L, 0, 2L,
                1, 1L, 0, 4L,
            ),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 2,
            symbolHi = longArrayOf(3L, 6L, 5L, 2L),
        )
        val problem = intProblem(costMdd, IntDomain(0, 7), IntDomain(0, 6), IntDomain(0, 10))
        val params = BacktrackParams(randomSeed = 1L, variableSelector = Vsids(), maxLearnedClauses = 1_000)
        val solutions = BacktrackSolver(problem.bake()).enumerate(params)
            .map { Triple(it.intValue(0), it.intValue(1), it.intValue(2)) }
            .toSet()
        val expected = buildSet {
            for (x in 1L..3L) for (y in 4L..5L) add(Triple(x, y, 3L))
            for (x in 5L..6L) for (y in 1L..2L) add(Triple(x, y, 7L))
        }
        assertEquals(expected, solutions)
    }

    @Test
    fun `interval mdd explanation should cite excluded values from an unexplained survivor restriction`() {
        // Accepts (x in 1..2, y = 1) or (x in {0, 3}, y = 0).
        val diagram = Mdd(
            seq = intArrayOf(0, 1),
            numStatesPerLayer = intArrayOf(1, 2, 1),
            layerStarts = intArrayOf(0, 9, 15),
            transitions = longArrayOf(
                0, 1L, 0,
                0, 0L, 1,
                0, 3L, 1,
                0, 1L, 0,
                1, 0L, 0,
            ),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 3,
            symbolHi = longArrayOf(2L, 0L, 3L, 1L, 0L),
        )
        val problem = intProblem(diagram, IntDomain(0, 3), IntDomain(0, 1))
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.runToFixpoint(allFactors = true) == null)
        assertEquals(1L, state.intDomains[1].max)
        state.undoLogging = true
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        assertTrue(state.restrictIntToSurvivors(0, longArrayOf(0L, 3L), antecedents = null))
        assertTrue(state.runToFixpoint(allFactors = false) == null)
        assertEquals(0L, state.intDomains[1].max)
        val reason = state.reasonOf(state.intMaxAntecedents[1])
        assertEquals(2, reason?.size)
    }

    @Test
    fun `structural reduction should drop dead states beyond 100000 transitions`() {
        val deadTransitions = 100_001
        val layer0Records = 1 + deadTransitions
        val transitions = LongArray((layer0Records + 2) * 3)
        // Live path: state 0 --(1)--> state 0 --(2)--> state 0.
        transitions[0] = 0L
        transitions[1] = 1L
        transitions[2] = 0L
        // Dead transitions: state 0 --(5)--> state 1.
        for (k in 1 until layer0Records) {
            val base = k * 3
            transitions[base] = 0L
            transitions[base + 1] = 5L
            transitions[base + 2] = 1L
        }
        val layer1Start = layer0Records * 3
        transitions[layer1Start] = 0L
        transitions[layer1Start + 1] = 2L
        transitions[layer1Start + 2] = 0L
        transitions[layer1Start + 3] = 1L
        transitions[layer1Start + 4] = 2L
        transitions[layer1Start + 5] = 0L

        val diagram = Mdd(
            seq = intArrayOf(0, 1),
            numStatesPerLayer = intArrayOf(1, 2, 1),
            layerStarts = intArrayOf(0, layer1Start, transitions.size),
            transitions = transitions,
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 3,
        )
        val domains = arrayOf(IntDomain(1, 1), IntDomain(2, 2))

        val reduced = assertIs<FactorReduction.Rewrite>(diagram.structuralReduce(domains))
        val out = reduced.replacement.single() as Mdd
        assertEquals(1, out.numStatesPerLayer[1])
        assertEquals(2, out.transitions.size / out.recordStride)

        assertEquals(FactorReduction.Unchanged, diagram.structuralReduce(domains, ExecutionControl { true }))
    }

    @Test
    fun `relabelling an ordered diagram by its value symmetry should keep its key`() {
        val diagram = Automaton(1, longArrayOf(0, 1, 0, 0, 2, 0), 0, intArrayOf(0)).toMdd(intArrayOf(0, 1))

        val relabelled = diagram.remapValues { 3L - it }

        assertEquals(diagram.structuralKey(), relabelled?.structuralKey())
    }

    @Test
    fun `cost mdd value relabelling should decline swaps because the cost column is separate`() {
        val diagram = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 4),
            transitions = longArrayOf(0, 0, 0, 2),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val swap = { v: Long ->
            when (v) {
                1L -> 2L
                2L -> 1L
                else -> v
            }
        }

        val relabelled = diagram.remapValues(swap)

        assertEquals(null, relabelled)
    }
}

// Accepts exactly (1, 2) and (2, 1).
internal fun pairMdd() = Mdd(
    seq = intArrayOf(0, 1),
    numStatesPerLayer = intArrayOf(1, 2, 1),
    layerStarts = intArrayOf(0, 6, 12),
    transitions = longArrayOf(
        0, 1, 0, 0, 2, 1,
        0, 2, 0, 1, 1, 0,
    ),
    initial = 0,
    accepting = intArrayOf(0),
    recordStride = 3,
)

internal fun assertStreamedKeyMatches(factor: Factor, writeKey: (StreamingKeySink) -> Unit) {
    val streamed = mutableListOf<Long>()
    val materialized = mutableListOf<Long>()

    writeKey(StreamingKeySink { streamed.add(it) })
    factor.structuralKey().writeTo { materialized.add(it) }

    assertEquals(materialized, streamed)
}
