package com.eignex.klause.propagation.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.setIntAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ValuePrecedeChainPropagatorTest {

    @Test
    fun `chain with ambiguous intermediate predecessor should deduce first value at root`() {
        val bDom = IntDomain(0, 2).excludeValue(1)
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3)),
            IntDomain(0, 1),
            bDom,
            bDom,
            IntDomain(3, 3),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        assertEquals(bDom, state.intDomains[1])
        assertEquals(bDom, state.intDomains[2])
        assertEquals(IntDomain(3, 3), state.intDomains[3])
    }

    @Test
    fun `flatzinc value precede chain should deduce forced predecessor as a single factor`() {
        val fzn = """
            var 0..1: a;
            var {0, 2}: b;
            var {0, 2}: c;
            constraint value_precede_chain_int([1, 2, 3], [a, b, c, 3]);
            solve satisfy;
        """.trimIndent()
        val compiled = parseFlatZinc(fzn)
        val chains = compiled.problem.factors.filterIsInstance<ValuePrecedeChain>()
        assertEquals(1, chains.size)

        val state = PropagationState(compiled.problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        val aId = compiled.intVarsByName.getValue("a")
        assertEquals(IntDomain(1, 1), state.intDomains[aId])
    }

    @Test
    fun `multi step chain should propagate forward upper bounds and backward forced steps together`() {
        val d0 = IntDomain(0, 4)
        val d1 = IntDomain(0, 4).excludeValue(1).excludeValue(3).excludeValue(4)
        val d2 = IntDomain(0, 4).excludeValue(1).excludeValue(2).excludeValue(4)
        val d3 = IntDomain(0, 4).excludeValue(1).excludeValue(2)
        val d4 = IntDomain(4, 4)
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3, 4), intArrayOf(0, 1, 2, 3, 4)),
            d0,
            d1,
            d2,
            d3,
            d4,
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        assertEquals(IntDomain(2, 2), state.intDomains[1])
        assertEquals(d2, state.intDomains[2])
        assertEquals(d3, state.intDomains[3])
    }

    @Test
    fun `non singleton tail subset domain should force earlier chain values without fixing itself`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3, 4), intArrayOf(0, 1, 2)),
            IntDomain(0, 1),
            IntDomain(2, 3),
            IntDomain(0, 4),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        assertEquals(IntDomain(2, 2), state.intDomains[1])
        assertEquals(IntDomain(0, 3), state.intDomains[2])
    }

    @Test
    fun `values outside the chain and extreme long values should be preserved`() {
        val lo = Long.MIN_VALUE
        val hi = Long.MAX_VALUE
        val d = IntDomain(lo, hi)
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(lo, 0L, hi), intArrayOf(0, 1, 2)),
            d,
            d,
            d,
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))
        assertTrue(lo in state.intDomains[0])
        assertFalse(0L in state.intDomains[0])
        assertFalse(hi in state.intDomains[0])
        assertTrue(1L in state.intDomains[0])
        assertTrue(0L in state.intDomains[1])
        assertFalse(hi in state.intDomains[1])
        assertTrue(hi in state.intDomains[2])
    }

    @Test
    fun `repeated variables in sequence should fail at root when too few distinct variables precede tail`() {
        val unsat = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 0, 1)),
            IntDomain(0, 2),
            IntDomain(3, 3),
        )
        val unsatState = PropagationState(unsat, Assumptions.None)

        assertTrue(unsatState.runToFixpoint(allFactors = true) != null)
    }

    @Test
    fun `repeated variables in sequence should keep first occurrence semantics during search`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(3, 3)),
            factors = listOf(ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 0, 2))),
        )

        val result = assertIs<SolveResult.Sat>(
            BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(listOf(1L, 2L, 3L), List(3) { result.assignment.ints[it] })
    }

    @Test
    fun `duplicate values in uncovered chain should forbid cyclic suffix while keeping valid prefix`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(0, 1, 2, 1), intArrayOf(0, 1, 2)),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))
        for (i in 0 until 3) {
            assertTrue(0L in state.intDomains[i])
            assertFalse(1L in state.intDomains[i])
            assertFalse(2L in state.intDomains[i])
            assertTrue(3L in state.intDomains[i])
        }
    }

    @Test
    fun `duplicate values in covered chain should be unsatisfiable at root`() {
        val coveredDuplicate = intProblem(
            ValuePrecedeChain(longArrayOf(0, 1, 1), intArrayOf(0, 1, 2), covered = true),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
        )
        val state = PropagationState(coveredDuplicate, Assumptions.None)

        assertTrue(state.runToFixpoint(allFactors = true) != null)
    }

    @Test
    fun `covered chain should force prefix even when last value has multiple candidate positions`() {
        val aDom = IntDomain(0, 1)
        val bDom = IntDomain(0, 2).excludeValue(1)
        val cDom = IntDomain(0, 3).excludeValue(1).excludeValue(2)
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            aDom,
            bDom,
            cDom,
            cDom,
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        assertEquals(IntDomain(2, 2), state.intDomains[1])
        assertEquals(cDom, state.intDomains[2])
        assertEquals(cDom, state.intDomains[3])
    }

    @Test
    fun `xcsp3 covered precedence should propagate as a single chain and match all solutions`() {
        val xml = """
            <instance format="XCSP3" type="CSP">
              <variables>
                <var id="a">0..1</var>
                <var id="b">0 2</var>
                <var id="c">0 3</var>
                <var id="d">0 3</var>
              </variables>
              <constraints>
                <precedence covered="true"><list>a b c d</list><values>1 2 3</values></precedence>
              </constraints>
            </instance>
        """.trimIndent()
        val parsed = Xcsp3.parse(xml)
        val chains = parsed.problem.factors.filterIsInstance<ValuePrecedeChain>()
        assertEquals(1, chains.size)
        assertTrue(chains.single().covered)

        val state = PropagationState(parsed.problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        assertEquals(IntDomain(2, 2), state.intDomains[1])

        val found = BacktrackSolver(parsed.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L))
            .map { s -> listOf(s.ints[0], s.ints[1], s.ints[2], s.ints[3]) }
            .toSet()
        assertEquals(
            setOf(
                listOf(1L, 2L, 0L, 3L),
                listOf(1L, 2L, 3L, 0L),
                listOf(1L, 2L, 3L, 3L),
            ),
            found,
        )
    }

    @Test
    fun `pinning deduction reason should be implied over non contiguous chain`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 3, 5), intArrayOf(0, 1, 2, 3)),
            *Array(4) { IntDomain(0, 6) },
        )

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "chain-forward-pin") { state ->
                state.excludeIntValue(1, 1) && state.excludeIntValue(2, 1) && state.setInt(3, 5)
            },
        )
    }

    @Test
    fun `conflict reason should be implied when chain prefix cannot reach forced tail`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 3, 5), intArrayOf(0, 1, 2, 3)),
            *Array(4) { IntDomain(0, 6) },
        )

        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "chain-conflict") { state ->
                state.excludeIntValue(0, 1) && state.excludeIntValue(1, 1) && state.setInt(2, 5)
            },
        )
    }

    @Test
    fun `contiguous bound tightening reasons should be implied across directions and ends`() {
        val variants: List<Triple<String, LongArray, (PropagationState) -> Boolean>> = listOf(
            Triple("asc-ub", longArrayOf(1, 2, 3)) { state ->
                state.excludeIntValue(0, 1) && state.tightenIntMax(1, 3)
            },
            Triple("asc-lb", longArrayOf(1, 2, 3)) { state ->
                state.excludeIntValue(0, 1) && state.tightenIntMin(1, 2)
            },
            Triple("desc-lb", longArrayOf(4, 3, 2)) { state ->
                state.excludeIntValue(0, 4) && state.tightenIntMin(1, 2)
            },
            Triple("desc-ub", longArrayOf(4, 3, 2)) { state ->
                state.excludeIntValue(0, 4) && state.tightenIntMax(1, 3)
            },
        )
        for ((label, values, narrow) in variants) {
            val problem = intProblem(
                ValuePrecedeChain(values, intArrayOf(0, 1, 2, 3)),
                *Array(4) { IntDomain(0, 6) },
            )
            assertEquals(
                Outcome.DEDUCTION,
                PropagationReasonOracle.assertReasonsImply(problem, label, narrow = narrow),
                label,
            )
        }
    }

    @Test
    fun `non singleton subset anchor reason should be implied under carved holes`() {
        val subsetAnchor = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3, 4), intArrayOf(0, 1, 2)),
            IntDomain(0, 4),
            IntDomain(0, 4),
            IntDomain(0, 4),
        )

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(subsetAnchor, "chain-subset-anchor") { state ->
                state.excludeIntValue(1, 0) &&
                    state.excludeIntValue(1, 1) &&
                    state.excludeIntValue(1, 3)
            },
        )
    }

    @Test
    fun `covered deduction reason should be implied when only one position can supply first value`() {
        val coveredProblem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            *Array(4) { IntDomain(0, 3) },
        )

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(coveredProblem, "chain-covered-deduction") { state ->
                state.excludeIntValue(1, 1) && state.excludeIntValue(2, 1) && state.excludeIntValue(3, 1)
            },
        )
    }

    @Test
    fun `covered conflict reason should be implied when remaining suffix cannot cover chain`() {
        val coveredProblem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            *Array(4) { IntDomain(0, 3) },
        )

        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(coveredProblem, "chain-covered-conflict") { state ->
                state.excludeIntValue(0, 1) &&
                    state.excludeIntValue(1, 1) &&
                    state.excludeIntValue(2, 2)
            },
        )
    }

    @Test
    fun `forward pruning should cite only non advancing positions`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 3, 5), intArrayOf(0, 1, 2, 3)),
            *Array(4) { IntDomain(0, 6) },
        )
        val state = recordingState(problem, level = 1)
        check(state.excludeIntValue(1, 3) && state.excludeIntValue(3, 0))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.holeReasonFor(2, 5))
        assertEquals(listOf(Triple(1, AtomKind.EQ, 3L)), cited)
    }

    @Test
    fun `cdcl backtracking with conflicts should refute unsatisfiable covered chain`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 4) },
            factors = listOf(
                ValuePrecedeChain(longArrayOf(1, 2, 3, 4), intArrayOf(0, 1, 2, 3, 4), covered = true),
                AllDifferent(intArrayOf(0, 1, 2, 3, 4)),
                // Every covered permutation puts (x1, x2) in {(1, 2), (0, 2), (2, 0), (2, 3)}, never summing to 4.
                Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.EQ, 4),
            ),
        )
        val rootState = PropagationState(problem, Assumptions.None)
        assertNull(rootState.runToFixpoint(allFactors = true))
        assertFalse(rootState.intDomains[1].isFixed)

        val result = assertIs<SolveResult.Unsat>(
            BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertTrue(result.stats.search.fails.sum > 0.0)
    }

    @Test
    fun `backtracking should restore reversible tail pruning watermark across sibling branches`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 3, 5), intArrayOf(0, 1, 2)),
            *Array(3) { IntDomain(0, 6) },
        )
        val state = rootPropagatedState(problem)
        assertTrue(3L in state.intDomains[1])
        val mark = state.mark()

        assertTrue(state.setIntAsDecision(0, 0))
        assertNull(state.runToFixpoint(allFactors = false))
        assertFalse(3L in state.intDomains[1])

        state.undoTo(mark)
        assertTrue(3L in state.intDomains[1])

        assertTrue(state.setIntAsDecision(0, 2))
        assertNull(state.runToFixpoint(allFactors = false))
        assertFalse(3L in state.intDomains[1])
    }

    @Test
    fun `large contiguous chain should propagate in linear time and respect cancellation`() {
        val n = 400
        val values = LongArray(n) { it.toLong() + 1L }
        val xs = IntArray(n) { it }
        val domains = Array(n) { IntDomain(0L, n.toLong()) }
        domains[n - 1] = IntDomain(n.toLong(), n.toLong())
        val problem = intProblem(ValuePrecedeChain(values, xs), *domains)

        var polls = 0
        val interruptControl = ExecutionControl(Cancellation { ++polls >= 3 })
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true, cancellation = interruptControl))
        assertTrue(state.runCancelled)

        state.runCancelled = false
        assertNull(state.runToFixpoint(allFactors = true))
        for (i in 0 until n) {
            assertEquals(IntDomain(i.toLong() + 1L, i.toLong() + 1L), state.intDomains[i])
        }
    }
}
