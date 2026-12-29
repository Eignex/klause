package com.eignex.klause.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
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
        val state = PropagationState(problem.bake())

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

        val state = PropagationState(compiled.problem.bake())
        assertNull(state.runToFixpoint(allFactors = true))
        val aId = compiled.intVarsByName.getValue("a")
        assertEquals(IntDomain(1, 1), state.intDomains[aId])
    }

    @Test
    fun `multi step chain should propagate forward upper bounds and backward forced steps together`() {
        val d0 = IntDomain(0, 4)
        val d1 = IntDomain(0, 4).excludeValue(1).excludeValue(3).excludeValue(4) // {0, 2}
        val d2 = IntDomain(0, 4).excludeValue(1).excludeValue(2).excludeValue(4) // {0, 3}
        val d3 = IntDomain(0, 4).excludeValue(1).excludeValue(2) // {0, 3, 4}
        val d4 = IntDomain(4, 4)
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3, 4), intArrayOf(0, 1, 2, 3, 4)),
            d0,
            d1,
            d2,
            d3,
            d4,
        )
        val state = PropagationState(problem.bake())

        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        assertEquals(IntDomain(2, 2), state.intDomains[1])
        assertEquals(d2, state.intDomains[2])
        assertEquals(d3, state.intDomains[3])
    }

    @Test
    fun `non singleton tail subset domain should force earlier chain values without fixing itself`() {
        val d0 = IntDomain(0, 1)
        val d1 = IntDomain(2, 3)
        val d2 = IntDomain(0, 4)
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3, 4), intArrayOf(0, 1, 2)),
            d0,
            d1,
            d2,
        )
        val state = PropagationState(problem.bake())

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
        val state = PropagationState(problem.bake())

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
    fun `repeated variables in sequence should not count as distinct first occurrences`() {
        val unsat = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 0, 1)),
            IntDomain(0, 2),
            IntDomain(3, 3),
        )
        val unsatState = PropagationState(unsat.bake())
        assertTrue(unsatState.runToFixpoint(allFactors = true) != null)

        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 0, 2)),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        assertEnumerationMatchesOracle(problem, longArrayOf(1, 2, 3), intArrayOf(0, 1, 0, 2), covered = false)
    }

    @Test
    fun `duplicate values in chain should forbid cyclic suffix while keeping valid prefix`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(0, 1, 2, 1), intArrayOf(0, 1, 2)),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        val state = PropagationState(problem.bake())
        assertNull(state.runToFixpoint(allFactors = true))
        for (i in 0 until 3) {
            assertTrue(0L in state.intDomains[i])
            assertFalse(1L in state.intDomains[i])
            assertFalse(2L in state.intDomains[i])
            assertTrue(3L in state.intDomains[i])
        }

        val coveredDuplicate = intProblem(
            ValuePrecedeChain(longArrayOf(0, 1, 1), intArrayOf(0, 1, 2), covered = true),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
        )
        assertTrue(PropagationState(coveredDuplicate.bake()).runToFixpoint(allFactors = true) != null)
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
        val state = PropagationState(problem.bake())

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

        val state = PropagationState(parsed.problem.bake())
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
    fun `forward and backward deductions and conflicts should be implied by their reasons`() {
        // Non-contiguous values (exercises hole exclusions and forward/backward pinning).
        val nonContig = intProblem(
            ValuePrecedeChain(longArrayOf(1, 3, 5), intArrayOf(0, 1, 2, 3)),
            *Array(4) { IntDomain(0, 6) },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(nonContig, "chain-forward-pin") { state ->
                state.excludeIntValue(1, 1) && state.excludeIntValue(2, 1) && state.setInt(3, 5)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(nonContig, "chain-conflict") { state ->
                state.excludeIntValue(0, 1) && state.excludeIntValue(1, 1) && state.setInt(2, 5)
            },
        )

        // Contiguous ascending with root upper bound strictly above chain tail.
        val ascWide = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3)),
            *Array(4) { IntDomain(0, 5) },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(ascWide, "chain-asc-ub") { state ->
                state.excludeIntValue(0, 1) && state.tightenIntMax(1, 3)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(ascWide, "chain-asc-lb") { state ->
                state.excludeIntValue(0, 1) && state.tightenIntMin(1, 2)
            },
        )

        // Contiguous descending with root bounds wider than chain.
        val descWide = intProblem(
            ValuePrecedeChain(longArrayOf(4, 3, 2), intArrayOf(0, 1, 2, 3)),
            *Array(4) { IntDomain(0, 6) },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(descWide, "chain-desc-lb") { state ->
                state.excludeIntValue(0, 4) && state.tightenIntMin(1, 2)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(descWide, "chain-desc-ub") { state ->
                state.excludeIntValue(0, 4) && state.tightenIntMax(1, 3)
            },
        )
    }

    @Test
    fun `non singleton subset anchor and covered reasons should be sound under carved holes`() {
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
                    state.excludeIntValue(1, 3) // leaves {2, 4} with interior hole 3
            },
        )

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
    fun `cdcl backtracking enumeration should match brute force oracle across chain variants`() {
        val uncovered = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3)),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        assertEnumerationMatchesOracle(uncovered, longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = false)

        val covered = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        assertEnumerationMatchesOracle(covered, longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true)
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
        val state = PropagationState(problem.bake())
        assertNull(state.runToFixpoint(allFactors = true, cancellation = interruptControl))
        assertTrue(state.runCancelled)

        // Resuming without cancellation completes full GAC propagation.
        state.runCancelled = false
        assertNull(state.runToFixpoint(allFactors = true))
        for (i in 0 until n) {
            assertEquals(IntDomain(i.toLong() + 1L, i.toLong() + 1L), state.intDomains[i])
        }
    }

    private fun assertEnumerationMatchesOracle(
        problem: com.eignex.klause.ir.Problem,
        values: LongArray,
        xs: IntArray,
        covered: Boolean,
    ) {
        val actual = BacktrackSolver(problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L))
            .map { s -> List(problem.numIntVars) { s.ints[it] } }
            .toSet()
        val expected = HashSet<List<Long>>()
        val current = LongArray(problem.numIntVars)
        fun walk(v: Int) {
            if (v == problem.numIntVars) {
                if (satisfiesChain(current, values, xs, covered)) expected.add(current.toList())
                return
            }
            val d = problem.intDomains[v]
            for (w in d.min..d.max) {
                if (w in d) {
                    current[v] = w
                    walk(v + 1)
                }
            }
        }
        walk(0)
        assertEquals(expected, actual)
    }

    private fun satisfiesChain(assignment: LongArray, values: LongArray, xs: IntArray, covered: Boolean): Boolean {
        val seq = LongArray(xs.size) { assignment[xs[it]] }
        for (r in 1 until values.size) {
            val s = values[r - 1]
            val t = values[r]
            var seenS = false
            for (w in seq) {
                if (w == t && !seenS) return false
                if (w == s) seenS = true
            }
        }
        if (covered) {
            for (target in values) {
                if (target !in seq) return false
            }
        }
        return true
    }
}
