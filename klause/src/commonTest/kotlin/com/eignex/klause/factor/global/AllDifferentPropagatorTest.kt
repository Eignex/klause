package com.eignex.klause.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.undoTo
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AllDifferentPropagatorTest {

    @Test
    fun `matching should rebuild equal length rows for different value universes`() {
        val problem = Problem(
            0, 6,
            arrayOf(
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2),
                IntDomain(8, 9), IntDomain(8, 9), IntDomain(7, 9),
            ),
            arrayOf(AllDifferent(intArrayOf(0, 1, 2)), AllDifferent(intArrayOf(3, 4, 5))),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))

        state.currentFactor = 1
        assertTrue(state.factorAt(1).propagate(state, 1))
        assertEquals(7L, state.intDomains[5].max)
    }

    @Test
    fun `endpoint bounds filtering should remove fixed clashes without overflowing`() {
        for (endpoint in listOf(Long.MIN_VALUE, Long.MAX_VALUE)) {
            val problem = Problem(
                0, 2, arrayOf(IntDomain(endpoint, endpoint), IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)),
                arrayOf(AllDifferent(intArrayOf(0, 1), boundsConsistent = true)),
            )
            val state = PropagationState(problem, Assumptions.None)
            state.currentFactor = 0

            assertTrue(problem.propagators[0].propagate(state, 0))
            assertFalse(endpoint in state.intDomains[1])
        }
    }

    @Test
    fun `wide excepted globals should reject a repeated fixed nonexcepted value`() {
        val problem = Problem(
            0, 3, arrayOf(IntDomain(1, 1), IntDomain(1, 1), IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)),
            arrayOf(AllDifferent(intArrayOf(0, 1, 2), exceptSet = longArrayOf(0))),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertFalse(problem.propagators[0].propagate(state, 0))
    }

    @Test
    fun `hall interval should prune the bounds of other vars`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3), domainMin = 0, domainSize = 6)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(
                IntDomain(1, 3),
                IntDomain(1, 3),
                IntDomain(1, 3),
                IntDomain(2, 5),
            ),
            factors = arrayOf<Factor>(factor),
        )
        val session = PropagationSession(problem)
        val v3Domain = session.intDomain(3)
        assertEquals(4, v3Domain.min, "$v3Domain")
        assertEquals(5, v3Domain.max, "$v3Domain")
    }

    @Test
    fun `hall interval should detect pigeonhole infeasibility`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3), domainMin = 0, domainSize = 4)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3)),
            factors = arrayOf<Factor>(factor),
        )
        val baked = problem.propagate()
        assertTrue(baked is PropagationResult.Unsat, "$baked")
    }

    @Test
    fun `hall interval with a spanning intruder should punch every interior value`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3), domainMin = 0, domainSize = 8)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(
                IntDomain(3, 5),
                IntDomain(3, 5),
                IntDomain(3, 5),
                IntDomain(1, 7),
            ),
            factors = arrayOf<Factor>(factor),
        )
        val session = PropagationSession(problem)
        val d3 = session.intDomain(3)
        assertEquals(1, d3.min)
        assertEquals(7, d3.max)
        for (h in 3..5) assertTrue(h.toLong() !in d3, "$h in $d3")
        for (k in intArrayOf(1, 2, 6, 7)) {
            assertTrue(k.toLong() in d3, "$k not in $d3")
        }
    }

    private fun stateWithAD(factor: AllDifferent, domains: Array<IntDomain>): PropagationState {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = domains.size,
            intDomains = domains,
            factors = arrayOf<Factor>(factor),
        )
        return PropagationState(problem, Assumptions.None)
    }

    @Test
    fun `a split matching component should prune each sibling independently`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3), boundsConsistent = false)
        val state = stateWithAD(factor, Array(4) { IntDomain(0, 3) })
        state.currentFactor = 0
        val projection = state.factorAt(0)
        check(projection.propagate(state, 0))
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1))
        check(projection.propagate(state, 0))
        state.undoLogging = true
        val split = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 0))
        check(projection.propagate(state, 0))
        assertEquals(1L, state.intDomains[1].min)

        state.undoTo(split)
        state.currentFactor = 0
        state.currentLevel = 1
        check(state.tightenIntMax(2, 2))

        assertTrue(projection.propagate(state, 0))
        assertEquals(3L, state.intDomains[3].min)
        assertEquals(0L, state.intDomains[1].min)
    }

    @Test
    fun `a non-contiguous Hall set should prune an interior value`() {
        val d01 = IntDomain(1, 3).excludeValue(2)
        val factor = AllDifferent(intArrayOf(0, 1, 2), domainMin = 1, domainSize = 3)
        val state = stateWithAD(factor, arrayOf(d01, d01, IntDomain(1, 3)))
        assertTrue(state.problem.propagators[0].propagate(state, factorId = 0))
        val d2 = state.intDomains[2]
        assertEquals(2, d2.min)
        assertEquals(2, d2.max)
    }

    private fun problemOf(factor: Factor, vararg domains: IntDomain) = Problem(
        numBoolVars = 0,
        numIntVars = domains.size,
        intDomains = arrayOf(*domains),
        factors = arrayOf(factor),
    )

    private fun failPinnedPair(state: PropagationState, a: Int, b: Int, value: Long): Boolean {
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(a, value) && state.tightenIntMax(a, value)) { "pin $a failed" }
        check(state.tightenIntMin(b, value) && state.tightenIntMax(b, value)) { "pin $b failed" }
        return state.problem.propagators[0].propagate(state, 0)
    }

    @Test
    fun `interleaved sessions should keep independent alldifferent conflict reasons`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2), domainMin = 0, domainSize = 10)
        val problem = problemOf(factor, IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9))

        val control = PropagationState(problem, Assumptions.None)
        assertFalse(failPinnedPair(control, a = 0, b = 1, value = 3))
        val controlReason = problem.propagators[0].conflictReason(control, 0)

        val a = PropagationState(problem, Assumptions.None)
        assertFalse(failPinnedPair(a, a = 0, b = 1, value = 3))
        val b = PropagationState(problem, Assumptions.None)
        assertFalse(failPinnedPair(b, a = 1, b = 2, value = 7))
        val interleavedReason = problem.propagators[0].conflictReason(a, 0)

        assertContentEquals(controlReason, interleavedReason)
    }

    @Test
    fun `a matching prune should cite only how its hall set is confined`() {
        val (state, problem) = alldiffAfter(boundsConsistent = false)

        val cited = citedBounds(state, problem, 2)

        assertEquals(
            setOf(Triple(0, AtomKind.LE, 1L), Triple(1, AtomKind.LE, 1L), Triple(2, AtomKind.GE, 1L)),
            cited,
        )
    }

    @Test
    fun `a bounds-consistent move should cite only the hall interval it crossed`() {
        val (state, problem) = alldiffAfter(boundsConsistent = true)

        val cited = citedBounds(state, problem, 2)

        assertEquals(setOf(Triple(0, AtomKind.LE, 1L), Triple(1, AtomKind.LE, 1L)), cited)
    }

    private fun alldiffAfter(boundsConsistent: Boolean): Pair<PropagationState, Problem> {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(0, 5) },
            factors = arrayOf<Factor>(
                AllDifferent(IntArray(4) { it }, domainMin = 0, domainSize = 6, boundsConsistent = boundsConsistent),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.excludeIntValue(3, 4))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))
        return state to problem
    }

    private fun citedBounds(state: PropagationState, problem: Problem, v: Int) =
        state.reasonOf(state.intMinAntecedents[v])!!.map { lit ->
            val atom = Lit.variable(lit) - problem.numBoolVars
            Triple(state.atoms.intVar[atom], state.atoms.kind[atom], state.atoms.threshold[atom])
        }.toSet()

    @Test
    fun `alldifferent matching deductions should be implied by their reasons under carved holes`() {
        val rng = Random(0xAD01)
        repeat(2) { iter ->
            val n = 4
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = n,
                intDomains = Array(n) { IntDomain(0, 4) },
                factors = arrayOf<Factor>(AllDifferent(IntArray(n) { it }, domainMin = 0, domainSize = 5)),
            )
            val hall = (0L..4L).shuffled(rng).take(2)
            val members = (0 until n).shuffled(rng).take(if (iter % 2 == 0) 2 else 3)
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "alldiff#$iter") { state ->
                members.all { v -> (0L..4L).filter { it !in hall }.all { state.excludeIntValue(v, it) } }
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }

    @Test
    fun `bounds-consistent alldifferent reasons should cover Hall deductions and conflicts`() {
        val rng = Random(0xAD02)
        repeat(2) { iter ->
            val n = 4
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = n,
                intDomains = Array(n) { IntDomain(0, 4) },
                factors = arrayOf<Factor>(
                    AllDifferent(IntArray(n) { it }, domainMin = 0, domainSize = 5, boundsConsistent = true),
                ),
            )
            val lo = rng.nextInt(3).toLong()
            val members = (0 until n).shuffled(rng).take(if (iter % 2 == 0) 2 else 3)
            val outside = (0 until n).first { it !in members }
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "alldiff-bounds#$iter") { state ->
                members.all { v ->
                    state.tightenIntMin(v, lo) && state.tightenIntMax(v, lo + 1)
                } && state.tightenIntMin(outside, lo)
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }

    @Test
    fun `alldifferent except zero deductions should be implied by their reasons under carved holes`() {
        val rng = Random(0xAD04)
        repeat(2) { iter ->
            val n = 4
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = n,
                intDomains = Array(n) { IntDomain(0, 4) },
                factors = arrayOf<Factor>(
                    AllDifferent(IntArray(n) { it }, domainMin = 0, domainSize = 5, exceptSet = longArrayOf(0)),
                ),
            )
            val hall = (1L..4L).shuffled(rng).take(2)
            val members = (0 until n).shuffled(rng).take(if (iter % 2 == 0) 2 else 3)
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "alldiff-except0#$iter") { state ->
                members.all { v -> (0L..4L).filter { it !in hall }.all { state.excludeIntValue(v, it) } }
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }

    @Test
    fun `broken matched edge repaired to a free value should merge newly cyclic components`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2), boundsConsistent = false)
        val state = stateWithAD(
            factor,
            arrayOf(IntDomain(1, 4).excludeValue(3), IntDomain(2, 3), IntDomain(3, 4)),
        )
        val propagator = state.factorAt(0)
        state.currentFactor = 0
        check(propagator.propagate(state, 0))

        state.undoLogging = true
        val mark = state.mark()
        state.currentLevel = 1
        // Removing 1 breaks x0's match and augments through free value 3, merging {x0,x1,x2,2,3,4} into one cycle.
        check(state.excludeIntValue(0, 1))
        assertTrue(propagator.propagate(state, 0))
        assertEquals(setOf(2L, 4L), setOf(2L, 4L).filter { it in state.intDomains[0] }.toSet())
        assertEquals(setOf(2L, 3L), setOf(2L, 3L).filter { it in state.intDomains[1] }.toSet())
        assertEquals(setOf(3L, 4L), setOf(3L, 4L).filter { it in state.intDomains[2] }.toSet())

        // A second narrowing inside the merged cycle must split it and force every remaining variable.
        check(state.tightenIntMax(0, 2))
        assertTrue(propagator.propagate(state, 0))
        assertEquals(3L, state.intDomains[1].min)
        assertEquals(3L, state.intDomains[1].max)
        assertEquals(4L, state.intDomains[2].min)
        assertEquals(4L, state.intDomains[2].max)

        // Backtracking restores the pre-repair matching and labels cleanly.
        state.undoTo(mark)
        state.currentLevel = 1
        state.currentFactor = 0
        check(state.tightenIntMax(1, 2))
        assertTrue(propagator.propagate(state, 0))
        assertEquals(1L, state.intDomains[0].min)
        assertEquals(4L, state.intDomains[0].max)
        assertFalse(2L in state.intDomains[0])
    }

    @Test
    fun `incremental matching repair should preserve GAC and Hall reasons across multiple broken edges`() {
        val factor = AllDifferent(IntArray(5) { it }, boundsConsistent = false)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 4) },
            factors = arrayOf<Factor>(factor),
        )
        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "alldiff-repair-multi") { state ->
            check(state.factorAt(0).propagate(state, 0))
            state.tightenIntMin(0, 3) && state.tightenIntMin(1, 3) && state.excludeIntValue(2, 2)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `incremental matching repair should report a sound Hall conflict when broken matches cannot be augmented`() {
        val factor = AllDifferent(IntArray(5) { it }, boundsConsistent = false)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 4) },
            factors = arrayOf<Factor>(factor),
        )
        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "alldiff-repair-conflict") { state ->
            check(state.factorAt(0).propagate(state, 0))
            state.tightenIntMin(0, 3) && state.tightenIntMin(1, 3) && state.tightenIntMin(2, 3)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }
}
