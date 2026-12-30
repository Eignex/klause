package com.eignex.klause.propagation.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.Sort
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SortPropagatorTest {

    private fun sortProblem(domains: Array<IntDomain>): Problem {
        val n = domains.size / 2
        return intProblem(Sort(xs = IntArray(n) { it }, ys = IntArray(n) { n + it }), *domains)
    }

    @Test
    fun `sort preserves feasible tuples with the minimum signed lower bound`() {
        val problem = sortProblem(arrayOf(
            IntDomain(Long.MIN_VALUE, 1),
            IntDomain(1, 1),
            IntDomain(Long.MIN_VALUE, 0),
            IntDomain(0, 1),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(1L, state.intDomains[3].min)
    }

    @Test
    fun `sort should preserve both restored bounds after a branch splits a component`() {
        val problem = sortProblem(arrayOf(
            IntDomain(0, 10), IntDomain(0, 2), IntDomain(8, 10),
            IntDomain(0, 2), IntDomain(0, 10), IntDomain(8, 10),
        ))
        val state = rootPropagatedState(problem)
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMin(4, 4) && state.tightenIntMax(4, 6))
        check(state.runToFixpoint(allFactors = false) == null)
        check(state.intDomains[0] == IntDomain(4, 6))

        state.undoTo(root)

        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(IntDomain(0, 10), state.intDomains[0])
    }

    @Test
    fun `search should enumerate each input and its sorted output once`() {
        val problem = sortProblem(arrayOf(
            IntDomain(0, 2), IntDomain(0, 1), IntDomain(3, 3),
            IntDomain(0, 1), IntDomain(1, 2), IntDomain(3, 3),
        ))
        val params = BacktrackParams(randomSeed = 0, maxDecisions = 32)

        val outcomes = BacktrackSolver(problem.bake()).enumerationOutcomes(params).use { it.toList() }

        assertFalse(assertIs<SearchOutcome.Exhausted>(outcomes.last()).indeterminate)
        val models = outcomes.dropLast(1).map { assertIs<SearchOutcome.Found>(it).sample.ints.toList() }
        val expected = setOf(
            listOf(0L, 1L, 3L, 0L, 1L, 3L),
            listOf(1L, 0L, 3L, 0L, 1L, 3L),
            listOf(1L, 1L, 3L, 1L, 1L, 3L),
            listOf(2L, 0L, 3L, 0L, 2L, 3L),
            listOf(2L, 1L, 3L, 1L, 2L, 3L),
        )
        assertEquals(expected.size, models.size)
        assertEquals(expected, models.toSet())
    }

    @Test
    fun `two searches sharing one propagator should keep independent per-search state`() {
        // One propagator instance serves concurrent searches, so its working state must live per search.
        val problem = intProblem(
            Sort(xs = intArrayOf(0, 1, 2), ys = intArrayOf(3, 4, 5)),
            IntDomain(1, 3),
            IntDomain(1, 3),
            IntDomain(1, 3),
            IntDomain(0, 9),
            IntDomain(0, 9),
            IntDomain(0, 9),
        )
        val prop = problem.propagators[0]

        val a = recordingState(problem)
        val b = recordingState(problem)
        for ((v, value) in listOf(0 to 3L, 1 to 1L, 2 to 2L)) check(a.setInt(v, value))
        for ((v, value) in listOf(0 to 3L, 1 to 3L, 2 to 3L)) check(b.setInt(v, value))

        a.currentFactor = 0
        b.currentFactor = 0
        assertTrue(prop.propagate(a, 0))
        assertTrue(prop.propagate(b, 0))
        assertTrue(prop.propagate(a, 0))

        assertEquals(listOf(1L, 2L, 3L), listOf(3, 4, 5).map { a.intDomains[it].min })
        assertEquals(listOf(1L, 2L, 3L), listOf(3, 4, 5).map { a.intDomains[it].max })
        assertEquals(listOf(3L, 3L, 3L), listOf(3, 4, 5).map { b.intDomains[it].min })

        val workA = assertNotNull(a.refPayload[0])
        val workB = assertNotNull(b.refPayload[0])
        assertTrue(workA !== workB)
    }

    @Test
    fun `sort deductions should be implied by their reasons under carved holes`() {
        val n = 3
        val problem = sortProblem(Array(2 * n) { IntDomain(0, 3) })
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "sort-deduction") { state ->
                state.tightenIntMax(0, 1) &&
                    state.tightenIntMax(1, 1) &&
                    state.excludeIntValue(2, 0) &&
                    state.excludeIntValue(4, 1)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "sort-conflict") { state ->
                state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.tightenIntMin(4, 2)
            },
        )
    }

    @Test
    fun `a sorted bound should cite only the values that rank below it`() {
        val problem = intProblem(
            Sort(xs = intArrayOf(0, 1, 2), ys = intArrayOf(3, 4, 5)),
            *Array(6) { IntDomain(0, 9) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 2) && state.tightenIntMax(1, 3) && state.excludeIntValue(2, 5))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.intMaxAntecedents[4])
        assertEquals(setOf(Triple(0, AtomKind.LE, 2L), Triple(1, AtomKind.LE, 3L)), cited.toSet())
    }

    @Test
    fun `sort preserves feasible values when a sorted upper bound snaps across a domain gap`() {
        val gapped = checkNotNull(IntDomain(0, 10).excludeValues(longArrayOf(3, 4, 5, 6, 7, 8, 9)))
        val problem = sortProblem(arrayOf(
            IntDomain(7, 7), IntDomain(0, 8), IntDomain(0, 9), IntDomain(6, 10),
            IntDomain(0, 10), gapped, IntDomain(0, 10), IntDomain(0, 10),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(6, 10), state.intDomains[3])
        assertEquals(IntDomain(0, 2), state.intDomains[1])
        assertEquals(IntDomain(0, 2), state.intDomains[2])
        assertEquals(IntDomain(0, 2), state.intDomains[4])
        assertEquals(IntDomain(6, 7), state.intDomains[6])
    }

    @Test
    fun `sort preserves feasible values when a sorted lower bound snaps across a domain gap`() {
        val gapped = checkNotNull(IntDomain(0, 10).excludeValues(longArrayOf(1, 2, 3, 4, 5, 6, 7)))
        val problem = sortProblem(arrayOf(
            IntDomain(3, 3), IntDomain(2, 10), IntDomain(1, 10), IntDomain(0, 4),
            IntDomain(0, 10), IntDomain(0, 10), gapped, IntDomain(0, 10),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(0, 4), state.intDomains[3])
        assertEquals(IntDomain(8, 10), state.intDomains[1])
        assertEquals(IntDomain(8, 10), state.intDomains[2])
        assertEquals(IntDomain(3, 4), state.intDomains[5])
        assertEquals(IntDomain(8, 10), state.intDomains[7])
    }

    @Test
    fun `sort rematches when a domain gap snap invalidates the matching without breaking monotonicity`() {
        val y1 = checkNotNull(IntDomain(0, 10).excludeValues(longArrayOf(3, 4, 5, 6, 7, 8, 9)))
        val y2 = checkNotNull(IntDomain(0, 10).excludeValues(longArrayOf(6, 7, 8, 9)))
        val problem = sortProblem(arrayOf(
            IntDomain(0, 1), IntDomain(6, 8), IntDomain(2, 9), IntDomain(3, 10),
            IntDomain(0, 1), y1, y2, IntDomain(0, 10),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(2, 2), state.intDomains[2])
        assertEquals(IntDomain(3, 5), state.intDomains[3])
        assertEquals(IntDomain(6, 8), state.intDomains[7])
    }

    @Test
    fun `sort deductions after a domain gap snap should be implied by their reasons`() {
        val problem = sortProblem(arrayOf(
            IntDomain(2, 2), IntDomain(0, 3), IntDomain(0, 4), IntDomain(1, 4),
            IntDomain(0, 3), IntDomain(0, 4), IntDomain(0, 4), IntDomain(2, 4),
        ))
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "sort-gap-snap") { state ->
                (1L..3L).all { state.excludeIntValue(5, it) }
            },
        )
    }

    @Test
    fun `sort with a shared variable should preserve solutions when an upper bound snaps across a gap`() {
        val a = checkNotNull(IntDomain(0, 3).excludeValue(1))
        val problem = intProblem(
            Sort(xs = intArrayOf(1, 0), ys = intArrayOf(0, 2)),
            a, IntDomain(0, 1), IntDomain(1, 2),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(0, 0), state.intDomains[0])
        assertEquals(IntDomain(1, 1), state.intDomains[1])
        assertEquals(IntDomain(1, 1), state.intDomains[2])
    }

    @Test
    fun `sort with a shared variable should preserve solutions when a lower bound snaps across a gap`() {
        val a = checkNotNull(IntDomain(0, 3).excludeValue(2))
        val problem = intProblem(
            Sort(xs = intArrayOf(1, 0), ys = intArrayOf(2, 0)),
            a, IntDomain(2, 3), IntDomain(1, 2),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(3, 3), state.intDomains[0])
        assertEquals(IntDomain(2, 2), state.intDomains[1])
        assertEquals(IntDomain(2, 2), state.intDomains[2])
    }

    @Test
    fun `sort upper gap snap with a shared variable should be implied by its reasons`() {
        val problem = intProblem(
            Sort(xs = intArrayOf(1, 0), ys = intArrayOf(0, 2)),
            IntDomain(0, 3), IntDomain(0, 3), IntDomain(1, 3),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "sort-aliased-upper") { state ->
                state.excludeIntValue(0, 1) && state.tightenIntMax(1, 1) && state.tightenIntMax(2, 2)
            },
        )
    }

    @Test
    fun `sort lower gap snap with a shared variable should be implied by its reasons`() {
        val problem = intProblem(
            Sort(xs = intArrayOf(1, 0), ys = intArrayOf(2, 0)),
            IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 2),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "sort-aliased-lower") { state ->
                state.excludeIntValue(0, 2) && state.tightenIntMin(1, 2) && state.tightenIntMin(2, 1)
            },
        )
    }
}
