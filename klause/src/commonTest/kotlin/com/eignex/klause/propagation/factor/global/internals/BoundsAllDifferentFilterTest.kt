package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BoundsAllDifferentFilterTest {

    @Test
    fun `bounds conflict recovery should return a tight overfull subset across interval layouts`() {
        val cases = listOf(
            // Single overfull interval with an unrelated wide variable.
            Triple(
                "single",
                arrayOf(IntDomain(1, 2), IntDomain(1, 2), IntDomain(1, 2), IntDomain(10, 20)),
                setOf(0, 1, 2),
            ),
            // Full Hall interval [0, 1] immediately adjacent to overfull [2, 3].
            Triple(
                "adjacent",
                arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(2, 3), IntDomain(2, 3), IntDomain(2, 3)),
                setOf(2, 3, 4),
            ),
            // Overlapping intervals where [1, 3] is overfull while [0, 5] spans it.
            Triple(
                "overlapping",
                arrayOf(IntDomain(0, 5), IntDomain(1, 2), IntDomain(1, 3), IntDomain(2, 3), IntDomain(2, 3)),
                setOf(1, 2, 3, 4),
            ),
            // Disjoint overfull intervals; the sweep isolates the smallest overfull upper bound [0, 1].
            Triple(
                "disjoint",
                arrayOf(
                    IntDomain(10, 11), IntDomain(10, 11),
                    IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1),
                    IntDomain(5, 6), IntDomain(5, 6), IntDomain(5, 6),
                ),
                setOf(2, 3, 4),
            ),
        )

        for ((label, domains, expected) in cases) {
            val vars = IntArray(domains.size) { it }
            val problem = intProblem(AllDifferent(vars, boundsConsistent = true), *domains)
            val state = PropagationState(problem, Assumptions.None)

            val conflict = assertIs<AllDifferentConflict.Hall>(boundsAllDifferentFilter(state, vars), label).vars

            assertEquals(expected, conflict.toSet(), label)
            val minLo = conflict.minOf { domains[it].min }
            val maxHi = conflict.maxOf { domains[it].max }
            assertTrue(conflict.size.toLong() > maxHi - minLo + 1, "$label: $conflict not overfull in [$minLo, $maxHi]")
        }

        // Compact 5^5 = 3,125 assignment space for exhaustive semantic conflict-reason verification.
        val oracleCases = listOf(
            "adjacent" to arrayOf(
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(2, 3), IntDomain(2, 3), IntDomain(2, 3),
            ),
            "overlapping" to arrayOf(
                IntDomain(0, 4), IntDomain(1, 2), IntDomain(1, 3), IntDomain(2, 3), IntDomain(2, 3),
            ),
        )
        for ((label, domains) in oracleCases) {
            val vars = IntArray(domains.size) { it }
            val problem = intProblem(
                AllDifferent(vars, boundsConsistent = true),
                *Array(domains.size) { IntDomain(0, 4) },
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, label) { oracleState ->
                domains.indices.all { i ->
                    oracleState.tightenIntMin(i, domains[i].min) && oracleState.tightenIntMax(i, domains[i].max)
                }
            }
            assertEquals(Outcome.CONFLICT, outcome, label)
        }
    }

    @Test
    fun `bounds conflict recovery should return a minimal subset when surplus variables crowd one interval`() {
        val domains = Array(5) { IntDomain(2, 3) }
        val vars = IntArray(domains.size) { it }
        val problem = intProblem(AllDifferent(vars, boundsConsistent = true), *domains)
        val state = PropagationState(problem, Assumptions.None)

        val conflict = assertIs<AllDifferentConflict.Hall>(boundsAllDifferentFilter(state, vars)).vars

        assertEquals(3, conflict.size)
        assertEquals(3, conflict.toSet().size)
    }

    @Test
    fun `bounds conflict recovery should handle boundary and wide Long domains without overflow`() {
        val cases = listOf(
            "near max" to arrayOf(
                IntDomain(Long.MAX_VALUE - 5, Long.MAX_VALUE - 4),
                IntDomain(Long.MAX_VALUE - 5, Long.MAX_VALUE - 4),
                IntDomain(Long.MAX_VALUE - 5, Long.MAX_VALUE - 4),
                IntDomain(Long.MAX_VALUE - 10, Long.MAX_VALUE - 9),
            ),
            "near min" to arrayOf(
                IntDomain(Long.MIN_VALUE + 4, Long.MIN_VALUE + 5),
                IntDomain(Long.MIN_VALUE + 4, Long.MIN_VALUE + 5),
                IntDomain(Long.MIN_VALUE + 4, Long.MIN_VALUE + 5),
                IntDomain(Long.MIN_VALUE + 10, Long.MIN_VALUE + 11),
            ),
            "wide signed span" to arrayOf(
                IntDomain(-1_000_000_000_000L, -999_999_999_999L),
                IntDomain(-1_000_000_000_000L, -999_999_999_999L),
                IntDomain(-1_000_000_000_000L, -999_999_999_999L),
                IntDomain(Long.MAX_VALUE - 1_000_000_000_007L, Long.MAX_VALUE - 1_000_000_000_006L),
            ),
        )

        for ((label, domains) in cases) {
            val vars = IntArray(domains.size) { it }
            val problem = intProblem(AllDifferent(vars, boundsConsistent = true), *domains)
            val state = PropagationState(problem, Assumptions.None)

            val conflict = assertIs<AllDifferentConflict.Hall>(boundsAllDifferentFilter(state, vars), label).vars

            assertEquals(setOf(0, 1, 2), conflict.toSet(), label)
        }
    }

    @Test
    fun `bounds conflict recovery should isolate trailing overfull interval on large disjoint chain`() {
        val prefix = 1500
        val total = prefix + 3
        val domains = Array(total) { i ->
            val base = if (i < prefix) 3L * i else 3L * prefix
            IntDomain(base, base + 1L)
        }
        val vars = IntArray(total) { it }
        val problem = intProblem(AllDifferent(vars, boundsConsistent = true), *domains)
        val state = PropagationState(problem, Assumptions.None)

        val conflict = assertIs<AllDifferentConflict.Hall>(boundsAllDifferentFilter(state, vars)).vars

        assertEquals(setOf(prefix, prefix + 1, prefix + 2), conflict.toSet())

        var polls = 0
        val control = ExecutionControl { ++polls >= 2 }
        assertFailsWith<FinitePropagationInterrupted> {
            state.finiteWork.withCancellation(control) {
                boundsAllDifferentFilter(state, vars)
            }
        }
        assertEquals(2, polls)
    }

    @Test
    fun `lazy bounds hall explanations should prove lower and upper bound tightenings with narrowest interval`() {
        val lowerProblem = intProblem(
            AllDifferent(IntArray(5) { it }, boundsConsistent = true),
            *Array(5) { IntDomain(0, 5) },
        )
        val lowerOutcome = PropagationReasonOracle.assertReasonsImply(lowerProblem, "lower hall") { state ->
            state.tightenIntMin(0, 2) && state.tightenIntMax(0, 3) &&
                state.tightenIntMin(1, 2) && state.tightenIntMax(1, 3) &&
                state.tightenIntMin(2, 0) && state.tightenIntMax(2, 5) &&
                state.tightenIntMin(3, 1) && state.tightenIntMax(3, 4) &&
                state.tightenIntMin(4, 2) && state.tightenIntMax(4, 5)
        }
        assertEquals(Outcome.DEDUCTION, lowerOutcome)

        val upperProblem = intProblem(
            AllDifferent(IntArray(5) { it }, boundsConsistent = true),
            *Array(5) { IntDomain(0, 5) },
        )
        val upperOutcome = PropagationReasonOracle.assertReasonsImply(upperProblem, "upper hall") { state ->
            state.tightenIntMin(0, 3) && state.tightenIntMax(0, 4) &&
                state.tightenIntMin(1, 3) && state.tightenIntMax(1, 4) &&
                state.tightenIntMin(2, 0) && state.tightenIntMax(2, 5) &&
                state.tightenIntMin(3, 1) && state.tightenIntMax(3, 5) &&
                state.tightenIntMin(4, 1) && state.tightenIntMax(4, 4)
        }
        assertEquals(Outcome.DEDUCTION, upperOutcome)
    }

    @Test
    fun `lazy bounds hall explanations should avoid Long span overflow and extreme bound underflow`() {
        val vars = intArrayOf(0, 1, 2, 3)
        val problem = intProblem(
            AllDifferent(vars, boundsConsistent = true),
            IntDomain(Long.MIN_VALUE, 10L),
            IntDomain(Long.MIN_VALUE, 10L),
            IntDomain(Long.MIN_VALUE, 10L),
            IntDomain(Long.MIN_VALUE, 10L),
        )
        val state = recordingState(problem, level = 1)
        // Variable 0 spans [Long.MIN_VALUE, -1], whose width (2^63) overflows signed Long as b - a + 1.
        check(
            state.tightenIntMax(0, -1L) &&
                state.tightenIntMin(1, -2L) && state.tightenIntMax(1, -1L) &&
                state.tightenIntMin(2, -2L) && state.tightenIntMax(2, -1L) &&
                state.tightenIntMax(3, 2L),
        )
        // Only 3 variables sit in [Long.MIN_VALUE, -1] (nowhere near 2^63); it must not be mistaken for a Hall set.
        val overflowPayload = intArrayOf(BOUNDS_HALL, 0, 3, 1, 0, 0)
        val overflowExplained = explainBoundsHall(
            state, vars, { true }, overflowPayload, state.undo.size, state.currentLevel,
        )
        val overflowCited = state.citedAtoms(overflowExplained).toSet()
        // Fallback cites every non-root bound, including variable 3's upper bound <= 2 which a Hall set never cites.
        assertTrue(Triple(3, AtomKind.LE, 2L) in overflowCited)

        // An extreme bound at Long.MIN_VALUE / Long.MAX_VALUE must fall back cleanly without wraparound.
        val minBoundPayload = intArrayOf(
            BOUNDS_HALL, 0, 3, 1, (Long.MIN_VALUE ushr 32).toInt(), Long.MIN_VALUE.toInt(),
        )
        val maxBoundPayload = intArrayOf(
            BOUNDS_HALL, 0, 3, 0, (Long.MAX_VALUE ushr 32).toInt(), Long.MAX_VALUE.toInt(),
        )
        assertTrue(
            explainBoundsHall(state, vars, { true }, minBoundPayload, state.undo.size, state.currentLevel).isNotEmpty(),
        )
        assertTrue(
            explainBoundsHall(state, vars, { true }, maxBoundPayload, state.undo.size, state.currentLevel).isNotEmpty(),
        )
    }

    @Test
    fun `lazy bounds hall explanations should handle large candidate edge chains in both directions`() {
        val n = 2000
        val total = 2 * n
        val vars = IntArray(total) { it }
        val maxVal = 2L * n

        // Lower bound case: n vars in [0, n - 1], one in [i, 2n] for i = 1..n - 1, and x in [n - 1, n].
        val lowerProblem = intProblem(
            AllDifferent(vars, boundsConsistent = true),
            *Array(total) { IntDomain(0L, maxVal) },
        )
        val lowerState = recordingState(lowerProblem, level = 1)
        for (i in 0 until n) check(lowerState.tightenIntMax(i, (n - 1).toLong()))
        for (i in 1 until n) check(lowerState.tightenIntMin(n + i - 1, i.toLong()))
        val x = total - 1
        check(lowerState.tightenIntMin(x, (n - 1).toLong()) && lowerState.tightenIntMax(x, n.toLong()))
        val lowerTrail = lowerState.undo.size
        lowerState.currentFactor = 0
        assertTrue(lowerState.factorAt(0).propagate(lowerState, 0))
        assertEquals(n.toLong(), lowerState.intDomains[x].min)

        val lowerReason = assertNotNull(lowerState.reasonOf(lowerState.intMinAntecedents[x]))
        val lowerCited = lowerState.citedAtoms(lowerReason)
        assertEquals(n, lowerCited.size)
        for (i in 0 until n) {
            assertEquals(Triple(i, AtomKind.LE, (n - 1).toLong()), lowerCited[i])
        }

        // Upper bound mirror: n vars in [n + 1, 2n], one in [0, n + i] for i = 1..n - 1, and x in [n, n + 1].
        val upperProblem = intProblem(
            AllDifferent(vars, boundsConsistent = true),
            *Array(total) { IntDomain(0L, maxVal) },
        )
        val upperState = recordingState(upperProblem, level = 1)
        for (i in 0 until n) check(upperState.tightenIntMin(i, (n + 1).toLong()))
        for (i in 1 until n) check(upperState.tightenIntMax(n + i - 1, (n + i).toLong()))
        check(upperState.tightenIntMin(x, n.toLong()) && upperState.tightenIntMax(x, (n + 1).toLong()))
        upperState.currentFactor = 0
        assertTrue(upperState.factorAt(0).propagate(upperState, 0))
        assertEquals(n.toLong(), upperState.intDomains[x].max)

        val upperReason = assertNotNull(upperState.reasonOf(upperState.intMaxAntecedents[x]))
        val upperCited = upperState.citedAtoms(upperReason)
        assertEquals(n, upperCited.size)
        for (i in 0 until n) {
            assertEquals(Triple(i, AtomKind.GE, (n + 1).toLong()), upperCited[i])
        }

        var polls = 0
        val control = ExecutionControl { ++polls >= 2 }
        assertFailsWith<FinitePropagationInterrupted> {
            val payload = intArrayOf(BOUNDS_HALL, 0, x, 1, 0, n)
            lowerState.finiteWork.withCancellation(control) {
                explainBoundsHall(lowerState, vars, { true }, payload, lowerTrail, lowerState.currentLevel)
            }
        }
        assertEquals(2, polls)
    }

    @Test
    fun `gap skipping tightening conflict should cite the hall interval instead of all variables`() {
        val sparse = IntDomain(1, 5).excludeValue(2).excludeValue(3).excludeValue(4)
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2, 3), boundsConsistent = true),
            IntDomain(1, 2),
            IntDomain(4, 5),
            sparse,
            IntDomain(0, 9),
        )
        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "gap-skip") { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMin(1, 5) && state.tightenIntMax(3, 7)
        }
        assertEquals(Outcome.CONFLICT, outcome)

        for (boundsConsistent in listOf(true, false)) {
            val wideProblem = intProblem(
                AllDifferent(intArrayOf(0, 1, 2, 3), boundsConsistent = boundsConsistent),
                IntDomain(1, 2),
                IntDomain(4, 5),
                sparse,
                IntDomain(0L, 1_099_511_627_776L),
            )
            val state = recordingState(wideProblem, level = 1)
            check(state.tightenIntMax(0, 1) && state.tightenIntMin(1, 5) && state.tightenIntMax(3, 7))
            state.currentFactor = 0

            assertFalse(state.factorAt(0).propagate(state, 0))
            val reason = assertNotNull(state.factorAt(0).conflictReason(state, 0))
            val cited = state.citedAtoms(reason).toSet()

            assertEquals(
                setOf(Triple(1, AtomKind.GE, 5L), Triple(2, AtomKind.GE, 5L)),
                cited,
                "boundsConsistent=$boundsConsistent",
            )
            assertTrue(cited.none { it.first == 3 }, "unrelated wide variable must not be cited")
        }
    }
}
