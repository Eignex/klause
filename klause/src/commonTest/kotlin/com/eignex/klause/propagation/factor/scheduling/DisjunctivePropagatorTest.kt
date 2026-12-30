package com.eignex.klause.propagation.factor.scheduling

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DisjunctivePropagatorTest {

    @Test
    fun `a cancelled unary wake with open windows should finish within linear work on retry`() {
        val n = 128
        val factor = Cumulative.unary(IntArray(n) { it }, LongArray(n) { 1L })
        val problem = intProblem(Array(n) { IntDomain(0, n.toLong()) }, factor)
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        var polls = 0

        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 3 }))

        assertTrue(state.rootFixpointPending)
        state.workLimit = state.work + 20L * n
        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertFalse(state.rootFixpointPending)
        for (domain in state.intDomains) assertEquals(IntDomain(0, n.toLong()), domain)
    }

    @Test
    fun `a dense precedence scan should pause at its work limit and resume with the forced bound`() {
        val n = 128
        val factor = Cumulative.unary(
            IntArray(n) { it }, LongArray(n) { 3L }, durationVars = IntArray(n) { n + it },
        )
        val problem = intProblem(Array(2 * n) {
            when {
                it == 2 * n - 1 -> IntDomain(2, 3)
                it >= n -> IntDomain(1, 2)
                it == 0 -> IntDomain(100, 101)
                it < n / 2 -> IntDomain(0, 100)
                it == n - 1 -> IntDomain(100, 300)
                else -> IntDomain(150, 300)
            }
        }, factor)
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        state.workLimit = state.work + 16L * n

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertTrue(state.rootFixpointPending)
        assertEquals(100L, state.intDomains[n - 1].min)
        state.workLimit = Long.MAX_VALUE
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertEquals(101L, state.intDomains[n - 1].min)
    }

    @Test
    fun `optional overload checks should yield after an exclusion and keep feasible presences open`() {
        val n = 96
        val factor = Cumulative.unary(
            IntArray(n) { it }, LongArray(n) { 1L }, presents = IntArray(n) { Lit.make(it, true) },
        )
        val problem = intProblem(
            Array(n) { if (it < 2) IntDomain(0, 0) else IntDomain(0, 100L + it) }, factor, numBoolVars = n,
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.pinBool(0, true))
        state.beginRootFixpoint().forEach { }
        val stopAfter = state.work + 16L * n

        assertNull(state.advanceRootFixpoint(ExecutionControl { state.work >= stopAfter }))

        assertTrue(state.rootFixpointPending)
        assertEquals(false, state.boolValues[1])
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertEquals(false, state.boolValues[1])
        for (i in 2 until n) assertNull(state.boolValues[i])
    }

    @Test
    fun `disjunctive deductions over optional tasks should be implied by their reasons`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 6) },
            Cumulative.unary(
                starts = intArrayOf(0, 1, 2),
                durations = longArrayOf(2, 3, 2),
                presents = IntArray(3) { Lit.make(it, true) },
            ),
            numBoolVars = 3,
        )
        for ((overlap, expected) in listOf(false to Outcome.DEDUCTION, true to Outcome.CONFLICT)) {
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "overlap=$overlap") { state ->
                state.pinBool(0, true) && state.pinBool(2, true) && state.setInt(0, 0) &&
                    (!overlap || state.setInt(2, 0))
            }

            assertEquals(expected, outcome)
        }
    }

    @Test
    fun `disjunctive deductions over duration variables should be implied by their reasons`() {
        val n = 3
        val problem = intProblem(
            Cumulative.unary(
                starts = IntArray(n) { it },
                durations = LongArray(n) { 1L },
                durationVars = IntArray(n) { n + it },
            ),
            *Array(2 * n) { if (it < n) IntDomain(0, 4) else IntDomain(1, 3) },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "disjunctive-durations-deduction") { state ->
                state.setInt(3, 2) &&
                    state.setInt(4, 2) &&
                    state.setInt(5, 2) &&
                    state.setInt(0, 0) &&
                    state.tightenIntMax(1, 3)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "disjunctive-durations-conflict") { state ->
                state.setInt(3, 3) &&
                    state.setInt(4, 3) &&
                    state.setInt(5, 2) &&
                    state.setInt(0, 0) &&
                    state.setInt(1, 1)
            },
        )
    }

    @Test
    fun `overload deductions and guard exclusions should be implied by their reasons`() {
        val guards = IntArray(3) { Lit.make(it / 2, true) }
        val guardShapes = listOf(
            OverloadShape("shared guard", presents = guards),
            OverloadShape("shared guard and start", starts = intArrayOf(0, 0, 1), presents = guards),
            OverloadShape("shared guard and duration", durationVars = intArrayOf(3, 3, 4), presents = guards),
            OverloadShape("shared guard zero minima", presents = guards, minDuration = 0),
            OverloadShape("one guard", presents = IntArray(3) { Lit.make(0, false) }),
        )
        for (shape in overloadShapes + guardShapes) {
            val problem = shape.problem()
            for (conflict in listOf(false, true)) {
                val outcome = PropagationReasonOracle.assertReasonsImply(problem, "${shape.label} conflict=$conflict") {
                    shape.narrowForOverload(it, conflict)
                }

                assertEquals(if (conflict) Outcome.CONFLICT else Outcome.DEDUCTION, outcome, shape.label)
            }
        }
    }

    private class OverloadShape(
        val label: String,
        val starts: IntArray = intArrayOf(0, 1, 2),
        val durationVars: IntArray = intArrayOf(3, 4, 5),
        val presents: IntArray = IntArray(3) { Lit.make(it, true) },
        val minDuration: Long = 1,
    ) {
        fun narrowForOverload(state: PropagationState, conflict: Boolean): Boolean {
            val repeated = presents.firstOrNull { guard -> presents.count { it == guard } > 1 }
            val complement = presents.firstOrNull { Lit.negate(it) in presents }
            val latest = if (repeated == null && complement != null) 0L else 1L
            if (!starts.all { state.tightenIntMax(it, latest) } ||
                !durationVars.all { state.tightenIntMin(it, 1) }
            ) return false
            val target = when {
                repeated != null -> {
                    val anchor = presents.firstOrNull { Lit.variable(it) != Lit.variable(repeated) }
                    if (anchor != null && !state.pinBool(Lit.variable(anchor), Lit.isPositive(anchor))) return false
                    repeated
                }

                complement != null -> {
                    if (!state.pinBool(Lit.variable(complement), Lit.isPositive(complement))) return false
                    presents.first { Lit.variable(it) != Lit.variable(complement) }
                }

                else -> {
                    val excluded = starts.indices.first { candidate ->
                        starts.indices.filter { it != candidate }.map { starts[it] }.distinct().size == 2
                    }
                    if (!presents.indices.filter { it != excluded }.all { task ->
                            state.pinBool(Lit.variable(presents[task]), Lit.isPositive(presents[task]))
                        }
                    ) return false
                    presents[excluded]
                }
            }
            return !conflict || state.pinBool(Lit.variable(target), Lit.isPositive(target))
        }

        fun problem(): Problem {
            val used = (starts + durationVars).toSet()
            return intProblem(
                Array(6) {
                    when {
                        it !in used -> IntDomain(0, 0)
                        it < 3 -> IntDomain(0, 3)
                        else -> IntDomain(minDuration, 2)
                    }
                },
                Cumulative.unary(
                    starts = starts,
                    durations = LongArray(3) { 2L },
                    presents = presents,
                    durationVars = durationVars,
                ),
                numBoolVars = 3,
            )
        }
    }

    private val overloadShapes = listOf(
        OverloadShape("distinct"),
        OverloadShape("shared start", starts = intArrayOf(0, 0, 1)),
        OverloadShape("shared duration", durationVars = intArrayOf(3, 3, 4)),
        OverloadShape("repeated presence", presents = IntArray(3) { Lit.make(it / 2, true) }),
        OverloadShape("opposite presence", presents = IntArray(3) { Lit.make(minOf(it, 1), it < 2) }),
        OverloadShape("zero minima", minDuration = 0),
    )

    @Test
    fun `tasks sharing an unknown presence that cannot fit together should rule it out`() {
        for (positive in listOf(true, false)) {
            val problem = intProblem(Array(2) { IntDomain(0, 1) }, guardedPair(positive), numBoolVars = 1)

            val result = problem.propagate(Assumptions.None)

            assertTrue(result is PropagationResult.Implied, "$result")
            assertEquals(!positive, result.boolValueOrNull(0))
        }
    }

    @Test
    fun `a guard exclusion reason should cite the windows as they stood and not the shared presence`() {
        val problem = intProblem(Array(2) { IntDomain(0, 9) }, guardedPair(true), numBoolVars = 1)
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0) && state.boolValues[0] == false)
        val recorded = state.booleanReasons.antecedentsAt(0)
        state.currentFactor = -1
        state.currentLevel = 2
        check(state.tightenIntMax(0, 0))

        val cited = state.citedText(recorded)

        assertEquals(setOf("x0 LE 1", "x1 LE 1"), cited)
    }

    @Test
    fun `an unrepresentable completion time should decline the guard check`() {
        val top = Long.MAX_VALUE - 1
        val problem = intProblem(Array(2) { IntDomain(top, top) }, guardedPair(true), numBoolVars = 1)
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        assertNull(state.boolValues[0])
    }

    private fun PropagationState.citedText(antecedents: IntArray?): Set<String> =
        requireNotNull(reasonOf(antecedents)).map { lit ->
            val v = Lit.variable(lit)
            if (v < problem.numBoolVars) {
                "b$v=${Lit.isPositive(lit)}"
            } else {
                val atom = v - problem.numBoolVars
                "x${atoms.intVar[atom]} ${atoms.kind[atom]} ${atoms.threshold[atom]}"
            }
        }.toSet()

    private fun guardedPair(positive: Boolean) = Cumulative.unary(
        starts = intArrayOf(0, 1),
        durations = longArrayOf(2, 2),
        presents = IntArray(2) { Lit.make(0, positive) },
    )

    @Test
    fun `minimum durations should refute three tasks that cannot share a window`() {
        val problem = intProblem(
            Cumulative.unary(
                starts = intArrayOf(0, 1, 2),
                durations = LongArray(3) { 3L },
                durationVars = intArrayOf(3, 4, 5),
            ),
            *Array(6) { if (it < 3) IntDomain(0, 2) else IntDomain(2, 3) },
        )

        val result = problem.propagate(Assumptions.None)

        assertTrue(result is PropagationResult.Unsat, "$result")
    }

    @Test
    fun `an excluded presence should reach a clause over it`() {
        val problem = Problem(
            numBoolVars = 4,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 2) },
            factors = arrayOf(optionalTriple(), Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true)))),
        )

        val result = problem.propagate(Assumptions(bools = mapOf(0 to true, 1 to true)))

        assertTrue(result is PropagationResult.Implied, "$result")
        assertEquals(true, result.boolValueOrNull(3))
    }

    @Test
    fun `an exclusion reason should cite the overloaded windows as they stood and not the excluded presence`() {
        val problem = intProblem(
            Array(6) { if (it < 3) IntDomain(0, 9) else IntDomain(1, 4) },
            Cumulative.unary(
                starts = intArrayOf(0, 1, 2),
                durations = LongArray(3) { 4L },
                presents = IntArray(3) { Lit.make(it, true) },
                durationVars = intArrayOf(3, 4, 5),
            ),
            numBoolVars = 3,
        )
        val state = recordingState(problem, level = 1)
        check(state.pinBool(0, true) && state.pinBool(1, true))
        check((0 until 3).all { state.tightenIntMax(it, 2) } && (3 until 6).all { state.tightenIntMin(it, 2) })
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))
        val recorded = state.booleanReasons.antecedentsAt(2)
        state.currentFactor = -1
        state.currentLevel = 2
        check(state.tightenIntMax(0, 1) && state.tightenIntMin(3, 3))

        val cited = state.citedText(recorded)

        assertEquals(
            setOf("b0=false", "b1=false", "x0 LE 2", "x1 LE 2", "x2 LE 2", "x3 GE 2", "x4 GE 2", "x5 GE 2"),
            cited,
        )
    }

    @Test
    fun `an exclusion should retract with its premises`() {
        val problem = intProblem(Array(3) { IntDomain(0, 4) }, optionalTriple(), numBoolVars = 3)
        val state = recordingState(problem)
        val mark = state.mark()
        state.currentLevel = 1
        check(state.pinBool(0, true) && state.pinBool(1, true) && (0 until 3).all { state.tightenIntMax(it, 2) })
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0) && state.boolValues[2] == false)

        state.undoTo(mark)

        assertNull(state.boolValues[2])
    }

    @Test
    fun `an unrepresentable completion time should decline the overload check`() {
        val top = Long.MAX_VALUE - 1
        val problem = intProblem(
            Cumulative.unary(
                starts = intArrayOf(0, 1),
                durations = longArrayOf(3, 3),
                durationVars = intArrayOf(2, 3),
            ),
            IntDomain(top - 5, top), IntDomain(top - 5, top), IntDomain(2, 3), IntDomain(2, 3),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
    }

    private fun optionalTriple() = Cumulative.unary(
        starts = intArrayOf(0, 1, 2),
        durations = LongArray(3) { 2L },
        presents = IntArray(3) { Lit.make(it, true) },
    )

    @Test
    fun `an edge-finding bound should cite only the cluster it follows`() {
        val problem = intProblem(
            Cumulative.unary(starts = intArrayOf(0, 1, 2, 3), durations = longArrayOf(2, 2, 2, 2)),
            *Array(4) { IntDomain(0, 9) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 3) && state.tightenIntMax(1, 3) && state.tightenIntMax(2, 4))
        check(state.tightenIntMin(3, 7))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.reasonOf(state.intMinAntecedents[2])!!.map { state.atoms.intVar[Lit.variable(it)] }.toSet()
        assertEquals(setOf(0, 1), cited)
    }

    @Test
    fun `energetic-window conflict reason should cite only the tasks packed into the overloaded window`() {
        // Three unit tasks squeezed into [0, 2) overload without any compulsory overlap.
        val problem = intProblem(
            Cumulative.unary(starts = intArrayOf(0, 1, 2, 3), durations = longArrayOf(1, 1, 1, 1)),
            IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 1))
        check(state.tightenIntMax(1, 1))
        check(state.tightenIntMax(2, 1))
        check(state.tightenIntMin(3, 5))
        state.currentFactor = 0
        assertFalse(state.factorAt(0).propagate(state, 0))
        val reason = state.factorAt(0).conflictReason(state, 0)!!
        val citedVars = reason.map { state.atoms.intVar[Lit.variable(it) - problem.numBoolVars] }.toSet()
        assertTrue(citedVars.all { it in setOf(0, 1, 2) }, "$citedVars")
        ConflictReasonOracle.assertEntailed(problem, state, 0, "disjunctive-energetic")
    }

    @Test
    fun `mutual-precedence conflict reason should be a sound nogood citing only the two tasks`() {
        val problem = intProblem(
            Cumulative.unary(starts = intArrayOf(0, 1, 2), durations = longArrayOf(3, 3, 3)),
            IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 2))
        check(state.tightenIntMax(1, 2))
        check(state.tightenIntMin(2, 6))
        state.currentFactor = 0
        assertFalse(state.factorAt(0).propagate(state, 0))
        val reason = state.factorAt(0).conflictReason(state, 0)!!
        val citedVars = reason.map { state.atoms.intVar[Lit.variable(it) - problem.numBoolVars] }.toSet()
        assertTrue(citedVars.all { it == 0 || it == 1 }, "$citedVars")
        ConflictReasonOracle.assertEntailed(problem, state, 0, "disjunctive-precedence")
    }

    @Test
    fun `a task of negative duration should keep its start inside another task`() {
        val factor = Cumulative.unary(
            starts = intArrayOf(0, 1), durations = longArrayOf(5, 6), durationVars = intArrayOf(2, 3),
        )
        val problem = intProblem(
            factor, IntDomain(10, 20), IntDomain(5, 6), IntDomain(-3, -3), IntDomain(6, 6),
        )

        val result = problem.propagate()

        assertTrue(result is PropagationResult.Implied, "$result")
        assertNull(result.deductions.intMinOrNull(0))
    }

    @Test
    fun `a smaller unary sweep should ignore spare slots from a larger factor`() {
        val problem = intProblem(
            Array(20) { i ->
                when (i) {
                    17, 18 -> IntDomain(0, 3)
                    19 -> IntDomain(0, 4)
                    else -> IntDomain(0, 40L - i)
                }
            },
            Cumulative.unary(IntArray(17) { it }, LongArray(17) { 1L }),
            Cumulative.unary(intArrayOf(17, 18, 19), longArrayOf(2, 2, 2)),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertTrue(state.factorAt(1).propagate(state, 1))

        assertEquals(IntDomain(4, 4), state.intDomains[19])
    }

    @Test
    fun `an overlap at the lowest starts should conflict`() {
        val first = Long.MIN_VALUE + 1
        val factor = Cumulative.unary(starts = intArrayOf(0, 1), durations = longArrayOf(9, 9))
        val problem = intProblem(factor, IntDomain(first, first + 4), IntDomain(first, first + 4))

        val result = problem.propagate()

        assertTrue(result is PropagationResult.Unsat, "$result")
    }

    @Test
    fun `edge-finding should accept a satisfiable model whose completion times exceed the long range`() {
        val latest = Long.MAX_VALUE - 1
        val factor = Cumulative.unary(starts = intArrayOf(0, 1), durations = longArrayOf(5, 5))
        val problem = intProblem(factor, IntDomain(0, latest), IntDomain(0, latest))

        val result = problem.propagate()

        assertTrue(result is PropagationResult.Implied, "$result")
    }

    @Test
    fun `edge-finding should accept a task that starts at the last time`() {
        val factor = Cumulative.unary(starts = intArrayOf(0, 1), durations = longArrayOf(1, 1))
        val problem = intProblem(factor, IntDomain(0, 0), IntDomain(Long.MAX_VALUE, Long.MAX_VALUE))

        val result = problem.propagate()

        assertTrue(result is PropagationResult.Implied, "$result")
    }

    @Test
    fun `edge-finding should accept a satisfiable model at far negative starts`() {
        val origin = -(1L shl 62)
        val factor = Cumulative.unary(starts = intArrayOf(0, 1), durations = longArrayOf(1, 1))
        val problem = intProblem(
            factor, IntDomain(origin - 20, origin + 50), IntDomain(origin - 10, origin - 5),
        )

        val result = problem.propagate()

        assertTrue(result is PropagationResult.Implied, "$result")
    }

    @Test
    fun `tasks that overlap while running past the long range should conflict`() {
        for (start in longArrayOf(Long.MAX_VALUE - 1, Long.MAX_VALUE)) {
            val factor = Cumulative.unary(starts = intArrayOf(0, 1), durations = longArrayOf(5, 5))
            val problem = intProblem(factor, IntDomain(start, start), IntDomain(start, start))

            val result = problem.propagate()

            assertTrue(result is PropagationResult.Unsat, "start $start: $result")
        }
    }

    @Test
    fun `a precedence at the lowest starts should push the later task`() {
        val first = Long.MIN_VALUE + 1
        val factor = Cumulative.unary(starts = intArrayOf(0, 1), durations = longArrayOf(2, 10))
        val state = PropagationState(
            intProblem(factor, IntDomain(first, first + 4), IntDomain(first, 0)), Assumptions.None,
        )
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMax(0, first + 2))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(first + 2, state.intDomains[1].min)
    }

    @Test
    fun `time-tabling and detectable precedences should filter while durations are unfixed`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(4, 3),
            resources = longArrayOf(1, 1),
            capacity = 1,
            durationVars = intArrayOf(2, 3),
        )
        val problem = intProblem(
            factor,
            IntDomain(0, 6), IntDomain(0, 6),
            IntDomain(4, 6), IntDomain(3, 5),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 2))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(4L, state.intDomains[1].min)
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "disjunctive-unfixed-dur") { s ->
                s.tightenIntMax(0, 2)
            },
        )
    }

    @Test
    fun `edge finding should record a sound conflict when start and duration alias the same variable`() {
        val factor = Cumulative.unary(
            starts = intArrayOf(0, 0, 0),
            durations = longArrayOf(3, 3, 3),
            durationVars = intArrayOf(0, 0, 1),
        )
        val problem = intProblem(factor, IntDomain(0, 3), IntDomain(3, 3))

        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "disjunctive-same-start-duration") { s ->
                s.tightenIntMin(0, 1)
            },
        )
    }

    @Test
    fun `enumeration should keep the zero duration solution when start and duration alias`() {
        val factor = Cumulative.unary(
            starts = intArrayOf(0, 0, 0),
            durations = longArrayOf(3, 3, 3),
            durationVars = intArrayOf(0, 0, 1),
        )
        val problem = intProblem(factor, IntDomain(0, 3), IntDomain(3, 3))

        val solutions = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[0] }
            .toList()

        assertEquals(listOf(0L), solutions)
    }

    @Test
    fun `edge finding should record a sound conflict when another task start aliases a duration`() {
        val factor = Cumulative.unary(
            starts = intArrayOf(2, 0, 1),
            durations = longArrayOf(1, 3, 3),
            durationVars = intArrayOf(3, 0, 2),
        )
        val problem = intProblem(
            factor,
            IntDomain(1, 3),
            IntDomain(1, 4),
            IntDomain(2, 3),
            IntDomain(1, 1),
        )

        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "disjunctive-cross-start-duration") { s ->
                s.tightenIntMin(0, 2)
            },
        )
    }
}
