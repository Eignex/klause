package com.eignex.klause.propagation.factor.global

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.toBacktrackParams
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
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
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3))
        val problem = intProblem(factor, IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3), IntDomain(2, 5))
        val session = PropagationSession(problem)
        val v3Domain = session.intDomain(3)
        assertEquals(4, v3Domain.min, "$v3Domain")
        assertEquals(5, v3Domain.max, "$v3Domain")
    }

    @Test
    fun `hall interval should detect pigeonhole infeasibility`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3))
        val problem = intProblem(factor, IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3))
        val baked = problem.propagate()
        assertTrue(baked is PropagationResult.Unsat, "$baked")
    }

    @Test
    fun `hall interval with a spanning intruder should punch every interior value`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3))
        val problem = intProblem(factor, IntDomain(3, 5), IntDomain(3, 5), IntDomain(3, 5), IntDomain(1, 7))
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
        val problem = intProblem(factor, *domains)
        return PropagationState(problem, Assumptions.None)
    }

    @Test
    fun `a newly fixed pair member should exclude its value after backtracking`() {
        val factor = AllDifferent(intArrayOf(0, 1), boundsConsistent = false)
        val state = stateWithAD(factor, Array(2) { IntDomain(1, 3) })
        state.currentFactor = 0
        val propagator = state.factorAt(0)
        check(propagator.propagate(state, 0))
        state.undoLogging = true
        val mark = state.mark()
        state.currentLevel = 1
        check(state.setInt(0, 1))
        check(propagator.propagate(state, 0))
        state.undoTo(mark)
        state.currentLevel = 1
        state.currentFactor = 0

        check(state.setInt(1, 2))
        assertTrue(propagator.propagate(state, 0))

        assertEquals(IntDomain(1, 3).excludeValue(2), state.intDomains[0])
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
        val factor = AllDifferent(intArrayOf(0, 1, 2))
        val state = stateWithAD(factor, arrayOf(d01, d01, IntDomain(1, 3)))
        assertTrue(state.problem.propagators[0].propagate(state, factorId = 0))
        val d2 = state.intDomains[2]
        assertEquals(2, d2.min)
        assertEquals(2, d2.max)
    }

    private fun failPinnedPair(state: PropagationState, a: Int, b: Int, value: Long): Boolean {
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(a, value) && state.tightenIntMax(a, value)) { "pin $a failed" }
        check(state.tightenIntMin(b, value) && state.tightenIntMax(b, value)) { "pin $b failed" }
        return state.problem.propagators[0].propagate(state, 0)
    }

    @Test
    fun `interleaved sessions should keep independent alldifferent conflict reasons`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2))
        val problem = intProblem(factor, IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9))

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
        val state = alldiffAfter(boundsConsistent = false)

        val cited = state.citedAtoms(state.intMinAntecedents[2]).toSet()

        assertEquals(
            setOf(Triple(0, AtomKind.LE, 1L), Triple(1, AtomKind.LE, 1L), Triple(2, AtomKind.GE, 1L)),
            cited,
        )
    }

    @Test
    fun `a bounds-consistent move should cite only the hall interval it crossed`() {
        val state = alldiffAfter(boundsConsistent = true)

        val cited = state.citedAtoms(state.intMinAntecedents[2]).toSet()

        assertEquals(setOf(Triple(0, AtomKind.LE, 1L), Triple(1, AtomKind.LE, 1L)), cited)
    }

    private fun alldiffAfter(boundsConsistent: Boolean): PropagationState {
        val problem = intProblem(
            AllDifferent(IntArray(4) { it }, boundsConsistent = boundsConsistent),
            *Array(4) { IntDomain(0, 5) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.excludeIntValue(3, 4))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))
        return state
    }

    @Test
    fun `alldifferent matching deductions should be implied by their reasons with and without an excepted zero`() {
        for ((excepted, hall) in listOf(longArrayOf() to listOf(1L, 3L), longArrayOf(0) to listOf(2L, 4L))) {
            val problem = intProblem(
                AllDifferent(IntArray(4) { it }, exceptSet = excepted),
                *Array(4) { IntDomain(0, 4) },
            )
            for ((members, expected) in listOf(
                listOf(0, 2) to Outcome.DEDUCTION,
                listOf(0, 1, 2) to Outcome.CONFLICT,
            )) {
                val label = "except ${excepted.toList()} members $members"
                val outcome = PropagationReasonOracle.assertReasonsImply(problem, label) { state ->
                    members.all { v -> (0L..4L).filter { it !in hall }.all { state.excludeIntValue(v, it) } }
                }

                assertEquals(expected, outcome, label)
            }
        }
    }

    @Test
    fun `bounds-consistent alldifferent reasons should cover Hall deductions and conflicts`() {
        val problem = intProblem(
            AllDifferent(IntArray(4) { it }, boundsConsistent = true),
            *Array(4) { IntDomain(0, 4) },
        )
        for ((members, expected) in listOf(
            listOf(0, 2) to Outcome.DEDUCTION,
            listOf(0, 1, 2) to Outcome.CONFLICT,
        )) {
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "members $members") { state ->
                members.all { v -> state.tightenIntMin(v, 1) && state.tightenIntMax(v, 2) } &&
                    state.tightenIntMin(3, 1)
            }

            assertEquals(expected, outcome)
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
    fun `incremental matching repair should report sound Hall reasons whether or not broken edges can be augmented`() {
        for (conflict in listOf(false, true)) {
            val problem = intProblem(
                AllDifferent(IntArray(5) { it }, boundsConsistent = false),
                *Array(5) { IntDomain(0, 4) },
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "repair conflict=$conflict") { state ->
                check(state.factorAt(0).propagate(state, 0))
                state.tightenIntMin(0, 3) && state.tightenIntMin(1, 3) &&
                    if (conflict) state.tightenIntMin(2, 3) else state.excludeIntValue(2, 2)
            }

            assertEquals(if (conflict) Outcome.CONFLICT else Outcome.DEDUCTION, outcome)
        }
    }

    @Test
    fun `sparse hall set over wide gap should prune endpoints and cite only carved root holes`() {
        val far = 1_000_000_000_000L
        val sparseTwo = intDomainFromSurvivors(longArrayOf(0L, far))
        val sparseThree = intDomainFromSurvivors(longArrayOf(0L, 1L, far))
        val rootSession = PropagationSession(
            intProblem(AllDifferent(intArrayOf(0, 1, 2)), sparseTwo, sparseTwo, sparseThree),
        )
        assertEquals(IntDomain(1L, 1L), rootSession.intDomain(2))

        val sparseFour = intDomainFromSurvivors(longArrayOf(0L, 1L, 2L, far))
        val problem = intProblem(AllDifferent(intArrayOf(0, 1, 2)), sparseFour, sparseFour, sparseFour)
        val state = recordingState(problem, level = 1)
        check(
            state.excludeIntValue(0, 1L) && state.excludeIntValue(0, 2L) &&
                state.excludeIntValue(1, 1L) && state.excludeIntValue(1, 2L),
        )
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(1L, 2L), state.intDomains[2])
        val expected = setOf(
            Triple(0, AtomKind.EQ, 1L),
            Triple(0, AtomKind.EQ, 2L),
            Triple(1, AtomKind.EQ, 1L),
            Triple(1, AtomKind.EQ, 2L),
        )
        assertEquals(expected, state.citedAtoms(state.intMinAntecedents[2]).toSet())
        assertEquals(expected, state.citedAtoms(state.intMaxAntecedents[2]).toSet())

        val conflictState = recordingState(
            intProblem(AllDifferent(intArrayOf(0, 1, 2)), sparseThree, sparseThree, sparseThree),
            level = 1,
        )
        check(
            conflictState.excludeIntValue(0, 1L) &&
                conflictState.excludeIntValue(1, 1L) &&
                conflictState.excludeIntValue(2, 1L),
        )
        conflictState.currentFactor = 0

        assertFalse(conflictState.factorAt(0).propagate(conflictState, 0))
        val conflictCited = conflictState.citedAtoms(conflictState.factorAt(0).conflictReason(conflictState, 0)).toSet()
        assertEquals(
            setOf(Triple(0, AtomKind.EQ, 1L), Triple(1, AtomKind.EQ, 1L), Triple(2, AtomKind.EQ, 1L)),
            conflictCited,
        )
    }

    @Test
    fun `wide root domain restricted to sparse survivors should explain hall pruning without walking gaps`() {
        val far = 1_000_000_000_000L
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2)),
            IntDomain(0L, far),
            IntDomain(0L, far),
            IntDomain(0L, far),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.restrictIntToSurvivors(0, longArrayOf(0L, far)))
        check(state.restrictIntToSurvivors(1, longArrayOf(0L, far)))
        check(state.restrictIntToSurvivors(2, longArrayOf(0L, 1L, far)))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(1L, 1L), state.intDomains[2])

        val scopedSession = PropagationSession(problem)
        val seed = PropagationResult.Implied(
            boolKeys = intArrayOf(),
            boolValues = booleanArrayOf(),
            intKeys = intArrayOf(),
            intValues = longArrayOf(),
            deductions = DeducedRestrictions(
                intSetKeys = intArrayOf(0, 1, 2),
                intSetOffsets = intArrayOf(0, 2, 4, 7),
                intSetValues = longArrayOf(0L, far, 0L, far, 0L, 1L, far),
            ),
        ).toAssumptions()

        assertIs<PropagationResult.Implied>(scopedSession.seed(seed))
    }

    @Test
    fun `bounds filtering gap skipping conflict should preserve the true optimum across narrow and wide domains`() {
        val cases = listOf(
            "bounds-annotation" to Pair("0..9", " :: bounds"),
            "wide-fallback" to Pair("0..1099511627776", ""),
        )
        for ((label, spec) in cases) {
            val (wDomain, annotation) = spec
            val src = """
                predicate fzn_all_different_int(array [int] of var int: x);
                var bool: b;
                var bool: c;
                var 1..2: y :: output_var;
                var 4..5: z :: output_var;
                var {1,5}: x :: output_var;
                var $wDomain: w :: output_var;
                var 0..1: o :: output_var;
                constraint bool2int(c,o);
                constraint int_lin_le_imp([1],[w],7,c);
                constraint int_lin_le_imp([1],[y],1,b);
                constraint int_lin_le_imp([-1],[z],-5,b);
                constraint fzn_all_different_int([y,z,x,w])$annotation;
                solve :: bool_search([c,b],input_order,indomain_max,complete) maximize o;
            """.trimIndent()
            val program = parseFlatZinc(src)
            val objective = assertNotNull(program.linearObjective(), label)
            val params = assertNotNull(program.searchHints, label)
                .toBacktrackParams(program.problem.numBoolVars, program.problem.numIntVars)
                .copy(randomSeed = 0L)

            val result = assertIs<MinimizeResult.Optimal>(
                BacktrackSolver(program.problem.bake()).minimize(objective, params),
                label,
            )

            assertEquals(1L, result.assignment.intValue(program.intVarsByName.getValue("o")), label)
            val values = listOf("y", "z", "x", "w").map {
                result.assignment.intValue(program.intVarsByName.getValue(it))
            }
            assertEquals(4, values.toSet().size, label)
            assertTrue(values[3] <= 7L, label)
        }
    }

    @Test
    fun `optional alldifferent wide fallback should return a sound conflict on gap skipping tightening`() {
        val sparse = IntDomain(1, 5).excludeValue(2).excludeValue(3).excludeValue(4)
        val presents = IntArray(5) { Lit.make(it, true) }
        val problem = Problem(
            numBoolVars = 5,
            numIntVars = 5,
            intDomains = arrayOf(
                IntDomain(1, 2),
                IntDomain(4, 5),
                sparse,
                IntDomain(0L, 1_099_511_627_776L),
                IntDomain(0, 9),
            ),
            factors = arrayOf(AllDifferent(intArrayOf(0, 1, 2, 3, 4), presents = presents)),
        )
        val state = recordingState(problem, level = 1)
        for (i in 0 until 4) check(state.pinBool(i, true))
        check(state.tightenIntMax(0, 1) && state.tightenIntMin(1, 5) && state.tightenIntMax(3, 7))
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))
        val reason = assertNotNull(state.factorAt(0).conflictReason(state, 0))

        val intLiterals = reason.filter { Lit.variable(it) >= 5 }.toIntArray()
        assertEquals(
            setOf(Triple(1, AtomKind.GE, 5L), Triple(2, AtomKind.GE, 5L)),
            state.citedAtoms(intLiterals).toSet(),
        )
        val citedBools = reason.filter { Lit.variable(it) < 5 }.toSet()
        assertEquals((0 until 4).map { Lit.make(it, false) }.toSet(), citedBools)
    }

    @Test
    fun `root hall conflict with an unrelated wide domain should preserve a null conflict reason`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2, 3), boundsConsistent = true),
            IntDomain(1, 2),
            IntDomain(1, 2),
            IntDomain(1, 2),
            IntDomain(0L, 1_099_511_627_776L),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))
        assertNull(state.factorAt(0).conflictReason(state, 0))
    }

    @Test
    fun `hall explanation on dense hole domain should collapse shared fixed owner holes`() {
        val n = 16
        val problem = intProblem(AllDifferent(IntArray(n) { it }), *Array(n) { IntDomain(0, n - 1L) })
        val state = recordingState(problem, level = 1)
        state.currentFactor = 0
        val propagator = state.factorAt(0)
        // Fix 10 interior values (2..11) so the remaining variables acquire 10 shared interior holes.
        for (i in 0 until 10) check(state.setInt(i, (i + 2).toLong()))
        check(propagator.propagate(state, 0))
        state.currentLevel = 2
        // Confine variables 10, 11, 12 to {1, 12, 13}, a size-3 Hall set spanning all 10 shared interior holes.
        for (v in 10..12) {
            for (excluded in longArrayOf(0L, 14L, 15L)) check(state.excludeIntValue(v, excluded))
        }

        assertTrue(propagator.propagate(state, 0))
        for (v in 13 until n) {
            assertFalse(1L in state.intDomains[v])
            assertFalse(12L in state.intDomains[v])
            assertFalse(13L in state.intDomains[v])
        }
        val reason = assertNotNull(state.holeReasonFor(13, 12L))
        // 10 shared fixed-owner literals + 6 bound literals on vars 10..12, never 30 separate hole atoms.
        assertTrue(reason.size <= 16, "expected collapsed Hall reason, got ${reason.size} literals")
    }

    @Test
    fun `collapsed fixed owner hall reasons should stay sound on dense holes`() {
        val problem = intProblem(AllDifferent(IntArray(5) { it }), *Array(5) { IntDomain(0, 4L) })
        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "dense hole Hall") { s ->
            s.setInt(0, 2L) &&
                s.factorAt(0).propagate(s, 0) &&
                (1..2).all { v -> s.excludeIntValue(v, 0L) && s.excludeIntValue(v, 4L) }
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `preserved unmatched removals across multiple peers should skip row rebuild while keeping GAC`() {
        val n = 16
        val problem = intProblem(AllDifferent(IntArray(n) { it }), *Array(n) { IntDomain(0, n - 1L) })
        val incState = recordingState(problem, level = 1)
        incState.currentFactor = 0
        val propagator = incState.factorAt(0)
        check(propagator.propagate(incState, 0))

        // Remove 2 unmatched values from each of 6 variables while keeping detours intact.
        for (v in 0 until 6) {
            val skip1 = (v + 3L) % n
            val skip2 = (v + 5L) % n
            check(incState.excludeIntValue(v, skip1) && incState.excludeIntValue(v, skip2))
        }
        val workBefore = incState.work
        assertTrue(propagator.propagate(incState, 0))
        val preservedWork = incState.work - workBefore

        val rebuildState = recordingState(problem, level = 1)
        rebuildState.currentFactor = 0
        for (v in 0 until 6) {
            val skip1 = (v + 3L) % n
            val skip2 = (v + 5L) % n
            check(rebuildState.excludeIntValue(v, skip1) && rebuildState.excludeIntValue(v, skip2))
        }
        val rebuildBefore = rebuildState.work
        assertTrue(rebuildState.factorAt(0).propagate(rebuildState, 0))
        val rebuildWork = rebuildState.work - rebuildBefore

        assertTrue(
            preservedWork < rebuildWork / 4L,
            "expected preserved delta ($preservedWork) << rebuild ($rebuildWork)",
        )
        // Follow up with a genuine Hall set on the same state to confirm incremental state stayed valid.
        check(incState.tightenIntMax(10, 1L) && incState.tightenIntMax(11, 1L))
        assertTrue(propagator.propagate(incState, 0))
        assertFalse(0L in incState.intDomains[12])
        assertFalse(1L in incState.intDomains[12])
    }

    @Test
    fun `cascading fixed values should settle forced chains with sound reasons`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2, 3)),
            IntDomain(0, 1),
            IntDomain(0, 2),
            IntDomain(1, 3),
            IntDomain(2, 3),
        )
        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "fixed cascade") { s ->
            s.setInt(0, 0L) && s.excludeIntValue(1, 2L) && s.excludeIntValue(2, 3L)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }
}
