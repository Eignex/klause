package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AtomsTest {
    @Test
    fun `crossed thresholds should retain their frontier when another bound moves and retracts`() {
        val state = freshState(numVars = 1, hi = 10, numBoolVars = 1)
        val lower = state.atomVarGe(0, 2) - state.problem.numBoolVars
        val opposite = state.atomVarLe(0, 1) - state.problem.numBoolVars
        val upper = state.atomVarLe(0, 9) - state.problem.numBoolVars
        state.beginLevel(0, fid = 0)
        state.tightenIntMin(0, 4, intArrayOf(Lit.make(0, false)))
        val mark = state.mark()
        val first = intArrayOf(Lit.make(state.atomVarGe(0, 4), false))

        state.beginLevel(0, fid = 1)
        state.tightenIntMax(0, 6, null)
        assertContentEquals(intArrayOf(Lit.make(state.atomVarLe(0, 6), false)), state.atomAntecedentsDerived(upper))
        state.undoTo(mark)

        assertContentEquals(first, state.atomAntecedentsDerived(lower))
        assertContentEquals(first, state.atomAntecedentsDerived(opposite))
        assertNull(state.atomCurrentTruth(upper))
    }

    @Test
    fun `a bound reason should keep its first occurrence order across later explanations`() {
        val state = freshState(numVars = 3, hi = 10)
        state.tightenIntMax(0, 7)
        state.tightenIntMin(1, 2)
        state.tightenIntMax(1, 8)
        val lower = Lit.make(state.atomVarGe(1, 2), false)
        val upper = Lit.make(state.atomVarLe(1, 8), false)
        val other = Lit.make(state.atomVarLe(0, 7), false)

        val reason = state.composeIntVarAtomAntecedents(intArrayOf(1, 2, 0, 1))
        val reversed = state.composeIntVarAtomAntecedents(0, 1)
        val repeated = state.composeIntVarAtomAntecedents(intArrayOf(0, 0, 2))

        assertContentEquals(intArrayOf(lower, upper, other), reason)
        assertContentEquals(intArrayOf(other, lower, upper), reversed)
        assertContentEquals(intArrayOf(other), repeated)
    }

    @Test
    fun `an aliased pair should cite each tightened endpoint once`() {
        val state = freshState(numVars = 1, hi = 10)
        state.tightenIntMin(0, 2)
        state.tightenIntMax(0, 8)

        val reason = state.composeIntVarAtomAntecedents(0, 0)

        assertContentEquals(intArrayOf(
            Lit.make(state.atomVarGe(0, 2), false),
            Lit.make(state.atomVarLe(0, 8), false),
        ), reason)
    }

    @Test
    fun `untouched bounds should contribute no reason after a nonempty one`() {
        val state = freshState(numVars = 3, hi = 10)
        state.tightenIntMin(0, 1)
        assertNotNull(state.composeIntVarAtomAntecedents(0, 1))

        assertNull(state.composeIntVarAtomAntecedents(1))
        assertNull(state.composeIntVarAtomAntecedents(1, 2))
        assertNull(state.composeIntVarAtomAntecedents(intArrayOf(2, 1, 2)))
    }

    @Test
    fun `both universal integer bounds should hold together in either registration order`() {
        for (lowerFirst in listOf(false, true)) {
            val state = freshState(numVars = 1, hi = 5)
            if (lowerFirst) state.atomVarGe(0, Long.MIN_VALUE)
            state.atomVarLe(0, Long.MAX_VALUE)
            if (!lowerFirst) state.atomVarGe(0, Long.MIN_VALUE)

            assertNull(state.runToFixpoint(allFactors = true))
        }
    }

    @Test
    fun `pinning the negation of a universal integer bound should conflict`() {
        for (lower in listOf(false, true)) {
            val state = freshState(numVars = 1, hi = 5)
            val atom = if (lower) state.atomVarGe(0, Long.MIN_VALUE) else state.atomVarLe(0, Long.MAX_VALUE)

            assertFalse(state.pinLit(Lit.make(atom, false)))
        }
    }

    @Test
    fun `resuming atom maintenance should wake every pending clause`() {
        val state = freshState(numVars = 1, hi = 255, numBoolVars = 1)
        val thresholds = IntArray(128) { state.atomVarGe(0, it.toLong() + 1) }
        for (atom in thresholds) {
            state.addLearnedClause(Clause(intArrayOf(Lit.make(atom, false), Lit.make(0, true))), lbd = 2)
        }
        state.beginLevel(0, fid = -1)
        state.finiteMutationInterruptible = true
        state.finiteWork.cancellation = ExecutionControl {
            state.pendingFiniteMutation != null && state.atoms.truth[thresholds[15] - 1] == 1
        }

        assertFailsWith<FinitePropagationInterrupted> { state.tightenIntMin(0, 129) }
        assertNotNull(state.pendingFiniteMutation)
        state.finiteWork.cancellation = ExecutionControl.Never
        assertNull(state.runToFixpoint(allFactors = false))

        assertNull(state.pendingFiniteMutation)
        assertEquals(true, state.boolValues[0])
    }

    private fun freshState(numVars: Int, hi: Int, numBoolVars: Int = 0): PropagationState =
        recordingState(intProblem(Array(numVars) { IntDomain(0, hi.toLong()) }, numBoolVars = numBoolVars))

    private fun PropagationState.beginLevel(v: Int, fid: Int) {
        levelToDecisionVar.add(problem.numBoolVars + v)
        currentLevel = levelToDecisionVar.size
        currentFactor = fid
    }

    @Test
    fun `a bound literal at the live endpoint should cite the move that established it`() {
        val s = freshState(numVars = 2, hi = 9, numBoolVars = 1)
        val premise = intArrayOf(Lit.make(0, false))

        s.beginLevel(0, fid = 0)
        s.tightenIntMin(0, 2, premise)
        val atomId = s.atomVarGe(0, 2) - s.problem.numBoolVars

        assertEquals(premise.toList(), s.atomAntecedentsDerived(atomId)?.toList())
    }

    @Test
    fun `an overshot bound literal should cite the move that first reached it`() {
        val s = freshState(numVars = 2, hi = 9, numBoolVars = 1)
        val premise = intArrayOf(Lit.make(0, false))

        s.beginLevel(0, fid = 0)
        s.tightenIntMin(0, 2, premise)
        val atomId = s.atomVarGe(0, 2) - s.problem.numBoolVars

        s.beginLevel(1, fid = 1)
        s.tightenIntMin(0, 5, intArrayOf(Lit.make(s.atomVarLe(1, 4), false)))

        assertEquals(true, s.atomCurrentTruth(atomId))
        assertEquals(premise.toList(), s.atomAntecedentsDerived(atomId)?.toList())
    }

    @Test
    fun `a late equality exclusion should keep the level of the first bound crossing`() {
        for (lower in listOf(false, true)) {
            val s = freshState(numVars = 2, hi = 9, numBoolVars = 1)
            s.beginLevel(0, fid = 0)
            if (lower) s.tightenIntMin(0, 6, null) else s.tightenIntMax(0, 4, null)
            val atomId = s.atomVarEq(0, 5) - s.problem.numBoolVars
            s.beginLevel(1, fid = 1)
            if (lower) s.tightenIntMin(0, 8, null) else s.tightenIntMax(0, 2, null)

            assertEquals(false, s.atomCurrentTruth(atomId))
            assertEquals(1, s.atomLevelForConflict(atomId))
        }
    }

    @Test
    fun `a carved value should keep its carve level when a later move wakes its eq atom`() {
        val s = freshState(numVars = 1, hi = 5)
        check(s.excludeIntValue(0, 3, null))
        val atom = s.atomVarEq(0, 3)
        s.beginLevel(0, fid = -1)

        check(s.tightenIntMax(0, 2, null))

        assertEquals(0, s.atomLevelForConflict(atom))
    }

    @Test
    fun `an untrailed root hole should keep its history when a later bound precedes its eq atom`() {
        for (prepared in listOf(false, true)) {
            val direct = freshState(numVars = 1, hi = 5)
            val s = if (prepared) {
                PropagationState.preparation(direct.projection, pbLearning = false)
                    .asSequence().filterNotNull().last()
            } else {
                direct
            }
            s.undoLogging = false
            assertTrue(s.excludeIntValue(0, 3, null))
            s.undoLogging = true
            s.beginLevel(0, fid = -1)
            assertTrue(s.tightenIntMax(0, 2, null))

            val atom = s.atomVarEq(0, 3)

            assertEquals(false, s.atomCurrentTruth(atom))
            assertEquals(0, s.atomLevelForConflict(atom))
            assertNull(s.atomAntecedentsDerived(atom))
            assertEquals(0, s.carvedAt(0, 3))
            assertFalse(s.inDomainAt(0, 3, 0))
        }
    }

    @Test
    fun `adjacent unconditional root holes should retain an earlier conditional carve reason`() {
        val s = freshState(numVars = 2, hi = 9)
        s.undoLogging = false
        assertTrue(s.tightenIntMax(1, 1, null))
        val reason = intArrayOf(Lit.make(s.atomVarLe(1, 1), false))
        assertTrue(s.excludeIntValue(0, 3, reason))
        assertTrue(s.excludeIntValues(0, longArrayOf(2, 4, 5), null))
        s.undoLogging = true
        s.beginLevel(0, fid = -1)
        assertTrue(s.tightenIntMax(0, 1, null))

        val atom = s.atomVarEq(0, 3)

        assertEquals(reason.toList(), s.atomAntecedentsDerived(atom)?.toList())
        assertEquals(0, s.atomLevelForConflict(atom))
        assertEquals(0, s.carvedAt(0, 3))
        assertNull(s.holeReasonFor(0, 4))
    }

    @Test
    fun `untrailed root holes should survive sibling scopes while conditional holes retract`() {
        val s = freshState(numVars = 2, hi = 9)
        s.undoLogging = false
        assertTrue(s.excludeIntValues(0, longArrayOf(2, 3, 4), null))
        s.undoLogging = true
        val root = s.mark()
        s.beginLevel(1, fid = -1)
        assertTrue(s.tightenIntMax(1, 1))
        val reason = intArrayOf(Lit.make(s.atomVarLe(1, 1), false))
        assertTrue(s.excludeIntValue(0, 6, reason))
        assertEquals(reason.toList(), s.holeReasonFor(0, 6)?.toList())

        s.undoTo(root)
        s.beginLevel(0, fid = -1)
        assertTrue(s.tightenIntMin(0, 5))
        val atom = s.atomVarEq(0, 3)

        assertEquals(0, s.atomLevelForConflict(atom))
        assertEquals(0, s.carvedAt(0, 3))
        assertNull(s.holeReasonFor(0, 3))
        assertFalse(s.holeHistHas(0, 6))
        assertTrue(6L in s.intDomains[0])
    }

    private fun assertReasonsCiteOnlyDeterminedAtoms(s: PropagationState, where: String) {
        for (id in 0 until s.atoms.intVar.size) {
            if (s.atomCurrentTruth(id) == null) continue
            val reason = s.atomAntecedentsDerived(id) ?: continue
            for (lit in reason) {
                val v = Lit.variable(lit)
                if (v < s.problem.numBoolVars) continue
                val citedId = v - s.problem.numBoolVars
                assertNotNull(
                    s.atomCurrentTruth(citedId),
                    "at $where: determined atom $id (var=${s.atoms.intVar[id]} ${s.atoms.kind[id]} " +
                        "${s.atoms.threshold[id]}) cites undetermined atom $citedId " +
                        "(var=${s.atoms.intVar[citedId]} ${s.atoms.kind[citedId]} ${s.atoms.threshold[citedId]})",
                )
            }
        }
    }

    @Test
    fun `a hole eq atom should keep its carve reason after a bound move widens back`() {
        val s = freshState(numVars = 2, hi = 6)
        val eqId = s.atomVarEq(0, 2) - s.problem.numBoolVars
        s.beginLevel(1, fid = -1)
        assertTrue(s.tightenIntMax(1, 1))
        s.beginLevel(0, fid = 0)
        val carveReason = intArrayOf(Lit.make(s.atomVarLe(1, 1), false))
        assertTrue(s.excludeIntValue(0, 2, carveReason))
        val carved = s.mark()
        s.beginLevel(0, fid = 1)
        assertTrue(s.tightenIntMin(0, 3))

        s.undoTo(carved)

        assertEquals(false, s.atomCurrentTruth(eqId))
        assertEquals(carveReason.toList(), assertNotNull(s.atomAntecedentsDerived(eqId)).toList())
        assertEquals(2, s.atomLevelForConflict(eqId))
        assertReasonsCiteOnlyDeterminedAtoms(s, "after backtrack")
    }

    // Stored levels are advisory and clamped on read, so a level above the live decision count is valid.
    private fun assertAtomTruthConsistent(s: PropagationState, where: String) {
        for (id in 0 until s.atoms.intVar.size) {
            val v = s.atoms.intVar[id]
            assertEquals(
                s.atomTruthOf(v, s.atoms.kind[id], s.atoms.threshold[id]),
                s.atomCurrentTruth(id),
                "stored atom truth diverged from the domain at $where: atom id=$id " +
                    "(var=$v kind=${s.atoms.kind[id]} k=${s.atoms.threshold[id]}) domain=${s.intDomains[v]}",
            )
        }
    }

    private fun randomDecision(s: PropagationState, v: Int, rng: Random): Boolean {
        val d = s.intDomains[v]
        if (d.min == d.max) return false
        s.levelToDecisionVar.add(s.problem.numBoolVars + v)
        s.currentLevel = s.levelToDecisionVar.size
        s.currentFactor = -1
        return when (rng.nextInt(3)) {
            0 -> s.tightenIntMin(v, rng.nextInt((d.min + 1).toInt(), (d.max + 1).toInt()).toLong())

            1 -> s.tightenIntMax(v, rng.nextInt(d.min.toInt(), d.max.toInt()).toLong())

            else -> {
                val value = rng.nextInt(d.min.toInt(), (d.max + 1).toInt()).toLong()
                s.excludeIntValue(v, value)
            }
        }
    }

    @Test
    fun `stored atom truth should match the live domain across push and pop`() {
        val numVars = 3
        val hi = 6
        val rng = Random(0x5eed)
        val s = freshState(numVars, hi)
        materializeAllAtoms(s, numVars, hi)
        assertAtomTruthConsistent(s, "root")
        val marks = ArrayDeque<PropagationState.LevelMark>()
        marks.addLast(s.mark())
        repeat(40) { step ->
            val pop = marks.size > 1 && rng.nextInt(3) == 0
            if (pop) {
                val target = rng.nextInt(0, marks.size - 1)
                while (marks.size > target + 1) marks.removeLast()
                s.undoTo(marks.last())
            } else {
                val v = rng.nextInt(numVars)
                if (randomDecision(s, v, rng)) marks.addLast(s.mark())
            }
            assertAtomTruthConsistent(s, "step=$step pop=$pop")
        }
    }

    @Test
    fun `a derived bound atom should explain through only the opposite bound that drives it`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 9), IntDomain(0, 9)),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 5),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 8),
            numBoolVars = 2,
        )
        val state = PropagationState(problem, Assumptions.None)
        state.pinBoolAsDecision(0, true)
        state.runToFixpoint(allFactors = false)

        val atomId = state.atomIdOf(state.atomVarGe(1, 3))

        assertEquals(true, state.atomCurrentTruth(atomId))
        assertEquals(1, state.atomLevelForConflict(atomId))
        val antecedents = requireNotNull(state.atomAntecedentsDerived(atomId)).toSet()
        assertTrue(Lit.make(state.atomVarLe(0, 5), false) in antecedents)
        assertFalse(Lit.make(state.atomVarGe(0, 5), false) in antecedents)
    }

    @Test
    fun `a learned clause over atom literals should unit propagate the implied int bound`() {
        val problem = intColumns(IntDomain(0, 9), IntDomain(0, 9))
        val state = PropagationState(problem, Assumptions.None)
        val clause = Clause(intArrayOf(Lit.make(state.atomVarGe(0, 5), true), Lit.make(state.atomVarGe(1, 7), true)))
        state.addLearnedClause(clause, lbd = 2)
        state.currentLevel = 1
        check(state.tightenIntMax(0, 4))

        val conflict = state.runToFixpoint(allFactors = false)

        assertNull(conflict)
        assertEquals(7, state.intDomains[1].min)
    }

    @Test
    fun `a clause satisfied by its blocker should not wake when its watched bound literal becomes false`() {
        val state = freshState(numVars = 3, hi = 9)
        val clause = state.addLearnedClause(Clause(IntArray(3) { Lit.make(state.atomVarGe(it, 5), true) }), lbd = 2)
        state.beginLevel(1, fid = -1)
        check(state.tightenIntMin(1, 5))
        assertNull(state.runToFixpoint(allFactors = false))

        check(state.tightenIntMax(0, 4))

        assertFalse(state.queuesWake(clause))
    }

    @Test
    fun `a clause found satisfied by its other watch should not wake again on the same false literal`() {
        val state = freshState(numVars = 3, hi = 9)
        val clause = state.addLearnedClause(Clause(IntArray(3) { Lit.make(state.atomVarGe(it, 5), true) }), lbd = 2)
        state.beginLevel(0, fid = -1)
        check(state.tightenIntMax(0, 4))
        assertNull(state.runToFixpoint(allFactors = false))
        check(state.tightenIntMin(2, 5))
        assertNull(state.runToFixpoint(allFactors = false))
        val beforeFalse = state.mark()
        check(state.tightenIntMax(1, 4))
        assertNull(state.runToFixpoint(allFactors = false))
        state.undoTo(beforeFalse)

        check(state.tightenIntMax(1, 4))

        assertFalse(state.queuesWake(clause))
    }

    @Test
    fun `a clause skipped while satisfied should propagate once backtracking clears its blocker`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 9) }, emptyArray()), nativeSat = false)
        session.addLearnedClause(Clause(IntArray(3) { session.boundGeLit(it, 5, positive = true) }), lbd = 2)
        session.pinIntAtLeast(1, 5)
        session.pinIntAtMost(0, 4)
        session.popToLevel(0)

        session.pinIntAtMost(0, 4)
        session.pinIntAtMost(2, 4)

        assertEquals(5, session.intDomain(1).min)
    }

    @Test
    fun `interrupting a wake with true blockers should still propagate the unblocked clause`() {
        val state = freshState(numVars = 2, hi = 255, numBoolVars = 2)
        val thresholds = IntArray(64) { state.atomVarGe(0, it.toLong() + 1) }
        val blocker = Lit.make(state.atomVarGe(1, 5), true)
        for (atom in thresholds) {
            state.addLearnedClause(Clause(intArrayOf(Lit.make(atom, false), blocker, Lit.make(0, true))), lbd = 2)
        }
        state.addLearnedClause(Clause(intArrayOf(Lit.make(thresholds.last(), false), Lit.make(1, true))), lbd = 2)
        state.beginLevel(1, fid = -1)
        check(state.tightenIntMin(1, 5))
        assertNull(state.runToFixpoint(allFactors = false))
        state.beginLevel(0, fid = -1)
        state.finiteMutationInterruptible = true
        state.finiteWork.cancellation = ExecutionControl {
            state.pendingFiniteMutation != null && state.atoms.truth[thresholds[15] - 2] == 1
        }

        assertFailsWith<FinitePropagationInterrupted> { state.tightenIntMin(0, 64) }
        assertNotNull(state.pendingFiniteMutation)
        assertNull(state.boolValues[1])
        state.finiteWork.cancellation = ExecutionControl.Never
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(true, state.boolValues[1])
        assertNull(state.boolValues[0])
    }

    @Test
    fun `raising a bound without crossing an existing looser atom should materialize no frontier atom`() {
        val state = freshState(numVars = 1, hi = 10)
        state.atomVarLe(0, 8)
        val before = state.atoms.intVar.size
        state.beginLevel(0, fid = -1)

        assertTrue(state.tightenIntMin(0, 3))

        assertEquals(before, state.atoms.intVar.size)
    }

    @Test
    fun `dual bound atoms should resolve to the decided order literal on conflict`() {
        for (lower in listOf(false, true)) {
            for (lazy in listOf(false, true)) {
                val state = freshState(numVars = 1, hi = 10)
                if (!lazy) {
                    if (lower) state.atomVarLe(0, 4) else state.atomVarGe(0, 6)
                }
                assertTrue(if (lower) state.setIntMinAsDecision(0, 5) else state.setIntMaxAsDecision(0, 5))
                val decidedAtom = if (lower) state.atomVarGe(0, 5) else state.atomVarLe(0, 5)
                val dualAtom = if (lower) state.atomVarLe(0, 4) else state.atomVarGe(0, 6)

                val result = state.conflictAnalyzer.analyzeConflictClause(
                    intArrayOf(Lit.make(decidedAtom, false), Lit.make(dualAtom, true)),
                )

                val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(result)
                assertTrue(learned.asserting, "lower=$lower lazy=$lazy")
                assertEquals(0, learned.backjumpLevel, "lower=$lower lazy=$lazy")
                assertEquals(listOf(Lit.make(decidedAtom, false)), learned.literals.toList(), "lower=$lower lazy=$lazy")
            }
        }
    }

    private fun PropagationState.queuesWake(factor: Int): Boolean =
        (0 until atoms.dirtyFactors.size).any { atoms.dirtyFactors[it] == factor }
}
