package com.eignex.klause.propagation

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ConflictAnalyzerTest {
    @Test
    fun `a two decision conflict should learn both decisions and backjump to the earlier level`() {
        val session = PropagationSession(
            clauses(
                3,
                intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true)),
                intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false)),
            ),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        val unsat = assertIs<PropagationResult.Unsat>(session.pinBool(1, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(unsat.learnedClause)
        assertEquals(setOf(Lit.make(0, false), Lit.make(1, false)), learned.literals.toSet())
        assertEquals(1, learned.backjumpLevel)
        assertEquals(2, learned.lbd)
    }

    @Test
    fun `a decision against an implied pin should learn nothing`() {
        for (explained in listOf(true, false)) {
            val clause = if (explained) {
                intArrayOf(Lit.make(0, false), Lit.make(1, true))
            } else {
                intArrayOf(Lit.make(0, true), Lit.make(2, true))
            }
            val session = PropagationSession(clauses(3, clause, intArrayOf(Lit.make(1, true), Lit.make(2, true))))
            assertIs<PropagationResult.Implied>(session.pinBool(0, true))
            if (!explained) assertIs<PropagationResult.Implied>(session.implyBool(1, true))

            val unsat = assertIs<PropagationResult.Unsat>(session.pinBool(1, false))

            assertNull(unsat.learnedClause as? ConflictAnalyzer.AnalysisResult.LearnedConstraint)
        }
    }

    @Test
    fun `PB enablement without a PB row should learn the minimized first UIP clause`() {
        for (nativeSat in listOf(false, true)) {
            val session = redundantLiteralSession(rowSource = false, nativeSat, pbLearning = true)
            assertIs<PropagationResult.Implied>(session.pinBool(0, true))

            val unsat = assertIs<PropagationResult.Unsat>(session.pinBool(2, true))

            val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(unsat.learnedClause)
            assertEquals(setOf(Lit.make(0, false), Lit.make(2, false)), learned.literals.toSet(), "native=$nativeSat")
        }
    }

    @Test
    fun `a clause from PB resolution should drop a literal its antecedents imply`() {
        val session = redundantLiteralSession(rowSource = true, nativeSat = false, pbLearning = true)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        val unsat = assertIs<PropagationResult.Unsat>(session.pinBool(2, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(unsat.learnedClause)
        assertEquals(setOf(Lit.make(0, false), Lit.make(2, false)), learned.literals.toSet())
        assertEquals(1, learned.backjumpLevel)
        assertTrue(learned.asserting)
    }

    @Test
    fun `minimizing a derived clause below the conflict level should keep it asserting`() {
        val state = PropagationState(Problem(4, 0, emptyArray(), emptyArray()), Assumptions.None)
        state.currentLevel = 1
        assertTrue(state.pinBool(0, true))
        assertTrue(state.pinBool(1, true))
        state.currentLevel = 2
        assertTrue(state.pinBool(2, true, intArrayOf(Lit.make(0, false), Lit.make(1, false))))
        state.currentLevel = 3
        assertTrue(state.pinBool(3, true))
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 4
            override fun levelOf(v: Int): Int = state.booleanReasons.levelAt(v)
            override fun antecedentsOf(v: Int): IntArray? = state.reasonOf(state.booleanReasons.antecedentsAt(v))
        }
        val derived = intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false))

        val finished = assertNotNull(ClauseResolvent(state, graph).finishDerived(derived, currentLevel = 3))

        assertTrue(finished.asserting)
        assertEquals(1, finished.backjumpLevel)
        assertEquals(derived.toSet(), finished.literals.toSet())
    }

    // x0 implies x1 and x2 implies x3 and x4, so the first-UIP clause (not x0 or not x1 or not x2) carries not x1
    // redundantly. The optional cardinality row over unrelated variables is a source the PB resolvent loads with
    // coefficients.
    private fun redundantLiteralSession(rowSource: Boolean, nativeSat: Boolean, pbLearning: Boolean) =
        PropagationSession(Problem(8, 0, emptyArray(), buildList<Factor> {
            add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))))
            add(Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))))
            add(Clause(intArrayOf(Lit.make(2, false), Lit.make(4, true))))
            add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(3, false), Lit.make(4, false))))
            if (rowSource) add(Cardinality((5 until 8).map { Lit.make(it, true) }.toIntArray(), min = 1, max = 2))
        }.toTypedArray()), nativeSat = nativeSat, pbLearning = pbLearning)

    private fun clauses(numBoolVars: Int, vararg literals: IntArray) = boolProblem(
        numBoolVars,
        *Array<Factor>(literals.size) { Clause(literals[it]) },
    )

    @Test
    fun `a conflict should take its level from its own path and not the previous analysis`() {
        // x1 >= 1 and x2 >= 1 force x3 >= 3, breaking x0 + x1 + x3 <= 6 with x0 >= 3; the second
        // conflict must resolve x3 >= 3 back to x1's decision for the clause to assert.
        val problem = intProblem(
            Array(4) { IntDomain(0, 5) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 3), LinearOp.LE, 6),
            Linear(intArrayOf(1, -1, -1), intArrayOf(3, 1, 2), LinearOp.GE, 1),
        )
        val state = recordingState(problem)
        val root = state.mark()
        fun propagateToConflict() {
            state.currentFactor = 1
            check(state.factorAt(1).propagate(state, 1))
            state.currentFactor = 0
            check(!state.factorAt(0).propagate(state, 0))
        }
        check(state.setIntMinAsDecision(2, 1) && state.tightenIntMin(0, 3) && state.setIntMinAsDecision(1, 1))
        propagateToConflict()
        state.conflictAnalyzer.analyze(0)
        state.undoTo(root)
        check(state.setIntMinAsDecision(2, 1) && state.setIntMinAsDecision(0, 3) && state.setIntMinAsDecision(1, 1))
        propagateToConflict()

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(state.conflictAnalyzer.analyze(0))

        assertTrue(learned.asserting)
        assertEquals(2, learned.backjumpLevel)
    }

    private fun atomGeState(levels: IntArray, ants: Array<IntArray?>? = null,
        pbLearning: Boolean = false): PropagationState {
        val n = levels.size
        val problem = intColumns(*Array(n) { IntDomain(0, 10) })
        val state = PropagationState(problem, Assumptions.None, pbLearning = pbLearning)
        state.undoLogging = true
        for (v in 0 until n) {
            state.currentLevel = levels[v]
            check(state.tightenIntMin(v, 5, ants?.get(v))) { "tighten v$v failed" }
            val atomVar = state.atomVarGe(v, 5)
            check(atomVar == v) { "expected atom var id $v, got $atomVar" }
        }
        return state
    }

    private fun levelOf(state: PropagationState, v: Int): Int = if (v < state.problem.numBoolVars) {
        state.booleanReasons.levelAt(v)
    } else {
        state.atomLevelForConflict(v - state.problem.numBoolVars)
    }

    private fun negAtom(i: Int) = Lit.make(i, false)

    private fun varsOf(literals: IntArray): Set<Int> = literals.map { Lit.variable(it) }.toSet()

    @Test
    fun `PB enablement without source Booleans should retain containing cancellation`() {
        val state = atomGeState(intArrayOf(1, 2), pbLearning = true)
        state.currentLevel = 2
        state.finiteWork.cancellation = ExecutionControl { true }

        val result = state.conflictAnalyzer.analyzeConflictClause(intArrayOf(negAtom(0), negAtom(1)))

        assertIs<ConflictAnalyzer.AnalysisResult.NotApplicable>(result)
        assertTrue(state.runCancelled)
    }

    @Test
    fun `conflict level should come from the seed reason not the stale current level`() {
        val state = atomGeState(intArrayOf(1, 2))
        state.currentLevel = 5
        val fid = state.addLearnedClause(Clause(intArrayOf(negAtom(0), negAtom(1))), lbd = 2)

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(state.conflictAnalyzer.analyze(fid))
        assertEquals(setOf(0, 1), varsOf(learned.literals))
        assertTrue(learned.asserting)
        assertEquals(1, learned.backjumpLevel)
        assertEquals(2, learned.lbd)
    }

    @Test
    fun `1UIP analysis should resolve an implied atom through its antecedents`() {
        val state = atomGeState(
            intArrayOf(1, 2, 2),
            arrayOf(null, intArrayOf(negAtom(0)), null),
        )
        state.currentLevel = 2
        val fid = state.addLearnedClause(Clause(intArrayOf(negAtom(1), negAtom(2))), lbd = 2)

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(state.conflictAnalyzer.analyze(fid))
        assertEquals(setOf(0, 2), varsOf(learned.literals))
        assertEquals(1, learned.backjumpLevel)
        assertTrue(learned.asserting)
    }

    @Test
    fun `two conflict-level atom leaves should yield a non-asserting clause`() {
        val state = atomGeState(intArrayOf(2, 2))
        state.currentLevel = 2
        val fid = state.addLearnedClause(Clause(intArrayOf(negAtom(0), negAtom(1))), lbd = 1)

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(state.conflictAnalyzer.analyze(fid))
        assertEquals(setOf(0, 1), varsOf(learned.literals))
        assertEquals(
            2,
            learned.literals.count { levelOf(state, Lit.variable(it)) == 2 },
        )
        assertTrue(!learned.asserting)
    }

    @Test
    fun `native pure boolean resolution should learn minimized 1UIP across consecutive conflicts`() {
        val problem = clauses(
            6,
            intArrayOf(Lit.make(0, false), Lit.make(1, true)),
            intArrayOf(Lit.make(2, false), Lit.make(3, true)),
            intArrayOf(Lit.make(2, false), Lit.make(4, true)),
            intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(3, false), Lit.make(4, false)),
            intArrayOf(Lit.make(5, false), Lit.make(0, true)),
            intArrayOf(Lit.make(5, false), Lit.make(1, false)),
        )
        val session = PropagationSession(problem, nativeSat = true)

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        val first = assertIs<PropagationResult.Unsat>(session.pinBool(2, true))
        val firstLearned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(first.learnedClause)
        assertEquals(setOf(Lit.make(0, false), Lit.make(2, false)), firstLearned.literals.toSet())
        assertEquals(1, firstLearned.backjumpLevel)
        assertTrue(firstLearned.asserting)

        session.popToLevel(0)
        val second = assertIs<PropagationResult.Unsat>(session.pinBool(5, true))
        val secondLearned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(second.learnedClause)
        assertEquals(setOf(Lit.make(5, false)), secondLearned.literals.toSet())
        assertEquals(0, secondLearned.backjumpLevel)
        assertTrue(secondLearned.asserting)
    }

    @Test
    fun `enabling position tracking after native pins should backfill earlier trail positions`() {
        val problem = clauses(
            4,
            intArrayOf(Lit.make(0, false), Lit.make(1, true)),
            intArrayOf(Lit.make(1, false), Lit.make(2, true)),
        )
        val session = PropagationSession(problem, nativeSat = true)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        val state = session.explanationState

        state.enableBoolPositionTracking()

        val pos0 = state.booleanReasons.positionAt(0)
        val pos1 = state.booleanReasons.positionAt(1)
        val pos2 = state.booleanReasons.positionAt(2)
        assertTrue(pos0 < pos1 && pos1 < pos2)
    }

    @Test
    fun `nested inherited flat learned pins should minimize identically without copying pin reasons`() {
        val problem = Problem(4, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val b0 = Lit.make(0, false)
        val b1 = Lit.make(1, false)
        val b2 = Lit.make(2, false)
        val b3 = Lit.make(3, false)
        val xGe6 = session.boundGeLit(0, 6, positive = true)
        val yGe6 = session.boundGeLit(1, 6, positive = true)
        // 4-literal clauses record lazy flat-clause pin reasons with forced variables x>=6 and y>=6.
        session.addLearnedClause(Clause(intArrayOf(b0, b1, b2, xGe6)), lbd = 3)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        val xGe4 = session.boundGeLit(0, 4, positive = true)
        session.addLearnedClause(Clause(intArrayOf(b0, b1, Lit.negate(xGe4), yGe6)), lbd = 3)
        val yGe4 = session.boundGeLit(1, 4, positive = true)
        assertIs<PropagationResult.Implied>(session.pinBool(3, true))

        val state = session.explanationState
        val unsat = assertIs<PropagationResult.Unsat>(
            session.addLearnedClause(Clause(intArrayOf(b0, b1, b2, Lit.negate(yGe4), b3)), lbd = 4),
        )
        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(unsat.learnedClause)
        assertTrue(state.lazyReasonMemo.isEmpty())
        assertEquals(setOf(b0, b1, b2, b3), learned.literals.toSet())

        val copyGraph = object : ReasonGraph {
            override fun universeSize(): Int = state.conflictAnalyzer.universeSize()
            override fun levelOf(v: Int): Int = state.conflictAnalyzer.levelOf(v)
            override fun antecedentsOf(v: Int): IntArray? = state.conflictAnalyzer.antecedentsOf(v)
        }
        val expected = ClauseMinimizer(state, copyGraph).reduce(
            IntArrayList(5).apply {
                add(b0)
                add(b1)
                add(b2)
                add(Lit.negate(yGe4))
                add(b3)
            },
            currentLevel = 4,
        )
        assertEquals(expected.toSet(), learned.literals.toSet())
    }
}
