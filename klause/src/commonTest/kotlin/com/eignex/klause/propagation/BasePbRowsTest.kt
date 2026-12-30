package com.eignex.klause.propagation

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BasePbRowsTest {
    @Test
    fun `interrupted lazy PB explanation should retry with every required premise`() {
        val literals = IntArray(128) { Lit.make(it, true) }
        val row = Cardinality(literals, min = 126, max = 128)
        val session = PropagationSession(boolProblem(128, row), nativeSat = false)
        val state = session.explanationState
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(127, false))
        val marker = assertNotNull(state.booleanReasons.antecedentsAt(1))

        state.workLimit = state.work + 1
        assertNull(state.reasonOf(marker))
        assertTrue(state.runCancelled)

        state.runCancelled = false
        state.workLimit = Long.MAX_VALUE
        assertEquals(setOf(literals.first(), literals.last()), assertNotNull(state.reasonOf(marker)).toSet())
    }

    @Test
    fun `base watch ranges should extend past the signed index boundary`() {
        val counts = IntArray(131072) { 16384 }

        val offsets = basePbWatchOffsets(counts) {}

        assertEquals(1L shl 31, offsets.last())
    }

    @Test
    fun `base watch postings should keep distinct weights across page and block boundaries`() {
        val boundary = 1L shl 31
        val postings = BasePbPostings(boundary + 2)
        val indices = listOf(0L, 65535L, 65536L, boundary - 1, boundary, boundary + 1)

        for (index in indices) postings[index] = index + 1

        val visited = mutableListOf<Pair<Long, Long>>()
        for (range in listOf(0L..0L, 65535L..65536L, boundary - 1..boundary + 1)) {
            postings.forEachPosting(range.first, range.last + 1) { index, value -> visited.add(index to value) }
        }

        assertEquals(indices.map { it to it + 1 }, visited)
    }

    private fun pos(vararg vars: Int) = IntArray(vars.size) { Lit.make(vars[it], true) }

    @Test
    fun `weights across the signed word boundary should force the right terms after backtracking`() {
        val wide = Int.MAX_VALUE + 1L
        val row = PseudoBoolean(longArrayOf(wide + 1, wide, wide - 1, 2), pos(0, 1, 2, 3), PbOp.GE, wide + 2)
        val session = PropagationSession(boolProblem(4, row), nativeSat = false)

        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(listOf(true, false, null, null), (0..3).map(session::boolValue))
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        assertEquals(true, session.boolValue(3))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(listOf(false, true, null, null), (0..3).map(session::boolValue))
    }

    @Test
    fun `backtracking should restore wide slack across a narrow forced prefix`() {
        val wide = 1L shl 34
        val row = PseudoBoolean(longArrayOf(wide, wide, 3, 2), pos(0, 1, 2, 3), PbOp.GE, wide + 1)
        val session = PropagationSession(boolProblem(4, row), nativeSat = false)

        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        assertEquals(true, session.boolValue(3))
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))

        assertEquals(listOf(true, false, null, null), (0..3).map(session::boolValue))
    }

    @Test
    fun `base PB GE LE and EQ rows should propagate and restore slack across backtracking`() {
        // f0: 3*x0 + 2*x1 + 2*x2 >= 4  (GE, limit 3)
        // f1: 2*x1 + 3*x3 + 1*x4 <= 3  (LE, limit 3)
        // f2: 2*x0 + 1*x2 + 1*x4 = 2   (EQ, GE limit 2, LE limit 2)
        val problem = boolProblem(
            5,
            PseudoBoolean(longArrayOf(3, 2, 2), pos(0, 1, 2), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 3, 1), pos(1, 3, 4), PbOp.LE, 3),
            PseudoBoolean(longArrayOf(2, 1, 1), pos(0, 2, 4), PbOp.EQ, 2),
        )
        val session = PropagationSession(problem, nativeSat = false)
        assertNotNull(session.explanationState.basePbRows)

        // Level 1: x1 = true forces x3 = false via f1, leaving x0, x2, x4 open.
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertEquals(listOf(null, true, null, false, null), (0..4).map(session::boolValue))

        // Level 2 (branch A): x2 = false forces x0 = true via f0 and x4 = false via f2 (LE).
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        assertEquals(listOf(true, true, false, false, false), (0..4).map(session::boolValue))

        // Backtrack to level 1 and take branch B: x4 = true forces x0 = false via f2 (LE) and x2 = true via f0.
        session.popToLevel(1)
        assertEquals(listOf(null, true, null, false, null), (0..4).map(session::boolValue))
        assertIs<PropagationResult.Implied>(session.pinBool(4, true))
        assertEquals(listOf(false, true, true, false, true), (0..4).map(session::boolValue))

        // Backtrack to root and trigger a conflict: x3 = true forces x1 = false, x4 = false (f1),
        // then x0 = true, x2 = true (f0), violating f2 (LE).
        session.popToLevel(0)
        assertEquals(listOf(null, null, null, null, null), (0..4).map(session::boolValue))
        assertIs<PropagationResult.Unsat>(session.pinBool(3, true))
    }

    @Test
    fun `base PB rows with negative weights and opposite polarity aliases should propagate soundly`() {
        // 1*x0 + 3*(~x0) + 4*x1 - 2*x2 >= 4  <=>  2*(~x0) + 4*x1 + 2*(~x2) >= 5 (limit 3)
        val factor = PseudoBoolean(
            longArrayOf(1, 3, 4, -2),
            intArrayOf(Lit.make(0, true), Lit.make(0, false), Lit.make(1, true), Lit.make(2, true)),
            PbOp.GE,
            4,
        )
        val session = PropagationSession(boolProblem(3, factor), nativeSat = false)

        assertEquals(true, session.boolValue(1))
        assertNull(session.boolValue(0))
        assertNull(session.boolValue(2))

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(false, session.boolValue(2))

        session.popToLevel(0)
        assertEquals(true, session.boolValue(1))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `base PB rows should handle root tight root infeasible and tautological constraints`() {
        val tight = boolProblem(2, PseudoBoolean(longArrayOf(5, 1), pos(0, 1), PbOp.GE, 5))
        val tightSession = PropagationSession(tight, nativeSat = false)
        assertEquals(true, tightSession.boolValue(0))
        assertNull(tightSession.boolValue(1))

        val infeasible = boolProblem(2, PseudoBoolean(longArrayOf(2, 1), pos(0, 1), PbOp.GE, 4))
        assertTrue(PropagationSession(infeasible, nativeSat = false).isUnsatAtRoot)

        val cancelledInfeasible = boolProblem(
            1,
            PseudoBoolean(longArrayOf(3, -3), intArrayOf(Lit.make(0, true), Lit.make(0, true)), PbOp.EQ, 1),
        )
        assertTrue(PropagationSession(cancelledInfeasible, nativeSat = false).isUnsatAtRoot)

        val tautology = boolProblem(
            2,
            PseudoBoolean(longArrayOf(2, 2), pos(0, 1), PbOp.GE, 0),
            PseudoBoolean(longArrayOf(2, 2), pos(0, 1), PbOp.LE, 5),
        )
        val tautSession = PropagationSession(tautology, nativeSat = false)
        assertNull(tautSession.explanationState.basePbRows)
        assertIs<PropagationResult.Implied>(tautSession.pinBool(0, false))
        assertIs<PropagationResult.Implied>(tautSession.pinBool(1, false))
    }

    @Test
    fun `base PB lazy deduction should omit harmless literals and lift excess lower level weight`() {
        // 3*(~x0) + 2*(~x1) + 5*(~x2) + 4*(~x3) >= 6 (limit 8).
        val factor = PseudoBoolean(longArrayOf(3, 2, 5, 4), IntArray(4) { Lit.make(it, false) }, PbOp.GE, 6)
        val session = PropagationSession(boolProblem(4, factor), nativeSat = false)
        val state = session.explanationState

        // Level 1: x0 = false (harmless). Level 2: x1 = true (slack 8 -> 6 >= 5, no deduction yet).
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertNull(session.boolValue(3))

        // Level 3: x2 = true drops slack 6 -> 1 < 4, forcing x3 = false with excess 4 - 1 - 1 = 2.
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        assertEquals(false, session.boolValue(3))
        val raw = state.booleanReasons.antecedentsAt(3)
        assertTrue(isLazyReason(raw))
        val clause = checkNotNull(state.reasonOf(raw)).toSet()
        // x0=false is harmless; x1=true (level 2, weight 2 <= excess 2) lifts out, leaving ~x2 alone.
        assertEquals(setOf(Lit.make(2, false)), clause)
    }

    @Test
    fun `base PB conflict reason should lift excess lower level weight`() {
        // f0: 1*x1 + 4*x2 + 4*x3 <= 6 (limit 6)
        // f1: 3*x2 + 3*x3 + 2*x4 >= 5 (limit 3)
        val problem = boolProblem(
            5,
            PseudoBoolean(longArrayOf(1, 4, 4), pos(1, 2, 3), PbOp.LE, 6),
            PseudoBoolean(longArrayOf(3, 3, 2), pos(2, 3, 4), PbOp.GE, 5),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        assertNull(state.runToFixpoint(allFactors = true))

        // Level 1: x1 = true drops f0 slack 6 -> 5 (no deduction).
        assertTrue(state.pinBoolAsDecision(1, true))
        assertNull(state.runToFixpoint(allFactors = false))
        // Level 2: x4 = false drops f1 slack 3 -> 1, forcing x2 and x3 true; f0 conflicts (slack -3, excess 2).
        assertTrue(state.pinBoolAsDecision(4, false))
        assertNotNull(state.runToFixpoint(allFactors = false))

        // f0's conflict lifts out x1=true (level 1, weight 1 <= excess 2), keeping only ~x2 and ~x3.
        val conflict = checkNotNull(state.factorAt(0).conflictReason(state, 0)).toSet()
        assertEquals(setOf(Lit.make(2, false), Lit.make(3, false)), conflict)
    }

    @Test
    fun `base PB equality should explain deductions from each half independently`() {
        // 2*x0 + 2*x1 + 2*x2 = 2 (GE limit 4, LE limit 2).
        val factor = PseudoBoolean(longArrayOf(2, 2, 2), pos(0, 1, 2), PbOp.EQ, 2)
        val session = PropagationSession(boolProblem(3, factor), nativeSat = false)
        val state = session.explanationState

        // LE half: x0 = true forces x1 = false and x2 = false, citing ~x0.
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(false, session.boolValue(1))
        assertEquals(
            setOf(Lit.make(0, false)),
            checkNotNull(state.reasonOf(state.booleanReasons.antecedentsAt(1))).toSet(),
        )

        // GE half: x0 = false and x1 = false force x2 = true, citing x0 and x1.
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(
            setOf(Lit.make(0, true), Lit.make(1, true)),
            checkNotNull(state.reasonOf(state.booleanReasons.antecedentsAt(2))).toSet(),
        )
    }

    @Test
    fun `base PB store should prove exact optima and unsat with both pure CDCL and PB learning`() {
        val factors = listOf(
            PseudoBoolean(longArrayOf(3, 2, 2, 1), pos(0, 1, 2, 3), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 3, 2, 1), pos(1, 2, 3, 4), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(3, 2, 2, 1), pos(2, 3, 4, 5), PbOp.LE, 5),
            PseudoBoolean(longArrayOf(2, 2, 3, 1), pos(0, 3, 4, 5), PbOp.EQ, 4),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(5, false))),
        )
        val problem = Problem(6, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(4, 2, 5, 3, 6, 1), longArrayOf())

        val cdcl = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(problem).minimize(objective, BacktrackParams(pbLearning = false, randomSeed = 1L)),
        )
        val pb = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(problem).minimize(objective, BacktrackParams(pbLearning = true, randomSeed = 1L)),
        )
        assertEquals(cdcl.objective, pb.objective)

        val php = ArrayList<PseudoBoolean>()
        for (p in 0 until 4) {
            php.add(PseudoBoolean(LongArray(3) { 1L }, IntArray(3) { Lit.make(p * 3 + it, true) }, PbOp.GE, 1))
        }
        for (h in 0 until 3) {
            php.add(PseudoBoolean(LongArray(4) { 1L }, IntArray(4) { Lit.make(it * 3 + h, true) }, PbOp.LE, 1))
        }
        val phpProblem = Problem(12, 0, emptyArray(), php).bake()
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(phpProblem).solve(BacktrackParams(pbLearning = false, randomSeed = 1L)),
        )
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(phpProblem).solve(BacktrackParams(pbLearning = true, randomSeed = 1L)),
        )
    }

    @Test
    fun `staged root propagation over base PB rows should resume cleanly across pause slices`() {
        val n = 80
        val factors = ArrayList<PseudoBoolean>(n)
        factors.add(PseudoBoolean(longArrayOf(3, 1), pos(0, 1), PbOp.GE, 3))
        for (i in 0 until n - 1) {
            factors.add(
                PseudoBoolean(
                    longArrayOf(2, 2, 1),
                    intArrayOf(Lit.make(i, false), Lit.make(i + 1, true), Lit.make((i + 2) % n, true)),
                    PbOp.GE,
                    3,
                ),
            )
        }
        val problem = Problem(n, 0, emptyArray(), factors)
        var pauses = 0
        var slicePolls = 0
        var allowPause = false
        val pauseControl = object : ExecutionControl() {
            override val stopPolling = StopPolling(1)
            override fun isCancelled(): Boolean {
                if (!allowPause) return false
                if (++slicePolls >= 2) {
                    pauses++
                    return true
                }
                return false
            }
        }
        val prep = PropagationPreparation(problem, pauseControl, propagationCancelFloor = 0, pbLearning = false)
        var session: PropagationSession? = null
        var steps = 0
        while (session == null) {
            allowPause = prep.rootStarted
            slicePolls = 0
            session = prep.advance()
            steps++
            assertTrue(steps < 5000, "staged preparation failed to complete")
        }
        assertTrue(pauses > 0, "expected pause polling during staged root propagation")
        for (v in 0 until n) assertEquals(true, session.boolValue(v), "x$v should be forced true")
    }

    @Test
    fun `base PB rows should manage cardinality bounds duplicate literals and infeasible bounds`() {
        val problem = boolProblem(
            5,
            Cardinality(pos(0, 1, 2, 3), min = 2, max = 3),
            Cardinality(intArrayOf(Lit.make(2, true), Lit.make(3, false), Lit.make(4, true)), min = 1, max = 2),
        )
        val session = PropagationSession(problem, nativeSat = false)
        assertNotNull(session.explanationState.basePbRows)

        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        assertEquals(false, session.boolValue(3))
        assertEquals(false, session.boolValue(4))

        val infeasible = boolProblem(
            1,
            Cardinality(intArrayOf(Lit.make(0, true), Lit.make(0, false)), min = 2, max = 2),
        )
        assertTrue(PropagationSession(infeasible, nativeSat = false).isUnsatAtRoot)

        val dupes = boolProblem(
            2,
            Cardinality(intArrayOf(Lit.make(0, true), Lit.make(0, false), Lit.make(0, false)), min = 2, max = 2),
        )
        val dupSession = PropagationSession(dupes, nativeSat = false)
        assertEquals(false, dupSession.boolValue(0))
    }

    private fun wideRootPbProblem(n: Int = 4096): Problem {
        val row = PseudoBoolean(
            LongArray(n) { if (it == 0) n.toLong() else 1L },
            IntArray(n) { Lit.make(it, true) },
            PbOp.GE,
            n.toLong(),
        )
        return boolProblem(n, row)
    }

    @Test
    fun `staged root base PB trail sweep should charge steps and work on empty posting lists`() {
        val n = 4096
        val state = PropagationState(wideRootPbProblem(n), Assumptions.None)
        for (v in 0 until n) assertTrue(state.pinBool(v, true))
        val basePb = assertNotNull(state.basePbRows)
        val workBefore = state.work

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        val workDelta = state.work - workBefore
        assertTrue(basePb.bcpHead in 1..PROPAGATION_PREPARATION_BATCH_SIZE)
        assertTrue(workDelta in basePb.bcpHead.toLong()..PROPAGATION_PREPARATION_BATCH_SIZE.toLong())
        assertTrue(state.rootFixpointPending)

        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertEquals(n, basePb.bcpHead)
    }

    @Test
    fun `staged root base PB trail sweep should poll stops on empty posting lists`() {
        val n = 4096
        val state = PropagationState(wideRootPbProblem(n), Assumptions.None)
        for (v in 0 until n) assertTrue(state.pinBool(v, true))
        val basePb = assertNotNull(state.basePbRows)
        var polls = 0
        val stopOnFirst = object : ExecutionControl() {
            override val stopPolling = StopPolling(1)
            override fun isCancelled(): Boolean {
                polls++
                return true
            }
        }

        assertNull(state.advanceRootFixpoint(stopOnFirst))
        assertTrue(polls > 0, "expected empty posting list sweep to poll cancellation")
        assertTrue(basePb.bcpHead < PROPAGATION_PREPARATION_BATCH_SIZE)
        assertFalse(state.runCancelled)
        assertTrue(state.rootFixpointPending)

        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertEquals(n, basePb.bcpHead)
    }

    @Test
    fun `staged root base PB conflict collection should respect batch size and stop polling`() {
        val state = PropagationState(wideRootPbProblem(), Assumptions.None)
        assertTrue(state.pinBool(0, false))
        var polls = 0
        val stopOnFirst = object : ExecutionControl() {
            override val stopPolling = StopPolling(1)
            override fun isCancelled(): Boolean {
                polls++
                return true
            }
        }
        val stopWorkBefore = state.work

        assertNull(state.advanceRootFixpoint(stopOnFirst))
        assertTrue(polls > 0, "expected conflict collection to poll cancellation")
        assertTrue(state.work - stopWorkBefore < PROPAGATION_PREPARATION_BATCH_SIZE.toLong())
        assertFalse(state.runCancelled)
        assertTrue(state.rootFixpointPending)

        var conflict: IntArray? = null
        var batches = 0
        while (conflict == null) {
            val batchBefore = state.work
            conflict = state.advanceRootFixpoint(ExecutionControl.Never)
            assertTrue(state.work - batchBefore <= PROPAGATION_PREPARATION_BATCH_SIZE.toLong())
            batches++
            assertTrue(batches < 100, "staged conflict collection failed to complete")
        }
        assertTrue(batches > 1, "expected wide conflict collection to span multiple batches")
        assertEquals(emptyList(), conflict.toList())
    }

    @Test
    fun `staged base PB conflict collection should preserve decision levels across pauses and reset on retraction`() {
        val n = 1024
        val weights = LongArray(n) {
            when (it) {
                0, 1 -> 500L
                2 -> 300L
                else -> 1L
            }
        }
        val row = PseudoBoolean(weights, IntArray(n) { Lit.make(it, true) }, PbOp.GE, 1519L)
        val state = PropagationState(boolProblem(n, row), Assumptions.None)
        state.undoLogging = true
        assertNull(state.runToFixpoint(allFactors = true))

        assertTrue(state.pinBoolAsDecision(n - 1, false))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(state.pinBoolAsDecision(2, false))
        assertNull(state.runToFixpoint(allFactors = false))
        val level2Mark = state.mark()

        assertTrue(state.pinBoolAsDecision(0, false))
        assertTrue(state.pinBoolAsDecision(1, false))
        val basePb = assertNotNull(state.basePbRows)
        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertTrue(basePb.hasPendingConflict)

        state.undoTo(level2Mark)
        assertFalse(basePb.hasPendingConflict)
        assertTrue(state.pinBoolAsDecision(0, true))
        assertNull(state.runToFixpoint(allFactors = false))

        state.undoTo(level2Mark)
        assertTrue(state.pinBoolAsDecision(0, false))
        assertTrue(state.pinBoolAsDecision(1, false))
        var conflict: IntArray? = null
        var batches = 0
        while (conflict == null) {
            conflict = state.advanceRootFixpoint(ExecutionControl.Never)
            batches++
            assertTrue(batches < 32, "staged non-root conflict collection failed to complete")
        }
        assertTrue(batches > 1)
        assertEquals(setOf(1, 2, 3, 4), conflict.toSet())
    }
}
