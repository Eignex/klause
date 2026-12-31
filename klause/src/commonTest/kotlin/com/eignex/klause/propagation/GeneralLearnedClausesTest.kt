package com.eignex.klause.propagation

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GeneralLearnedClausesTest {

    @Test
    fun `mixed Boolean and integer atom clauses chain through flat BCP without general watch entries`() {
        val problem = Problem(2, 3, Array(3) { IntDomain(0, 10) }, emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val xLe3 = session.boundLeLit(0, 3, positive = true)
        val yGe6 = session.boundGeLit(1, 6, positive = true)
        val zNe4 = session.equalityLit(2, 4, positive = false)
        val zEq7 = session.equalityLit(2, 7, positive = true)
        // b0 -> x <= 3, x <= 3 -> y >= 6, y >= 6 -> z != 4, (b1 \/ z != 4 -> z == 7)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), xLe3)), lbd = 2)
        session.addLearnedClause(Clause(intArrayOf(Lit.negate(xLe3), yGe6)), lbd = 2)
        session.addLearnedClause(Clause(intArrayOf(Lit.negate(yGe6), zNe4)), lbd = 2)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(1, false), Lit.negate(zNe4), zEq7)), lbd = 3)

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(3L, session.intDomain(0).max)
        assertEquals(6L, session.intDomain(1).min)
        assertFalse(4L in session.intDomain(2))
        assertEquals(0L, session.intDomain(2).min)

        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertEquals(IntDomain(7, 7), session.intDomain(2))
        for (posting in session.explanationState.atoms.watchersByLit) assertEquals(0, posting?.size ?: 0)
        assertNotNull(session.explanationState.generalLearnedClauses)
    }

    @Test
    fun `long integer atom clauses move watches and produce sound 1UIP conflicts via lazy reasons`() {
        val problem = Problem(3, 3, Array(3) { IntDomain(0, 10) }, emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val xGe5 = session.boundGeLit(0, 5, positive = true)
        val yLe4 = session.boundLeLit(1, 4, positive = true)
        val zGe7 = session.boundGeLit(2, 7, positive = true)
        val zLe6 = session.boundLeLit(2, 6, positive = true)
        // 5-literal clause uses lazy atom reason when forcing z >= 7: (!b0 \/ !b1 \/ !b2 \/ !(x >= 5) \/ z >= 7)
        session.addLearnedClause(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.negate(xGe5), zGe7)),
            lbd = 4,
        )
        // 5-literal clause conflicts once z >= 7, x >= 5, and y <= 4: (!b0 \/ !b1 \/ !(y <= 4) \/ !(x >= 5) \/ z <= 6)
        session.addLearnedClause(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.negate(yLe4), Lit.negate(xGe5), zLe6)),
            lbd = 4,
        )

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(1, 4))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        val unsat = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(0, 5))
        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(unsat.learnedClause)
        assertTrue(learned.asserting)
        assertTrue(learned.literals.isNotEmpty())
        assertTrue(learned.backjumpLevel < 5)

        // Backjump and assert the learned clause; the conflicting assignment must now be excluded.
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(session.addLearned(learned))
        assertTrue(session.intDomain(0).max < 5L)
    }

    @Test
    fun `interior value exclusion wakes equality atom watches and backtracks cleanly`() {
        val problem = Problem(1, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val xEq5 = session.equalityLit(0, 5, positive = true)
        val yGe8 = session.boundGeLit(1, 8, positive = true)
        // x == 5 \/ y >= 8  (so excluding 5 from x forces y >= 8)
        session.addLearnedClause(Clause(intArrayOf(xEq5, yGe8)), lbd = 2)

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        val state = session.explanationState
        state.currentLevel = 1
        state.currentFactor = -1
        assertTrue(state.excludeIntValue(0, 5))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(8L, session.intDomain(1).min)

        session.popToLevel(0)
        assertTrue(5L in session.intDomain(0))
        assertEquals(0L, session.intDomain(1).min)
    }

    @Test
    fun `flat atom clauses recheck after backtracking past a shallower false premise`() {
        val problem = Problem(1, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val xGe5 = session.boundGeLit(0, 5, positive = true)
        val yLe3 = session.boundLeLit(1, 3, positive = true)
        // Establish x >= 5 at root, then add !(x >= 5) \/ y <= 3 at level 1.
        assertIs<PropagationResult.Implied>(session.addLearnedClause(Clause(intArrayOf(xGe5)), lbd = 1))
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(
            session.addLearnedClause(Clause(intArrayOf(Lit.negate(xGe5), yLe3)), lbd = 2),
        )
        assertEquals(3L, session.intDomain(1).max)

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(3L, session.intDomain(1).max)
    }

    @Test
    fun `flat watch cleanup releases retired Boolean and integer atom postings under small grants`() {
        val problem = Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val b0 = Lit.make(0, true)
        val ge5 = session.boundGeLit(0, 5, positive = true)
        val le7 = session.boundLeLit(0, 7, positive = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(b0, ge5)), lbd = 9) }
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(ge5, le7)), lbd = 9) }
        session.addLearnedClause(Clause(intArrayOf(b0, le7)), lbd = 2, permanent = true)

        repeat(8) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false } }
        assertEquals(1, session.activeLearnedClauseCount)

        val flat = assertNotNull(session.explanationState.generalLearnedClauses)
        val beforeCap = flat.watchBackingCapacity(ge5)
        repeat(128) {
            val before = session.work
            session.compactLearnedClauses(256L, 1024L, { false }) { _, _ -> true }
            assertTrue(session.work - before <= 256L)
        }

        assertEquals(0, flat.watchPostingSize(ge5))
        assertEquals(1, flat.watchPostingSize(b0))
        assertEquals(1, flat.watchPostingSize(le7))
        assertTrue(flat.watchBackingCapacity(ge5) < beforeCap)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(7L, session.intDomain(0).max)
    }

    @Test
    fun `mid search compaction remaps aliased lazy atom reasons strictly once`() {
        val problem = Problem(5, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val xGe5 = session.boundGeLit(0, 5, positive = true)
        val yLe3 = session.boundLeLit(1, 3, positive = true)
        val yGe6 = session.boundGeLit(1, 6, positive = true)
        val yLe5 = session.boundLeLit(1, 5, positive = true)
        // Row 0 is dropped so kept rows shift down: row 1 -> 0 and row 2 -> 1.
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make(4, true))), lbd = 9)
        // Kept decoy row at index 1 (shifts to 0) references unassigned b4.
        session.addLearnedClause(Clause(intArrayOf(Lit.make(4, false), yLe3)), lbd = 2, permanent = true)
        // 5-literal clause at index 2 (shifts to 1) forces y >= 6 via a lazy marker aliased across atoms.ant and
        // intMinAntecedents. Double-remapping 2 -> 1 -> 0 would point it at the b4 decoy row instead.
        session.addLearnedClause(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.negate(xGe5), yGe6)),
            lbd = 4,
        )

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(0, 5))
        assertEquals(6L, session.intDomain(1).min)

        // Compact while the aliased lazy atom reason from index 2 is live on the trail, dropping only index 0.
        session.forgetLearnedClauses { index, _ -> index != 0 }
        assertEquals(2, session.learnedClauseCount)

        // Conflict at level 4 forces 1UIP to resolve y >= 6 through the remapped lazy atom reason.
        val unsat = assertIs<PropagationResult.Unsat>(
            session.addLearnedClause(Clause(intArrayOf(Lit.negate(xGe5), yLe5)), lbd = 2),
        )
        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(unsat.learnedClause)
        assertTrue(learned.asserting)
        assertEquals(3, learned.backjumpLevel)
        assertTrue(learned.literals.none { Lit.variable(it) == 4 })

        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(session.addLearned(learned))
        assertEquals(4L, session.intDomain(0).max)
        assertNull(session.boolValue(4))
    }

    @Test
    fun `imported flat clauses and units surface through pending attachments and propagatePendingUnits`() {
        val problem = Problem(2, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray())
        val producer = PropagationSession(problem, nativeSat = false)
        val consumer = PropagationSession(problem, nativeSat = false)
        val xLe4 = producer.boundLeLit(0, 4, positive = true)
        producer.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), xLe4)), lbd = 2)

        val exported = producer.exportGlueClauses(maxLbd = 2, maxLen = 4)
        assertEquals(1, exported.size)
        assertEquals(0, consumer.pendingClauseAttachments)
        assertFalse(consumer.hasPendingUnits)

        assertTrue(consumer.tryImportClause(exported.single(), origin = 3))
        assertEquals(1, consumer.pendingClauseAttachments)
        assertFalse(consumer.hasPendingUnits)

        // Import a unit integer-atom clause (y >= 7) and settle both pending unit and pending binary attachment.
        val unitYGe7 = SharedClause(intArrayOf(), longArrayOf(1L, 0L, 7L, 0L), lbd = 1)
        assertTrue(consumer.tryImportClause(unitYGe7, origin = 4))
        assertTrue(consumer.hasPendingUnits)
        assertIs<PropagationResult.Implied>(consumer.propagatePendingUnits())
        assertEquals(7L, consumer.intDomain(1).min)
        assertEquals(0, consumer.pendingClauseAttachments)
        assertFalse(consumer.hasPendingUnits)

        assertIs<PropagationResult.Implied>(consumer.pinBool(0, true))
        assertEquals(4L, consumer.intDomain(0).max)
    }

    @Test
    fun `paused restart fixpoint resumes flat integer atom clauses without setting runCancelled`() {
        val problem = Problem(1, 3, Array(3) { IntDomain(0, 10) }, emptyArray())
        var paused = false
        val session = PropagationSession(problem, ExecutionControl { paused }, nativeSat = false)
        val xGe4 = session.boundGeLit(0, 4, positive = true)
        val yGe6 = session.boundGeLit(1, 6, positive = true)
        val zLe3 = session.boundLeLit(2, 3, positive = true)
        assertIs<PropagationResult.Implied>(session.addLearnedClause(Clause(intArrayOf(Lit.negate(xGe4), yGe6)), 2))
        assertIs<PropagationResult.Implied>(session.addLearnedClause(Clause(intArrayOf(Lit.negate(yGe6), zLe3)), 2))
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(session.addLearnedClause(Clause(intArrayOf(xGe4)), 1))
        session.popLast()

        val restart = session.prepareRestartClauseFixpoint()
        paused = true
        assertNull(restart.next())
        assertEquals(10L, session.intDomain(2).max)
        paused = false
        assertIs<PropagationResult.Implied>(restart.asSequence().filterNotNull().last())
        assertFalse(session.fixpointCancelled)
        assertEquals(4L, session.intDomain(0).min)
        assertEquals(6L, session.intDomain(1).min)
        assertEquals(3L, session.intDomain(2).max)
    }

    @Test
    fun `cross arm import and export round trip mixed Boolean and integer atom flat clauses`() {
        val problem = Problem(2, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray())
        val producer = PropagationSession(problem, nativeSat = false)
        val consumer = PropagationSession(problem, nativeSat = false)
        val xLe4 = producer.boundLeLit(0, 4, positive = true)
        val yGe7 = producer.boundGeLit(1, 7, positive = true)
        producer.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), xLe4, yGe7)), lbd = 2)

        val exported = producer.exportGlueClauses(maxLbd = 2, maxLen = 4)
        assertEquals(1, exported.size)
        assertTrue(consumer.tryImportClause(exported.single(), origin = 5))

        assertIs<PropagationResult.Implied>(consumer.pinBool(0, true))
        assertIs<PropagationResult.Implied>(consumer.pinIntAtLeast(0, 5))
        assertEquals(7L, consumer.intDomain(1).min)

        var creditedOrigin = -1
        var creditedUses = 0L
        consumer.drainImportUses { origin, uses ->
            creditedOrigin = origin
            creditedUses += uses
        }
        assertEquals(5, creditedOrigin)
        assertTrue(creditedUses >= 1L)
    }

    @Test
    fun `binding scope retires own flat integer atom clauses while preserving prior clauses`() {
        val problem = Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val xLe6 = session.boundLeLit(0, 6, positive = true)
        val xGe4 = session.boundGeLit(0, 4, positive = true)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), xLe6)), lbd = 2)

        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        session.beginBindingScope(session.decisionLevel)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), xGe4)), lbd = 2)
        assertEquals(2, session.activeLearnedClauseCount)

        session.popToLevel(0)
        session.endBindingScope()
        assertEquals(1, session.activeLearnedClauseCount)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(IntDomain(0, 6), session.intDomain(0))
    }

    @Test
    fun `backtrack solver proves pigeonhole integer model unsatisfiable`() {
        val unsatModel = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(1, 4) },
            factors = arrayOf(
                AllDifferent(intArrayOf(0, 1, 2, 3, 4)),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 6),
            ),
        )
        val unsatResult = BacktrackSolver(unsatModel.bake()).solve(
            BacktrackParams(maxLearnedClauses = 16, tieredLearnedDb = true, randomSeed = 0L),
        )
        assertIs<SolveResult.Unsat>(unsatResult)
    }

    @Test
    fun `backtrack solver finds valid witness for feasible all different integer model`() {
        val satModel = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = Array(6) { IntDomain(1, 6) },
            factors = arrayOf(
                AllDifferent(intArrayOf(0, 1, 2, 3, 4, 5)),
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 9),
                Linear(intArrayOf(1, -1), intArrayOf(3, 0), LinearOp.GE, 2),
                Linear(intArrayOf(1, 1), intArrayOf(4, 5), LinearOp.LE, 7),
            ),
        )
        val satResult = BacktrackSolver(satModel.bake()).solve(
            BacktrackParams(maxLearnedClauses = 16, tieredLearnedDb = true, randomSeed = 0L),
        )
        val sat = assertIs<SolveResult.Sat>(satResult)
        val values = (0 until 6).map { sat.assignment.intValue(it) }
        assertEquals(6, values.toSet().size)
        assertEquals(9L, values[0] + values[1] + values[2])
        assertTrue(values[3] - values[0] >= 2L)
        assertTrue(values[4] + values[5] <= 7L)
    }

    @Test
    fun `watch replacement growing the directory should keep source list size accurate across backtracking`() {
        val numBools = FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY + 8
        val problem = Problem(numBools, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val session = PropagationSession(problem, nativeSat = false)
        val highA = Lit.make(FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY, true)
        val highB = Lit.make(FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY + 1, true)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), highA)), lbd = 3)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), highB)), lbd = 3)

        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        val flat = assertNotNull(session.explanationState.generalLearnedClauses)
        assertEquals(0, flat.watchPostingSize(Lit.make(0, true)))
        assertEquals(1, flat.watchPostingSize(highA))
        assertEquals(1, flat.watchPostingSize(highB))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertNull(session.boolValue(1))
        assertNull(session.boolValue(2))
    }
}
