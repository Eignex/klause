package com.eignex.klause.propagation

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NativePbRowsTest {
    @Test
    fun `a paused learned PB sweep should charge each shared literal once in either store`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(
                Problem(34, 0, emptyArray(), listOf(Clause(positive(0) + Lit.make(0, false)))),
                nativeSat = native,
                pbLearning = true,
            )
            repeat(16) {
                session.admit(longArrayOf(2, 2, 2, 1), positive(2 + it * 2, 3 + it * 2, 1, 0), 4, 2)
            }
            val state = session.explanationState
            state.cancelFloor = 0
            val stop = object : ExecutionControl() {
                override val stopPolling = StopPolling(1)
                var polls = 0
                override fun isCancelled(): Boolean = ++polls >= 5
            }
            assertTrue(state.pinBoolAsDecision(0, false))

            assertNull(state.runToFixpoint(false, cancellation = stop))
            assertTrue(state.runCancelled)
            state.runCancelled = false
            assertNull(state.runToFixpoint(false))
            for (v in 1 until 34) assertNull(session.boolValue(v))

            assertTrue(state.pinBoolAsDecision(1, false))
            assertNull(state.runToFixpoint(false))
            for (v in 2 until 34) assertEquals(true, session.boolValue(v))
        }
    }

    @Test
    fun `undo should discard a suspended learned PB prefix in either store`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(
                Problem(13, 0, emptyArray(), listOf(Clause(positive(0) + Lit.make(0, false)))),
                nativeSat = native,
                pbLearning = true,
            )
            session.admit(LongArray(12) { 1L }, IntArray(12) { Lit.make(it, true) }, 11, 2)
            session.admit(longArrayOf(1, 1), positive(0, 12), 1, 2)
            val state = session.explanationState
            state.cancelFloor = 0
            val mark = state.mark()
            assertTrue(state.pinBoolAsDecision(0, false))
            val stop = object : ExecutionControl() {
                override val stopPolling = StopPolling(1)
                override fun isCancelled(): Boolean = session.boolValue(2) != null
            }
            assertNull(state.runToFixpoint(false, cancellation = stop))
            assertTrue(state.runCancelled)
            assertNull(session.boolValue(11))

            state.runCancelled = false
            state.undoTo(mark)
            assertTrue(state.pinBoolAsDecision(11, false))
            assertNull(state.runToFixpoint(false))
            for (v in 0 until 11) assertEquals(true, session.boolValue(v))
            assertNull(session.boolValue(12))
        }
    }

    @Test
    fun `learned PB prefixes should finish across short work slices in either store`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(
                Problem(12, 0, emptyArray(), listOf(Clause(positive(0) + Lit.make(0, false)))),
                nativeSat = native,
                pbLearning = true,
            )
            session.admit(LongArray(12) { 1L }, IntArray(12) { Lit.make(it, true) }, 11, 2)
            val state = session.explanationState
            assertTrue(state.pinBoolAsDecision(0, false))
            var slices = 0
            do {
                state.runCancelled = false
                state.workLimit = state.work + 3
                assertNull(state.runToFixpoint(false))
                assertTrue(++slices < 32)
            } while (state.runCancelled)

            assertTrue(slices > 1)
            for (v in 1 until 12) assertEquals(true, session.boolValue(v))
        }
    }

    @Test
    fun `wide learned PB rows should finish a suspended sum and prefix`() {
        val session = nativeSession(12)
        val scale = bigIntOf(Long.MAX_VALUE) + BIG_ONE
        session.admit(Array(12) { scale }, IntArray(12) { Lit.make(it, true) }, scale * bigIntOf(11), 2)
        val state = session.explanationState
        assertTrue(state.pinBoolAsDecision(0, false))
        var slices = 0
        do {
            state.runCancelled = false
            state.workLimit = state.work + 3
            assertNull(state.runToFixpoint(false))
            assertTrue(++slices < 32)
        } while (state.runCancelled)

        assertTrue(slices > 1)
        for (v in 1 until 12) assertEquals(true, session.boolValue(v))
    }

    private fun nativeSession(
        numBoolVars: Int,
        vararg clauses: Clause,
        pbLearning: Boolean = true,
    ): PropagationSession {
        val factors = if (clauses.isEmpty()) {
            listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))
        } else clauses.toList()
        return PropagationSession(
            Problem(numBoolVars, 0, emptyArray(), factors),
            nativeSat = true,
            pbLearning = pbLearning,
        ).also { assertTrue(it.usesNativeSat) }
    }

    private fun positive(vararg variables: Int) = IntArray(variables.size) { Lit.make(variables[it], true) }

    private fun PropagationSession.admit(
        weights: LongArray,
        literals: IntArray,
        degree: Long,
        lbd: Int,
        permanent: Boolean = false,
    ) {
        assertIs<PropagationResult.Implied>(addLearnedPb(weights, literals, degree, lbd, permanent))
    }

    private fun PropagationSession.admit(weights: Array<BigInt>, literals: IntArray, degree: BigInt, lbd: Int) {
        assertIs<PropagationResult.Implied>(addLearnedPb(weights, literals, degree, lbd))
    }

    @Test
    fun `a newly admitted row should report its conflict with an earlier pin immediately`() {
        for (scale in listOf(BIG_ONE, bigIntOf(Long.MAX_VALUE))) {
            val session = nativeSession(2)
            session.pinBool(1, false)

            val result = session.addLearnedPb(arrayOf(scale, scale + scale), positive(0, 1), scale + scale, 2)

            assertIs<PropagationResult.Unsat>(result)
        }
    }

    @Test
    fun `wide native PB row should propagate and supply arithmetic premises`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val session = nativeSession(
            5,
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))),
        )
        session.admit(
            Array(4) { scale }, intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, true), Lit.make(4, true)),
            scale * bigIntOf(2), lbd = 3,
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(1, false))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        session.popToLevel(learned.backjumpLevel)
        session.admit(learned.weights, learned.literals, learned.degree, learned.lbd)
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `native PB row admitted inside a binding should retire on unbind`() {
        val session = nativeSession(4)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        session.beginBindingScope(session.decisionLevel)
        // Under the binding, forbid x1=false and x2=false simultaneously with weight: 2·x1 + 2·x2 + x3 >= 3.
        session.admit(longArrayOf(2, 2, 1), positive(1, 2, 3), degree = 3, lbd = 2)
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))

        session.popToLevel(1)
        session.endBindingScope()
        session.popToLevel(0)
        // After unbind, setting x1=false leaves x2 open.
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertNull(session.boolValue(2))
    }

    @Test
    fun `native PB row reduction at root should retire idle rows under the posting cap`() {
        val session = nativeSession(12)
        repeat(30) { i ->
            session.admit(longArrayOf(2, 2, 1), positive(i % 4, 4 + i % 4, 8 + i % 4), degree = 2, lbd = 8)
        }
        val before = checkNotNull(session.explanationState.nativeEngine?.pbRows).activeCount
        assertEquals(30, before)

        val retired = session.reducePbRows(cap = 10, tiered = true, glueThreshold = 2, midThreshold = 6)

        val after = checkNotNull(session.explanationState.nativeEngine?.pbRows).activeCount
        assertTrue(retired > 0)
        assertTrue(after < before)
    }

    @Test
    fun `PB row reduction above root should protect trail reasons and restore batched undo in either store`() {
        for (native in listOf(true, false)) {
            val session = PropagationSession(
                Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
                nativeSat = native,
                pbLearning = true,
            )
            assertEquals(native, session.usesNativeSat)
            // Row 0: 2·x0 + 2·x1 + x2 >= 3 (limit = 2). Setting x0=false at level 1 forces x1=true
            // with row 0 as reason.
            session.admit(longArrayOf(2, 2, 1), positive(0, 1, 2), degree = 3, lbd = 8)
            // Add 20 idle rows that will not be used as reasons at level 1.
            repeat(20) { i ->
                session.admit(longArrayOf(2, 2, 1), positive(3 + i % 3, 6 + i % 3, 9 + i % 3), degree = 2, lbd = 8)
            }
            assertIs<PropagationResult.Implied>(session.pinBool(0, false))
            assertEquals(true, session.boolValue(1))
            assertEquals(1, session.decisionLevel)

            val retired = session.reducePbRows(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6)
            assertTrue(retired > 0)

            // Backtrack to level 0; row 0 survived reduction and its batched undo restores slack cleanly.
            session.popToLevel(0)
            assertNull(session.boolValue(1))
            assertIs<PropagationResult.Implied>(session.pinBool(1, false))
            assertEquals(true, session.boolValue(0))
        }
    }

    @Test
    fun `compaction should restore the wide slack of a moved row after backtracking`() {
        val wide = 1L shl 34
        val session = PropagationSession(
            Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
            nativeSat = false,
            pbLearning = true,
        )
        session.admit(longArrayOf(wide, wide, wide), positive(0, 3, 4), degree = 1, lbd = 8)
        session.admit(longArrayOf(wide, wide, 1), positive(0, 1, 2), degree = wide + 1, lbd = 8, permanent = true)
        session.admit(longArrayOf(wide, wide, wide), positive(0, 4, 5), degree = 1, lbd = 8)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(true, session.boolValue(1))

        assertTrue(session.compactLearnedClauses(Long.MAX_VALUE, Long.MAX_VALUE, { false }) { _, _ -> false })
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))

        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `PB rows should keep propagating and reducing after repeated reductions and compaction in either store`() {
        for (native in listOf(true, false)) {
            val session = PropagationSession(
                Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
                nativeSat = native,
                pbLearning = true,
            )
            fun admitIdleRows() = repeat(20) { i ->
                session.admit(longArrayOf(2, 2, 1), positive(3 + i % 3, 6 + i % 3, 9 + i % 3), degree = 2, lbd = 8)
            }
            fun reduce() = session.reducePbRows(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6)

            // The kept row 2·x0 + 2·x1 + x2 >= 3 follows idle rows, so compaction moves it.
            admitIdleRows()
            session.admit(longArrayOf(2, 2, 1), positive(0, 1, 2), degree = 3, lbd = 8, permanent = true)
            assertIs<PropagationResult.Implied>(session.pinBool(0, false))
            repeat(3) {
                admitIdleRows()
                assertTrue(reduce() > 0)
            }
            session.popToLevel(0)
            assertNull(session.boolValue(1))
            admitIdleRows()
            assertTrue(reduce() > 0)
            if (!native) {
                assertTrue(session.compactLearnedClauses(Long.MAX_VALUE, Long.MAX_VALUE, { false }) { _, _ -> true })
            }

            admitIdleRows()
            assertTrue(reduce() > 0)
            assertIs<PropagationResult.Implied>(session.pinBool(1, false))
            assertEquals(true, session.boolValue(0))
        }
    }

    @Test
    fun `native lane optimization with PB cutoff learning should prove the exact optimum`() {
        // 8 Boolean variables: hard clauses require at least 1 of each pair (0,1), (2,3), (4,5), (6,7),
        // plus mutual conflicts coupling pairs so exact minimum cost is deterministic.
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(6, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(5, false))),
        )
        val weights = longArrayOf(2, 5, 3, 6, 4, 7, 1, 8)
        val problem = Problem(8, 0, emptyArray(), clauses)
        val objective = LinearObjective(weights, longArrayOf())

        val pbOn = BacktrackSolver(problem.bake()).minimize(
            objective,
            BacktrackParams(nativeSat = true, pbLearning = true, randomSeed = 1L),
        )
        val pbOff = BacktrackSolver(problem.bake()).minimize(
            objective,
            BacktrackParams(nativeSat = true, pbLearning = false, randomSeed = 1L),
        )

        val optOn = assertIs<MinimizeResult.Optimal>(pbOn)
        val optOff = assertIs<MinimizeResult.Optimal>(pbOff)
        assertEquals(optOff.objective, optOn.objective)
    }

    @Test
    fun `wide native PB clausal fallback should retain oversized premises`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1) + bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        // S*a + S*b + S*c + d >= S + 1; with a=false at level 1 and b=c=false at level 2, excess is S - 1.
        // a must stay in the learned clause because a=true, d=true, b=false, c=false satisfies the row.
        val session = nativeSession(
            5,
            Clause(intArrayOf(Lit.make(4, true), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(2, false))),
            pbLearning = false,
        )
        session.admit(arrayOf(scale, scale, scale, BIG_ONE), positive(0, 1, 2, 3), scale + BIG_ONE, lbd = 3)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(4, false))
        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertTrue(Lit.make(0, true) in learned.literals)
    }

    @Test
    fun `compact PB accumulator should keep active variables unique across cancellation and reintroduction`() {
        val acc = PbAccumulator(4)
        val reason = PbAccumulator(4)
        assertTrue(
            acc.loadPb(
                longArrayOf(1, 1, 2, 2),
                intArrayOf(Lit.make(0, true), Lit.make(0, false), Lit.make(1, true), Lit.make(2, true)),
                geBound = 3,
            ),
        )
        assertTrue(
            reason.loadPb(
                longArrayOf(2, 2, 2),
                intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(3, true)),
                geBound = 4,
            ),
        )
        assertTrue(acc.addScaled(reason, mulSelf = 1L, mulOther = 1L))
        val learned = assertNotNull(acc.materialize())
        assertTrue(Lit.make(0, true) in learned.literals)
        assertEquals(3, learned.literals.size)
        assertEquals(2L, learned.compactDegree)
    }

    @Test
    fun `native PB row root pin should survive compaction and backtrack recheck`() {
        val session = nativeSession(12)
        // Row 0: 3·x0 + x1 >= 3 (limit = 1) forces x0=true at root.
        session.admit(longArrayOf(3L, 1L), positive(0, 1), degree = 3L, lbd = 1)
        assertEquals(true, session.boolValue(0))
        // Add idle rows so root reduction triggers compaction while row 0 holds a level-0 reason reference.
        repeat(20) { i ->
            session.admit(longArrayOf(2L, 2L, 1L), positive(2 + i % 3, 5 + i % 3, 8 + i % 3), degree = 2L, lbd = 8)
        }
        // Row 21: 2·x1 + 2·x2 + x3 >= 3 (limit = 2) survives compaction if kept as core.
        session.admit(longArrayOf(2L, 2L, 1L), positive(1, 2, 3), degree = 3L, lbd = 1)

        val retired = session.reducePbRows(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6,
            retiredPerMille = 750)
        assertTrue(retired > 0)
        assertEquals(true, session.boolValue(0))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `pending native PB row remains checkable after an earlier pending row conflicts`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val session = nativeSession(7)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(6, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        // Admit row 1 (compact) before row 0 (wide) so LIFO undo queues row 0 ahead of row 1.
        session.admit(longArrayOf(2, 1, 1, 1), positive(4, 0, 1, 5), degree = 3, lbd = 2)
        session.admit(
            arrayOf(scale * bigIntOf(2), scale, scale, scale), positive(2, 0, 1, 3), degree = scale * bigIntOf(3),
            lbd = 2,
        )

        // Retracting to level 2 queues both rows for pending checks; falsifying x2 makes row 0 conflict first.
        session.popToLevel(2)
        assertIs<PropagationResult.Unsat>(session.pinBool(2, false))

        // Retracting below level 2 must be able to re-queue row 1 so it still forces x4=true when x0=false.
        session.popToLevel(1)
        assertIs<PropagationResult.Implied>(session.pinBool(6, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(4))
    }

    @Test
    fun `cancelled native PB pending check preserves remaining pending rows for the next pass`() {
        var cancel = false
        val session = PropagationSession(
            Problem(7, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
            cancellation = ExecutionControl { cancel },
            nativeSat = true,
            pbLearning = true,
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        session.admit(longArrayOf(2, 1, 1, 1), positive(2, 0, 1, 3), degree = 3, lbd = 2)
        session.admit(longArrayOf(2, 1, 1, 1), positive(4, 0, 1, 5), degree = 3, lbd = 2)

        session.popToLevel(1)
        cancel = true
        session.pinBool(6, true)
        assertNull(session.boolValue(2))
        assertNull(session.boolValue(4))

        cancel = false
        assertIs<PropagationResult.Implied>(session.pinBool(3, true))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(4))
    }

    @Test
    fun `partial backtrack should resync only PB rows admitted above the new trail depth`() {
        val session = nativeSession(12)
        // Each row has form 2·target + a + b + c >= 2 (limit 3): 1 false literal leaves slack 2 (no pin),
        // 2 false literals drop slack to 1 < 2 and force target=true.
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        session.admit(longArrayOf(2, 1, 1, 1), positive(3, 0, 4, 9), degree = 2, lbd = 2)
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        session.admit(longArrayOf(2, 1, 1, 1), positive(5, 1, 6, 10), degree = 2, lbd = 2)
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        session.admit(longArrayOf(2, 1, 1, 1), positive(7, 2, 8, 11), degree = 2, lbd = 2)

        // Backtrack to level 2: rowC resyncs to slack 3 (x2 unassigned); rowA and rowB stay at slack 2.
        session.popToLevel(2)
        assertIs<PropagationResult.Implied>(session.pinBool(8, false))
        assertNull(session.boolValue(7))
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        assertEquals(true, session.boolValue(7))

        // Backtrack to level 1: rowB and rowC resync; rowA still has slack 2 (x0=false) so x4=false forces x3.
        session.popToLevel(1)
        assertIs<PropagationResult.Implied>(session.pinBool(4, false))
        assertEquals(true, session.boolValue(3))

        // Backtrack to level 0: all three rows reset to root baseTrailPos=0 and still propagate cleanly.
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertNull(session.boolValue(3))
        assertIs<PropagationResult.Implied>(session.pinBool(4, false))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `native PB batch import over pending pins should propagate guard soundly`() {
        val n = 2000
        val guard1 = n + 1
        val guard2 = n + 2
        val trigger = n + 3
        val session = nativeSession(n + 4)
        // Pin x0 at root and drain BCP so boolPinOrder mixes processed (< bcpHead) and pending (>= bcpHead) pins.
        session.admit(longArrayOf(1L), intArrayOf(Lit.make(0, true)), degree = 1L, lbd = 1)
        assertEquals(true, session.boolValue(0))

        // Row 1 requires x1..xn all true, pinning them while bcpHead stays at 1.
        val row1Lits = IntArray(n) { Lit.make(it + 1, true) }
        val row1Weights = LongArray(n) { 1L }
        assertTrue(session.tryImportClause(SharedClause.compactPb(row1Lits, row1Weights, n.toLong(), lbd = 2)))

        // Row 2 mixes the processed pin (~x0) with all n pending pins (~x1..~xn) and a fresh guard under a linear cap.
        val row2Lits = IntArray(n + 2) { if (it <= n) Lit.make(it, false) else Lit.make(guard1, true) }
        val row2Weights = LongArray(n + 2) { 1L }
        session.explanationState.workLimit = session.work + 20L * n
        assertTrue(session.tryImportClause(SharedClause.compactPb(row2Lits, row2Weights, 1L, lbd = 2)))

        // Row 3 reuses the indexed pending pins in the same import batch before BCP drains.
        val row3Lits = IntArray(n + 1) { if (it < n) Lit.make(it + 1, false) else Lit.make(guard2, true) }
        val row3Weights = LongArray(n + 1) { 1L }
        session.explanationState.workLimit = session.work + 20L * n
        assertTrue(session.tryImportClause(SharedClause.compactPb(row3Lits, row3Weights, 1L, lbd = 2)))

        // Draining BCP must account for both the processed pin and every pending pin exactly once, forcing both guards.
        session.explanationState.workLimit = Long.MAX_VALUE
        assertIs<PropagationResult.Implied>(session.pinBool(trigger, true))
        assertEquals(true, session.boolValue(guard1))
        assertEquals(true, session.boolValue(guard2))
    }

    @Test
    fun `native PB batch import over pending pins should poll cancellation while indexing pending pins`() {
        val n = 1024
        val guard = n
        var cancelEnabled = false
        var polls = 0
        val session = PropagationSession(
            Problem(n + 1, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
            cancellation = ExecutionControl {
                if (!cancelEnabled) return@ExecutionControl false
                polls++
                polls >= 2
            },
            nativeSat = true,
            pbLearning = true,
        )
        val row1Lits = IntArray(n) { Lit.make(it, true) }
        val row1Weights = LongArray(n) { 1L }
        assertTrue(session.tryImportClause(SharedClause.compactPb(row1Lits, row1Weights, n.toLong(), lbd = 2)))

        // A 2-literal row only crosses the polling cadence inside pending-pin indexing.
        cancelEnabled = true
        val row2 = SharedClause.compactPb(
            intArrayOf(Lit.make(0, false), Lit.make(guard, true)),
            longArrayOf(1L, 1L),
            degree = 1L,
            lbd = 2,
        )
        assertFalse(session.tryImportClause(row2))
        assertTrue(session.fixpointCancelled)
        assertTrue(polls >= 2)
    }

    @Test
    fun `PB batch import over pending pins should respect work limit and recover cleanly on retry`() {
        for (native in listOf(true, false)) {
            val n = 512
            val guard = n
            val trigger = n + 1
            val session = PropagationSession(
                Problem(n + 2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
                nativeSat = native,
                pbLearning = true,
            )
            if (native) {
                val row1Lits = IntArray(n) { Lit.make(it, true) }
                val row1Weights = LongArray(n) { 1L }
                assertTrue(session.tryImportClause(SharedClause.compactPb(row1Lits, row1Weights, n.toLong(), lbd = 2)))
            } else {
                // Establish a general PB store and queue pending pins above its bcpHead.
                session.admit(longArrayOf(1L, 1L), positive(trigger, guard), degree = 1L, lbd = 2)
                for (i in 0 until n) assertTrue(session.explanationState.pinBool(i, true, null))
            }

            // A 2-literal row only exceeds a 256-unit work allowance while indexing the 512 pending pins.
            val row2 = SharedClause.compactPb(
                intArrayOf(Lit.make(0, false), Lit.make(guard, true)),
                longArrayOf(1L, 1L),
                degree = 1L,
                lbd = 2,
            )

            session.explanationState.workLimit = session.work + n / 2
            assertFalse(session.tryImportClause(row2))
            assertTrue(session.fixpointCancelled)

            // Raising the work limit lets a retry finish indexing, admit row 2, and propagate the guard soundly.
            session.explanationState.runCancelled = false
            session.explanationState.workLimit = Long.MAX_VALUE
            assertTrue(session.tryImportClause(row2))
            assertIs<PropagationResult.Implied>(session.pinBool(trigger, true))
            assertEquals(true, session.boolValue(guard))
        }
    }
}
