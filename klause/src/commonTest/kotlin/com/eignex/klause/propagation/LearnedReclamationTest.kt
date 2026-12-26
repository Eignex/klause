package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LearnedReclamationTest {
    @Test
    fun `a funded native compaction should retry cancellation with its root reason intact`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), Clause(intArrayOf(1)), nativeSat = true)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
        val reason = assertNotNull(session.boolReasonClause(1)).toList()
        repeat(4000) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }
        val stopAt = session.work + 64L

        val cancelled = session.compactLearnedClauses(20_000_000L, 1_048_576L,
            { session.work >= stopAt }) { _, _ -> false }

        assertFalse(cancelled)
        assertEquals(4001, session.learnedClauseCount)
        assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
        assertTrue(session.compactLearnedClauses(20_000_000L, 1_048_576L, { false }) { _, _ -> false })
        assertEquals(1, session.learnedClauseCount)
        assertEquals(true, session.boolValue(1))
        assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
    }

    @Test
    fun `a long cleanup window should observe a cancellation within its poll interval`() {
        var requested = false
        var reads = 0
        val cancelled = CleanupCancellation {
            reads++
            requested
        }
        repeat(1024) { assertFalse(cancelled()) }
        val settled = reads
        requested = true

        val polls = (1..64).first { cancelled() }

        assertTrue(settled < 128)
        assertTrue(polls <= 64)
        assertTrue(cancelled())
    }

    @Test
    fun `native compaction should retain a large payload within index scratch`() {
        val session = clauseSession(4096, Clause(intArrayOf(0, 1)), nativeSat = true)
        session.addLearnedClause(Clause(IntArray(4096) { it * 2 }), 2)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)

        val published = session.explanationState.forgetLearnedClauses(
            maxWork = 1_000_000L, maxScratchBytes = 8192L) { index, _ -> index == 0 }

        assertTrue(published)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(4096, session.learnedClauseLiteralCount(0))
    }

    @Test
    fun `reclamation should release every unused clause on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(4, Clause(intArrayOf(6, 7)), nativeSat = native)
            repeat(16) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 2) }
            val work = session.work

            val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }
            val spent = session.work - work
            session.pinBool(0, false)

            assertTrue(published)
            assertEquals(0, session.learnedClauseCount)
            assertNull(session.boolValue(1))
            assertTrue(spent <= 1_000_000L)
        }
    }

    @Test
    fun `tiny work allowances should defer without changing either learned store`() {
        for (native in listOf(false, true)) {
            for (allowance in listOf(0L, 1L, 7L)) {
                val session = clauseSession(4, Clause(intArrayOf(6, 7)), nativeSat = native)
                session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
                val revision = session.learnedClauseRevision
                val work = session.work

                val published = session.compactLearnedClauses(allowance, 1_048_576L, { false }) { _, _ -> false }

                assertFalse(published)
                assertTrue(session.work - work <= allowance)
                assertEquals(1, session.learnedClauseCount)
                assertEquals(revision, session.learnedClauseRevision)
                session.pinBool(0, false)
                assertEquals(true, session.boolValue(1))
            }
        }
    }

    @Test
    fun `tiny scratch allowances should preserve the learned watches on both stores`() {
        for (native in listOf(false, true)) {
            for (allowance in listOf(0L, 1L, 63L)) {
                val session = clauseSession(4, Clause(intArrayOf(6, 7)), nativeSat = native)
                session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)

                val published = session.compactLearnedClauses(1_000_000L, allowance, { false }) { _, _ -> false }
                session.pinBool(0, false)

                assertFalse(published)
                assertEquals(1, session.learnedClauseCount)
                assertEquals(true, session.boolValue(1))
            }
        }
    }

    @Test
    fun `cancellation during reclamation preparation should preserve the complete store`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(4, Clause(intArrayOf(6, 7)), nativeSat = native)
            repeat(3) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 2) }
            val revision = session.learnedClauseRevision
            val stopAt = session.work + 3L

            val published = session.compactLearnedClauses(1_000_000L, 1_048_576L,
                { session.work >= stopAt }) { _, _ -> false }
            session.pinBool(0, false)

            assertFalse(published)
            assertEquals(revision, session.learnedClauseRevision)
            assertEquals(3, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
        }
    }

    @Test
    fun `reclamation should keep the live reason usable after sibling undo`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(3, Clause(intArrayOf(4, 5)), nativeSat = native)
            session.addLearnedClause(Clause(intArrayOf(4, 5)), 4)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            session.pinBool(0, false)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()

            val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
            session.popToLevel(0)
            session.pinBool(0, false)

            assertTrue(published)
            assertEquals(1, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
        }
    }

    @Test
    fun `reclamation of a grown store should retain a branch reason through sibling undo`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(3, Clause(intArrayOf(4, 5)), nativeSat = native)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(4, 5)), 4) }
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            repeat(40) {
                session.maintainCapWindow(1, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { it == 4000 }
            }
            assertEquals(1, session.activeLearnedClauseCount)
            session.pinBool(0, false)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()

            val compacted = session.compactLearnedClauses(20_000_000L, 1_048_576L, { false }) { _, _ -> false }
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
            session.popToLevel(0)
            session.pinBool(0, true)
            assertNull(session.boolValue(1))
            session.popToLevel(0)
            session.pinBool(0, false)

            assertTrue(compacted)
            assertEquals(1, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
        }
    }

    @Test
    fun `a root reason should survive reclamation on both stores`() {
        for (native in listOf(false, true)) {
            val source = Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(1))))
            val session = PropagationSession(source, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()

            session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }

            assertEquals(1, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
        }
    }

    @Test
    fun `reclamation should remap an integer reason held only in undo history`() {
        val session = PropagationSession(Problem(1, 1, arrayOf(IntDomain(0, 10)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))))
        session.addLearnedClause(Clause(intArrayOf(0, 1)), 4)
        val row = atMostRow(intArrayOf(0), longArrayOf(1), 8)
        session.addLearnedIntegerRow(row, 2)
        session.pinIntAtMost(0, 4)

        val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }
        session.popLast()

        assertTrue(published)
        assertEquals(IntDomain(0, 8), session.intDomain(0))
        assertEquals(1, session.learnedClauseCount)
        assertEquals(1, session.explanationState.intMaxReason[0])
        assertIs<LearnedIntegerPropagator>(session.explanationState.factorAt(1))
    }

    @Test
    fun `reclamation of a grown store should remap an integer reason held only in undo history`() {
        val session = PropagationSession(Problem(1, 1, arrayOf(IntDomain(0, 10)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))))
        repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 1)), 4) }
        val row = atMostRow(intArrayOf(0), longArrayOf(1), 8)
        session.addLearnedIntegerRow(row, 2)
        repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false } }
        assertEquals(1, session.activeLearnedClauseCount)
        val historicalOwner = session.explanationState.intMaxReason[0]
        session.pinIntAtMost(0, 4)
        assertTrue(historicalOwner > 1)
        assertTrue(historicalOwner != session.explanationState.intMaxReason[0])

        val compacted = session.compactLearnedClauses(20_000_000L, 1_048_576L, { false }) { _, _ -> false }
        session.popLast()

        assertTrue(compacted)
        assertEquals(IntDomain(0, 8), session.intDomain(0))
        assertEquals(1, session.learnedClauseCount)
        assertEquals(1, session.explanationState.intMaxReason[0])
        assertIs<LearnedIntegerPropagator>(session.explanationState.factorAt(1))
    }

    @Test
    fun `a pending first attachment should survive reclamation and consume its root premise`() {
        val session = PropagationSession(Problem(3, 0, emptyArray(), arrayOf(Clause(intArrayOf(1)))))
        session.addLearnedClause(Clause(intArrayOf(4, 5)), 4)
        session.tryImportClause(SharedClause(intArrayOf(0, 2), longArrayOf(), 2), origin = 7)

        val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }
        session.pinBool(2, true)

        assertTrue(published)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(7, session.learnedClauseOrigin(0))
        assertEquals(true, session.boolValue(1))
        assertEquals(1L, session.learnedLifecycle().getValue("learningClauseConsumed"))
    }

    @Test
    fun `reclamation should release an unused pseudo Boolean row`() {
        val session = PropagationSession(Problem(4, 0, emptyArray(), emptyList()), pbLearning = true)
        session.addLearnedPb(longArrayOf(1, 1, 1, 1), intArrayOf(0, 2, 4, 6), 2L, 2)

        val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }

        assertTrue(published)
        assertEquals(0, session.learnedClauseCount)
        assertEquals(1L, session.learnedLifecycle().getValue("learningPbRetired"))
    }

    @Test
    fun `releasing a session should drop its clauses and keep its counters on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(4, Clause(intArrayOf(6, 7)), nativeSat = native)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            val work = session.work

            session.releaseRetainedState()
            session.releaseRetainedState()

            assertEquals(0, session.learnedClauseCount)
            assertEquals(work, session.work)
            assertEquals(1L, session.learnedLifecycle().getValue("learningClauseAdmitted"))
        }
    }

    @Test
    fun `native full compaction should release a live row beside already retired payload slots`() {
        val session = clauseSession(4, Clause(intArrayOf(6, 7)), nativeSat = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        session.maintainCapWindow(1, 65_536L, 1_048_576L, { false }) { it == 0 }
        assertEquals(1, session.activeLearnedClauseCount)
        val generation = session.learnedRetirementGeneration

        val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }

        assertTrue(published)
        assertEquals(0, session.learnedClauseCount)
        assertEquals(0, session.activeLearnedClauseCount)
        assertTrue(session.learnedRetirementGeneration > generation)
        session.pinBool(0, false)
        assertNull(session.boolValue(1))
        session.popLast()
        session.addLearnedClause(Clause(intArrayOf(4, 6)), 9)
        session.pinBool(2, false)
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `candidate capacity should survive cancellation after funding and trim on retry`() {
        val candidates = IntArrayList(64)
        for (value in listOf(7, 2, 9)) candidates.add(value)
        var work = 0L
        val cancelled = ReclamationPreparation(11L, 12L, { work >= 11L }, { work += it })

        assertFailsWith<ReclamationPreparation.Deferred> { trimLearnedCandidates(candidates, cancelled) }

        assertEquals(64, candidates.borrowBackingArray().size)
        trimLearnedCandidates(candidates, ReclamationPreparation(11L, 12L, { false }, {}))
        assertEquals(3, candidates.borrowBackingArray().size)
        assertEquals(listOf(7, 2, 9), candidates.toIntArray().toList())
    }

    @Test
    fun `repeated growth should leave nothing for cleanup to release on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = native)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null

            repeat(2) {
                repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
                repeat(40) {
                    session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false }
                }
                repeat(40) {
                    val work = session.work
                    session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true }
                    assertTrue(session.work - work <= 65_536L)
                }
            }

            assertEquals(0, session.activeLearnedClauseCount)
            assertTrue(cleanupFinished(session))
        }
    }

    @Test
    fun `growing retirement should keep a live root reason usable after sibling undo on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(6, Clause(intArrayOf(8, 10)), Clause(intArrayOf(1)), nativeSat = native)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }

            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val finished = cleanupFinished(session)
            session.pinBool(2, false)
            session.popLast()

            assertEquals(1, session.activeLearnedClauseCount)
            assertTrue(finished)
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
            assertEquals(true, session.boolValue(1))
        }
    }

    @Test
    fun `a pending root assertion should survive growing cap windows on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(6, Clause(intArrayOf(8, 10)), Clause(intArrayOf(1)), nativeSat = native)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }
            session.tryImportClause(SharedClause(intArrayOf(0, 2), longArrayOf(), 2), origin = 7)

            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val pending = session.activeLearnedClauseCount
            session.pinBool(4, false)
            val published = session.boolValue(1)
            session.popLast()
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val finished = cleanupFinished(session)
            val active = session.activeLearnedClauseCount
            session.pinBool(4, false)

            // The general store retires around its pending attachment; the native lane defers until publication.
            assertEquals(if (native) 4001 else 1, pending)
            assertEquals(true, published)
            assertEquals(1, active)
            assertEquals(true, session.boolValue(1))
            assertTrue(finished)
            assertEquals(1L, session.learnedLifecycle().getValue("learningClauseConsumed"))
        }
    }

    @Test
    fun `cancelled cleanup of a grown store should resume to completion on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = native)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            val generation = session.learnedRetirementGeneration
            val stopAt = session.work + 4L

            val published = session.compactLearnedClauses(65_536L, 1_048_576L,
                { session.work >= stopAt }) { _, _ -> true }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }

            assertFalse(published)
            assertEquals(0, session.activeLearnedClauseCount)
            assertTrue(cleanupFinished(session))
            assertEquals(generation, session.learnedRetirementGeneration)
        }
    }

    @Test
    fun `a reseed retracting a decision mid cleanup should still release a grown store on both stores`() {
        for (native in listOf(false, true)) {
            val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = native)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true }
            session.pinBool(4, false)

            session.seed(Assumptions.None)
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }

            assertEquals(null, session.boolValue(5))
            assertEquals(0, session.activeLearnedClauseCount)
            assertTrue(cleanupFinished(session))
        }
    }

    @Test
    fun `compaction should drop a retired pending attachment after metadata release`() {
        val session = PropagationSession(Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray()), nativeSat = false)
        session.addLearnedClause(Clause(intArrayOf(2, 3)), 1, permanent = true)
        session.addLearnedClause(Clause(intArrayOf(0, 1)), 9)
        val atom = session.explanationState.atomVarLe(0, 5)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), Lit.make(atom, true))), 9)
        session.pinBool(0, true)
        assertEquals(IntDomain(0, 5), session.intDomain(0))
        session.popToLevel(0)
        assertEquals(2, session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false })

        val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> true }
        session.pinBool(0, true)

        assertTrue(published)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(1, session.activeLearnedClauseCount)
        assertEquals(IntDomain(0, 10), session.intDomain(0))
    }

    @Test
    fun `a swept retired pending attachment should not break the next fixpoint`() {
        val session = PropagationSession(Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray()), nativeSat = false)
        val atom = session.explanationState.atomVarLe(0, 5)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, false), Lit.make(atom, true))), 9)
        session.pinBool(0, true)
        assertEquals(IntDomain(0, 5), session.intDomain(0))
        session.popToLevel(0)
        assertEquals(1, session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false })
        assertEquals(LearnedSweep.Done, session.sweepRetiredLearned(65_536L, 1_048_576L, { false }))

        session.pinBool(0, true)

        assertEquals(IntDomain(0, 10), session.intDomain(0))
    }
}
