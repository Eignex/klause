package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryStatus
import com.eignex.klause.util.StopPolling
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
    fun `a metadata sweep should report cancellation after releasing an earlier row`() {
        var stop = { false }
        val control = object : ExecutionControl() {
            override val stopPolling = StopPolling(3)
            override fun isCancelled(): Boolean = stop()
        }
        val session = PropagationSession(Problem(4, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(4, 6)))), cancellation = control, nativeSat = true)
        repeat(2) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        assertEquals(2, session.maintainCapWindow(0, 256L, 64L, { false }) { false })
        assertEquals(2L, session.learnedLifecycle().getValue("learnedMetadataPendingRows"))
        val before = session.work
        stop = { session.work - before >= 20L }
        control.stopPolling.reset()

        val cancelled = session.reclaimLearnedMemory(0L)

        assertEquals(ReclamationStatus.CANCELLED, cancelled.status)
        assertFalse(cancelled.continuationPending)
        assertEquals(40L, cancelled.work)
        assertEquals(1L, session.learnedLifecycle().getValue("learnedMetadataPendingRows"))
        stop = { false }
        assertEquals(ReclamationStatus.RECLAIMED, session.reclaimLearnedMemory(0L).status)
    }

    @Test
    fun `a native metadata release should retry after an unfunded or cancelled attempt`() {
        val session = PropagationSession(Problem(4, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(4, 6)))), nativeSat = true)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
        assertEquals(1, session.maintainCapWindow(0, 256L, 64L, { false }) { false })
        val before = session.work

        assertFalse(session.compactLearnedClauses(19L, 64L, { false }) { _, _ -> true })
        assertEquals(before, session.work)
        assertEquals(1L, session.learnedLifecycle().getValue("learnedMetadataPendingRows"))

        assertFalse(session.compactLearnedClauses(20L, 64L, { session.work > before }) { _, _ -> true })
        assertEquals(before + 20L, session.work)
        assertEquals(1L, session.learnedLifecycle().getValue("learnedMetadataPendingRows"))

        assertFalse(session.compactLearnedClauses(20L, 64L, { false }) { _, _ -> true })
        assertEquals(before + 40L, session.work)
        assertEquals(0L, session.learnedLifecycle().getValue("learnedMetadataPendingRows"))
    }

    @Test
    fun `a funded native compaction should retry cancellation with its root reason intact`() {
        val session = PropagationSession(Problem(6, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(8, 10)), Clause(intArrayOf(1)))), nativeSat = true)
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
    fun `a short cleanup window should observe a cancellation at its next poll`() {
        var requested = false
        val cancelled = CleanupCancellation { requested }
        repeat(8) { assertFalse(cancelled()) }
        requested = true

        assertTrue(cancelled())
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
        val session = PropagationSession(Problem(4096, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(0, 1)))), nativeSat = true)
        assertTrue(session.usesNativeSat)
        session.addLearnedClause(Clause(IntArray(4096) { it * 2 }), 2)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)

        val published = session.explanationState.forgetLearnedClauses(
            maxWork = 1_000_000L, maxScratchBytes = 8192L) { index, _ -> index == 0 }

        assertTrue(published)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(4096, session.learnedClauseLiteralCount(0))
    }

    @Test
    fun `reclamation should release unused payload watches and primitive metadata on both stores`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(4, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            repeat(16) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 2) }
            val before = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

            val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)
            val after = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

            assertEquals(ReclamationStatus.RECLAIMED, reclaimed.status)
            assertEquals(0, session.learnedClauseCount)
            assertEquals(0L, after.getValue("learnedPayloadBytes"))
            assertTrue(after.getValue("learnedMetadataCapacityBytes") < before.getValue("learnedMetadataCapacityBytes"))
            assertTrue(after.getValue("sessionWatchCapacityBytes") < before.getValue("sessionWatchCapacityBytes"))
            assertTrue(after.getValue("ownedPrimitiveBytes") < before.getValue("ownedPrimitiveBytes"))
            assertTrue(assertNotNull(reclaimed.afterBytes) < assertNotNull(reclaimed.beforeBytes))
            assertTrue(reclaimed.work <= 1_000_000L)
        }
    }

    @Test
    fun `tiny work allowances should defer without changing either learned store`() {
        for (native in listOf(false, true)) {
            for (allowance in listOf(0L, 1L, 7L)) {
                val session = PropagationSession(Problem(4, 0, emptyArray(),
                    arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
                val revision = session.learnedClauseRevision

                val reclaimed = session.reclaimLearnedMemory(0L, maxWork = allowance)

                assertEquals(ReclamationStatus.DEFERRED, reclaimed.status)
                assertTrue(reclaimed.work <= allowance)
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
                val session = PropagationSession(Problem(4, 0, emptyArray(),
                    arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)

                val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L,
                    maxScratchBytes = allowance)
                session.pinBool(0, false)

                assertEquals(ReclamationStatus.DEFERRED, reclaimed.status)
                assertEquals(1, session.learnedClauseCount)
                assertEquals(true, session.boolValue(1))
            }
        }
    }

    @Test
    fun `an exhausted preparation allowance should defer before publication on both stores`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(4, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            val allowance = session.sharingMemory(maxWork = 1_000_000L).work + 2L
            val revision = session.learnedClauseRevision

            val reclaimed = session.reclaimLearnedMemory(0L, maxWork = allowance)
            session.pinBool(0, false)

            assertEquals(ReclamationStatus.DEFERRED, reclaimed.status)
            assertNotNull(reclaimed.beforeBytes)
            assertTrue(reclaimed.work <= allowance)
            assertEquals(revision, session.learnedClauseRevision)
            assertEquals(1, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
        }
    }

    @Test
    fun `insufficient native index scratch should preserve the store before publication`() {
        val session = PropagationSession(Problem(4, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = true)
        assertTrue(session.usesNativeSat)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
        assertEquals(2, session.learnedClauseLiteralCount(0))
        val before = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

        val published = session.explanationState.forgetLearnedClauses(
            maxWork = 1_000_000L, maxScratchBytes = 32L) { _, _ -> false }
        val after = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

        assertFalse(published)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(2, session.learnedClauseLiteralCount(0))
        assertEquals(before.getValue("learnedArenaCapacityBytes"), after.getValue("learnedArenaCapacityBytes"))
        assertEquals(before.getValue("ownedPrimitiveBytes"), after.getValue("ownedPrimitiveBytes"))
    }

    @Test
    fun `cancellation during reclamation preparation should preserve the complete store`() {
        for (native in listOf(false, true)) {
            var limit = Long.MAX_VALUE
            lateinit var session: PropagationSession
            session = PropagationSession(Problem(4, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native,
                cancellation = ExecutionControl { limit != Long.MAX_VALUE && session.work >= limit })
            assertEquals(native, session.usesNativeSat)
            repeat(3) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 2) }
            val observationWork = session.sharingMemory(maxWork = 1_000_000L).work
            val revision = session.learnedClauseRevision
            limit = session.work + observationWork + 3L

            val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)
            limit = Long.MAX_VALUE
            session.pinBool(0, false)

            assertEquals(ReclamationStatus.CANCELLED, reclaimed.status)
            assertNotNull(reclaimed.beforeBytes)
            assertEquals(observationWork + 3L, reclaimed.work)
            assertEquals(revision, session.learnedClauseRevision)
            assertEquals(3, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
        }
    }

    @Test
    fun `reclamation should keep the live reason usable after sibling undo`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(3, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(4, 5)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(4, 5)), 4)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            session.pinBool(0, false)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()

            val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
            session.popToLevel(0)
            session.pinBool(0, false)

            assertEquals(ReclamationStatus.RECLAIMED, reclaimed.status)
            assertEquals(1, session.learnedClauseCount)
            assertEquals(true, session.boolValue(1))
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
        }
    }

    @Test
    fun `reclamation of a grown store should retain a branch reason through sibling undo`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(3, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(4, 5)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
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
    fun `a protected root reason should report its memory floor on both stores`() {
        for (native in listOf(false, true)) {
            val source = Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(1))))
            val session = PropagationSession(source, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()

            val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)

            assertEquals(ReclamationStatus.PROTECTED_FLOOR, reclaimed.status)
            assertTrue(assertNotNull(reclaimed.protectedBytes) > 0L)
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
        val row = requireNotNull(IntegerConflictRow.source(
            LinearPropagator(intArrayOf(), intArrayOf(0), longArrayOf(1), intArrayOf(0), LinearOp.LE, 8),
            useLo = true))
        session.addLearnedIntegerRow(row, 2)
        session.pinIntAtMost(0, 4)

        val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)
        session.popLast()

        assertEquals(ReclamationStatus.RECLAIMED, reclaimed.status)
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
        val row = requireNotNull(IntegerConflictRow.source(
            LinearPropagator(intArrayOf(), intArrayOf(0), longArrayOf(1), intArrayOf(0), LinearOp.LE, 8),
            useLo = true))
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
        session.importClause(SharedClause(intArrayOf(0, 2), longArrayOf(), 2), origin = 7)

        val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)
        session.pinBool(2, true)

        assertEquals(ReclamationStatus.RECLAIMED, reclaimed.status)
        assertEquals(1, session.learnedClauseCount)
        assertEquals(7, session.learnedClauseOrigin(0))
        assertEquals(true, session.boolValue(1))
        assertEquals(1L, session.learnedLifecycle().getValue("learningClauseConsumed"))
    }

    @Test
    fun `reclamation should release an unused pseudo Boolean row`() {
        val session = PropagationSession(Problem(4, 0, emptyArray(), emptyList()), pbLearning = true)
        session.addLearnedPb(longArrayOf(1, 1, 1, 1), intArrayOf(0, 2, 4, 6), 2L, 2)

        val reclaimed = session.reclaimLearnedMemory(0L, maxWork = 1_000_000L)
        val after = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

        assertEquals(ReclamationStatus.RECLAIMED, reclaimed.status)
        assertEquals(0, session.learnedClauseCount)
        assertEquals(0L, after.getValue("learnedPayloadBytes"))
        assertEquals(1L, session.learnedLifecycle().getValue("learningPbRetired"))
    }

    @Test
    fun `releasing a session should make retained memory stale on both stores`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(4, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            val work = session.work

            session.releaseRetainedState()
            session.releaseRetainedState()
            val released = session.sharingMemory()

            assertEquals(SharingMemoryStatus.STALE, released.status)
            assertNull(released.completeValues)
            assertTrue(released.values.isEmpty())
            assertEquals(0L, released.work)
            assertEquals(0, session.learnedClauseCount)
            assertEquals(work, session.work)
            assertEquals(1L, session.learnedLifecycle().getValue("learningClauseAdmitted"))
        }
    }

    @Test
    fun `native full compaction should release a live row beside already retired payload slots`() {
        val session = PropagationSession(Problem(4, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        session.maintainCapWindow(1, 65_536L, 1_048_576L, { false }) { it == 0 }
        assertEquals(1, session.activeLearnedClauseCount)
        val generation = session.learnedRetirementGeneration

        val published = session.compactLearnedClauses(1_000_000L, 1_048_576L, { false }) { _, _ -> false }

        assertTrue(published)
        assertEquals(0, session.learnedClauseCount)
        assertEquals(0, session.activeLearnedClauseCount)
        assertTrue(session.learnedRetirementGeneration > generation)
        val observed = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
        assertEquals(0L, observed.getValue("learnedPayloadBytes"))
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
    fun `repeated growth should return both stores to one released footprint`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(6, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(8, 10)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null

            val footprints = List(2) {
                repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
                repeat(40) {
                    session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false }
                }
                repeat(40) {
                    val work = session.work
                    session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true }
                    assertTrue(session.work - work <= 65_536L)
                }
                val observed = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
                observed.getValue("ownedPrimitiveBytes") to observed.getValue("ownedReferenceSlots")
            }

            assertEquals(0, session.activeLearnedClauseCount)
            assertEquals(1, footprints.distinct().size)
        }
    }

    @Test
    fun `growing retirement should keep a live root reason usable after sibling undo on both stores`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(6, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(8, 10)), Clause(intArrayOf(1)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()
            val held = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }

            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val released = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
            session.pinBool(2, false)
            session.popLast()

            assertEquals(1, session.activeLearnedClauseCount)
            assertEquals(held.getValue("learnedPayloadBytes"), released.getValue("learnedPayloadBytes"))
            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
            assertEquals(true, session.boolValue(1))
        }
    }

    @Test
    fun `a pending root assertion should survive growing cap windows on both stores`() {
        for (native in listOf(false, true)) {
            fun session() = PropagationSession(Problem(6, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(8, 10)), Clause(intArrayOf(1)))), nativeSat = native)
            val shared = SharedClause(intArrayOf(0, 2), longArrayOf(), 2)
            val unchanged = session()
            unchanged.importClause(shared, origin = 7)
            unchanged.pinBool(4, false)
            unchanged.popLast()
            val held = assertNotNull(unchanged.sharingMemory(maxWork = 1_000_000L).completeValues)
            val session = session()
            assertEquals(native, session.usesNativeSat)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }
            session.importClause(shared, origin = 7)

            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val pending = session.activeLearnedClauseCount
            session.pinBool(4, false)
            val published = session.boolValue(1)
            session.popLast()
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val released = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
            val active = session.activeLearnedClauseCount
            session.pinBool(4, false)

            // The general store retires around its pending attachment; the native lane defers until publication.
            assertEquals(if (native) 4001 else 1, pending)
            assertEquals(true, published)
            assertEquals(1, active)
            assertEquals(true, session.boolValue(1))
            assertEquals(held.getValue("learnedPayloadBytes"), released.getValue("learnedPayloadBytes"))
            assertTrue(released.getValue("sessionWatchCapacityBytes") <= held.getValue("sessionWatchCapacityBytes"))
            assertEquals(1L, session.learnedLifecycle().getValue("learningClauseConsumed"))
        }
    }

    @Test
    fun `cancelled cleanup of a grown store should resume to the released footprint on both stores`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(6, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(8, 10)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            val baseline = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            val retired = assertNotNull(session.sharingMemory(maxWork = 1_000_000L,
                maxScratchEntries = 1_000_000).completeValues)
            val generation = session.learnedRetirementGeneration
            val stopAt = session.work + 4L

            session.compactLearnedClauses(65_536L, 1_048_576L, { session.work >= stopAt }) { _, _ -> true }
            val cancelled = assertNotNull(session.sharingMemory(maxWork = 1_000_000L,
                maxScratchEntries = 1_000_000).completeValues)
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val resumed = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

            assertEquals(retired.getValue("ownedPrimitiveBytes"), cancelled.getValue("ownedPrimitiveBytes"))
            assertEquals(retired.getValue("ownedReferenceSlots"), cancelled.getValue("ownedReferenceSlots"))
            assertTrue(resumed.getValue("sessionWatchCapacityBytes") <= baseline.getValue("sessionWatchCapacityBytes"))
            assertTrue(resumed.getValue("ownedPrimitiveBytes") <= baseline.getValue("ownedPrimitiveBytes"))
            assertEquals(generation, session.learnedRetirementGeneration)
        }
    }

    @Test
    fun `a reseed retracting a decision mid cleanup should still release a grown store on both stores`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(6, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(8, 10)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            val policy = if (native) NativeCapConfiguration(false, 2, 6) else null
            val baseline = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)
            repeat(4000) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }, nativePolicy = policy) { false } }
            session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true }
            session.pinBool(4, false)

            session.seed(Assumptions.None)
            repeat(40) { session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true } }
            val released = assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

            assertEquals(null, session.boolValue(5))
            assertEquals(0, session.activeLearnedClauseCount)
            assertTrue(released.getValue("sessionWatchCapacityBytes") <= baseline.getValue("sessionWatchCapacityBytes"))
            assertTrue(released.getValue("ownedPrimitiveBytes") <= baseline.getValue("ownedPrimitiveBytes"))
        }
    }
}
