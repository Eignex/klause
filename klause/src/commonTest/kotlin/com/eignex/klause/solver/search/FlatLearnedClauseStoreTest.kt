package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatLearnedClauseStoreTest {
    private class TrailWatchHost(
        val trail: SearchTrail = SearchTrail(),
    ) : ClauseWatchHost {
        val impliedLiterals = ArrayList<Int>()
        val conflictedClauses = ArrayList<Int>()

        fun assignLiteral(literal: Int) {
            trail.assignBool(literal ushr 1, if ((literal and 1) == 0) 1 else 0, source = null, atoms = null)
        }

        override fun truth(literal: Int): Boolean? = when (trail.literalTruth(literal)) {
            1 -> true
            0 -> false
            else -> null
        }

        override fun levelOf(literal: Int): Int = trail.levelOf(literal)

        override fun implied(clause: Int, literal: Int): ComponentResult {
            impliedLiterals.add(literal)
            return ComponentResult.Consistent
        }

        override fun conflicted(clause: Int): ComponentResult {
            conflictedClauses.add(clause)
            return ComponentResult.Conflict(SearchExplanation(intArrayOf(clause)))
        }
    }

    private fun unboundedBudget() = ReclamationPreparation(
        maxWork = Long.MAX_VALUE,
        maxScratchBytes = Long.MAX_VALUE,
        cancelled = { false },
        charge = {},
    )

    private fun assertImplied(store: FlatLearnedClauseStore, falsified: Int, expected: Set<Int>) {
        val host = TrailWatchHost()
        host.assignLiteral(falsified xor 1)
        assertIs<ComponentResult.Consistent>(store.propagate(falsified, host, host.trail))
        assertEquals(expected, host.impliedLiterals.toSet())
    }

    private fun stepReclamation(
        store: FlatLearnedClauseStore,
        allowance: Long,
        cancelled: () -> Boolean = { false },
    ): Long {
        var charged = 0L
        val budget = ReclamationPreparation(allowance, Long.MAX_VALUE, cancelled) { charged += it }
        try {
            store.advanceReclamation(budget) {}
        } catch (_: ReclamationPreparation.Deferred) {
            // Expected when a bounded window pauses mid-reclamation.
        }
        return charged
    }

    @Test
    fun `interrupted watch reclamation should finish linearly across tiny restart allowances`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val liveA = store.add(intArrayOf(0, 2), lbd = 1)
        val liveB = store.add(intArrayOf(0, 4), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(liveA, setupHost))
        assertIs<ComponentResult.Consistent>(store.attach(liveB, setupHost))
        val retiredCount = LEARNED_COMPACTION_MIN_RETIRED + 576
        val retiredIds = IntArray(retiredCount) { i ->
            val id = store.add(intArrayOf(0, (i + 4) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            id
        }
        val retireBudget = unboundedBudget()
        for (id in retiredIds) store.retire(id, retireBudget)
        assertTrue(store.shouldReclaim())

        var totalCharged = stepReclamation(store, allowance = 16L)
        assertTrue(store.reclaimActive)
        var rounds = 1
        while (store.reclaimActive && rounds < 20_000) {
            val charged = stepReclamation(store, allowance = 4L)
            assertTrue(charged <= 4L)
            totalCharged += charged
            rounds++
        }

        assertFalse(store.reclaimActive)
        assertTrue(totalCharged < retiredCount.toLong() * 8L)
        val slotsAfterReclaim = store.allocatedSlots
        val reusedId = store.add(intArrayOf(10_000, 10_002), lbd = 2)
        assertTrue(reusedId >= 0)
        assertEquals(slotsAfterReclaim, store.allocatedSlots)

        val propHost = TrailWatchHost()
        propHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.propagate(0, propHost, propHost.trail))
        assertEquals(setOf(2, 4), propHost.impliedLiterals.toSet())
    }

    @Test
    fun `partial watch reclamation should keep live postings active for propagation between restarts`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val retiredCount = LEARNED_COMPACTION_MIN_RETIRED + 176
        val liveFront = store.add(intArrayOf(0, 2), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(liveFront, setupHost))
        val retiredIds = IntArray(retiredCount)
        for (i in 0 until retiredCount / 2) {
            val id = store.add(intArrayOf(0, (i + 10) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            retiredIds[i] = id
        }
        val liveMiddle = store.add(intArrayOf(0, 6), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(liveMiddle, setupHost))
        for (i in retiredCount / 2 until retiredCount) {
            val id = store.add(intArrayOf(0, (i + 10) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            retiredIds[i] = id
        }
        val liveBack = store.add(intArrayOf(0, 4), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(liveBack, setupHost))

        val retireBudget = unboundedBudget()
        for (id in retiredIds) store.retire(id, retireBudget)

        var pausedChecks = 0
        while (store.shouldReclaim()) {
            stepReclamation(store, allowance = 64L)
            if (store.reclaimActive && pausedChecks < 4) {
                pausedChecks++
                val host = TrailWatchHost()
                host.assignLiteral(1)
                assertIs<ComponentResult.Consistent>(store.propagate(0, host, host.trail))
                assertEquals(setOf(2, 4, 6), host.impliedLiterals.toSet())
            }
        }
        assertTrue(pausedChecks > 0)

        val finalHost = TrailWatchHost()
        finalHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.propagate(0, finalHost, finalHost.trail))
        assertEquals(setOf(2, 4, 6), finalHost.impliedLiterals.toSet())
    }

    @Test
    fun `interleaved watch mutations during partial sweeps should keep recycled clause ids sound`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val sparseLitA = MAX_DENSE_CLAUSE_LITERAL + 4
        val sparseLitB = MAX_DENSE_CLAUSE_LITERAL + 8
        val sparseLitEmpty = MAX_DENSE_CLAUSE_LITERAL + 12

        val liveDenseConflict = store.add(intArrayOf(0, 2), lbd = 1)
        val liveDenseRecheck = store.add(intArrayOf(0, 4, 6), lbd = 1)
        val liveSparseA = store.add(intArrayOf(sparseLitA, 10), lbd = 1)
        val liveSparseB = store.add(intArrayOf(sparseLitB, 12), lbd = 1)
        for (id in intArrayOf(liveDenseConflict, liveDenseRecheck, liveSparseA, liveSparseB)) {
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
        }

        val retiredIds = ArrayList<Int>()
        repeat(LEARNED_COMPACTION_MIN_RETIRED) { i ->
            val id = store.add(intArrayOf(0, (i + 20) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            retiredIds.add(id)
        }
        repeat(200) { i ->
            val idA = store.add(intArrayOf(sparseLitA, (i + 1_100) * 2), lbd = 4)
            val idB = store.add(intArrayOf(sparseLitB, (i + 1_300) * 2), lbd = 4)
            val idEmpty = store.add(intArrayOf(sparseLitEmpty, (i + 1_500) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(idA, setupHost))
            assertIs<ComponentResult.Consistent>(store.attach(idB, setupHost))
            assertIs<ComponentResult.Consistent>(store.attach(idEmpty, setupHost))
            retiredIds.add(idA)
            retiredIds.add(idB)
            retiredIds.add(idEmpty)
        }
        val retireBudget = unboundedBudget()
        for (id in retiredIds) store.retire(id, retireBudget)

        // Pause inside dense list 0, then interleave addWatch, early-conflict propagate, removeWatch via recheck,
        // and post-cutoff retirement.
        stepReclamation(store, allowance = 48L)
        assertTrue(store.reclaimActive)

        val liveAddedDuringSweep = store.add(intArrayOf(0, 14), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(liveAddedDuringSweep, setupHost))
        val retiredAfterCutoff = store.add(intArrayOf(0, 16), lbd = 4)
        assertIs<ComponentResult.Consistent>(store.attach(retiredAfterCutoff, setupHost))
        store.retire(retiredAfterCutoff, retireBudget)

        val conflictHost = TrailWatchHost()
        conflictHost.assignLiteral(1)
        conflictHost.assignLiteral(3)
        assertIs<ComponentResult.Conflict>(store.propagate(0, conflictHost, conflictHost.trail))

        val recheckHost = TrailWatchHost()
        recheckHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.recheck(liveDenseRecheck, recheckHost))

        // Advance into sparse lists, then grow denseWatches and empty one sparse list while paused.
        var denseGrown = false
        var sparseEmptied = false
        var steps = 0
        while (store.reclaimActive && steps < 400) {
            stepReclamation(store, allowance = 64L)
            steps++
            if (store.reclaimActive && !denseGrown && steps == 42) {
                denseGrown = true
                val highDense = store.add(intArrayOf(8_192, 8_194), lbd = 1)
                assertIs<ComponentResult.Consistent>(store.attach(highDense, setupHost))
            }
            if (store.reclaimActive && !sparseEmptied && steps == 44) {
                sparseEmptied = true
                val emptyHost = TrailWatchHost()
                emptyHost.assignLiteral(sparseLitEmpty xor 1)
                assertIs<ComponentResult.Consistent>(store.propagate(sparseLitEmpty, emptyHost, emptyHost.trail))
            }
        }
        assertFalse(store.reclaimActive)

        // Reuse every recycled clause id with unrelated literals; any missed retired watch would now misfire.
        val slotsBeforeReuse = store.allocatedSlots
        repeat(1_000) { i ->
            val base = 30_000 + i * 4
            val reused = store.add(intArrayOf(base, base + 2), lbd = 2)
            assertIs<ComponentResult.Consistent>(store.attach(reused, setupHost))
        }
        assertEquals(slotsBeforeReuse, store.allocatedSlots)
        assertImplied(store, 0, setOf(2, 14))
        assertImplied(store, sparseLitA, setOf(10))
        assertImplied(store, sparseLitB, setOf(12))
        assertImplied(store, 8_192, setOf(8_194))
    }

    @Test
    fun `cancellation during watch reclamation should stop promptly and resume cleanly`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val retiredCount = LEARNED_COMPACTION_MIN_RETIRED + 76
        val retiredIds = IntArray(retiredCount) { i ->
            val id = store.add(intArrayOf(0, (i + 10) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            id
        }
        // Append live clauses at the tail so the backward sweep encounters live entries immediately.
        val liveCount = 400
        for (i in 0 until liveCount) {
            val id = store.add(intArrayOf(0, (i + 5_000) * 2), lbd = 1)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
        }
        val retireBudget = unboundedBudget()
        for (id in retiredIds) store.retire(id, retireBudget)

        var polls = 0
        val chargedBeforeCancel = stepReclamation(
            store,
            allowance = Long.MAX_VALUE,
            cancelled = { ++polls > 20 },
        )

        assertTrue(store.reclaimActive)
        assertTrue(chargedBeforeCancel <= 20L)

        var resumedSteps = 0
        while (store.reclaimActive && resumedSteps < 500) {
            stepReclamation(store, allowance = 64L)
            resumedSteps++
        }
        assertFalse(store.reclaimActive)

        val verifyHost = TrailWatchHost()
        verifyHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.propagate(0, verifyHost, verifyHost.trail))
        assertEquals(liveCount, verifyHost.impliedLiterals.size)
        assertEquals(10_000, verifyHost.impliedLiterals.min())
        assertEquals((liveCount - 1 + 5_000) * 2, verifyHost.impliedLiterals.max())
    }

    @Test
    fun `clear all during active watch reclamation should reset sweep state cleanly`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val liveId = store.add(intArrayOf(0, 2), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(liveId, setupHost))
        val retireBudget = unboundedBudget()
        repeat(LEARNED_COMPACTION_MIN_RETIRED) { i ->
            val id = store.add(intArrayOf(0, (i + 4) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            store.retire(id, retireBudget)
        }

        stepReclamation(store, allowance = 32L)
        assertTrue(store.reclaimActive)

        store.retire(liveId, retireBudget)
        store.clearAll()

        assertFalse(store.reclaimActive)
        val freshId = store.add(intArrayOf(0, 4), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(freshId, setupHost))
        val verifyHost = TrailWatchHost()
        verifyHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.propagate(0, verifyHost, verifyHost.trail))
        assertEquals(listOf(4), verifyHost.impliedLiterals)
    }

    @Test
    fun `aging recently used clauses should yield and finish across short grants`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val host = TrailWatchHost()
        val survivors = IntArray(12) { store.add(intArrayOf(0, 2 * it + 2), 1) }
        store.add(intArrayOf(40, 42), 8)
        store.reduceToCap(survivors.size, unboundedBudget(), {}, {})
        for (id in survivors) store.noteUsedInConflict(id, host)

        assertFailsWith<ReclamationPreparation.Deferred> {
            store.reduceToCap(survivors.size, ReclamationPreparation(0, 64, { false }, {}), {}, {})
        }
        store.addPermanent(intArrayOf(0, 24), 1)
        var finished = false
        for (attempt in survivors.indices) {
            try {
                store.reduceToCap(survivors.size, ReclamationPreparation(1, 64, { false }, {}), {}, {})
                finished = true
                break
            } catch (_: ReclamationPreparation.Deferred) {
                continue
            }
        }

        assertTrue(finished)
        assertTrue(survivors.none(store::isRetired))
    }

    @Test
    fun `signature growth should charge migration while keeping both tables searchable`() {
        var growthWork = 0L
        var controlWork = 0L
        val growing = FlatLearnedClauseStore(0, WorkMeter { growthWork += it })
        val control = FlatLearnedClauseStore(0, WorkMeter { controlWork += it })
        val threshold = LEARNED_INITIAL_SIG_CAPACITY * 3 / 4
        repeat(threshold) {
            growing.add(intArrayOf(it * 2), 1)
            control.add(intArrayOf(it * 2), 1)
        }
        control.retireScoped(threshold - 1)
        growthWork = 0L
        controlWork = 0L

        val next = intArrayOf(threshold * 2)
        growing.add(next, 1)
        control.add(next, 1)

        assertTrue(growthWork > controlWork)
        for (i in 0..threshold) assertEquals(-1, growing.add(intArrayOf(i * 2), 1))
        growing.retireScoped(1)
        assertTrue(growing.add(intArrayOf(2), 1) >= 0)
    }

    @Test
    fun `sparse reclamation should fund each key within a small scratch allowance`() {
        val host = TrailWatchHost()
        val charges = ArrayList<Long>()
        for (keys in listOf(7, 17)) {
            val store = FlatLearnedClauseStore(0)
            repeat(LEARNED_COMPACTION_MIN_RETIRED) { i ->
                val id = if (i < 17) {
                    val left = MAX_DENSE_CLAUSE_LITERAL + 2 * (i % keys)
                    val right = MAX_DENSE_CLAUSE_LITERAL + 2 * ((i + 1 + i / keys) % keys)
                    store.add(intArrayOf(left, right), 1).also { store.attach(it, host) }
                } else {
                    store.add(intArrayOf(i * 2), 1)
                }
                store.retireScoped(id)
            }

            var work = 0L
            repeat(400) {
                if (store.shouldReclaim()) {
                    try {
                        store.advanceReclamation(ReclamationPreparation(9, 64, { false }) { work += it }) {}
                    } catch (_: ReclamationPreparation.Deferred) {
                        // The next window continues the same sweep.
                    }
                }
            }

            assertFalse(store.shouldReclaim())
            charges.add(work)
            val slots = store.allocatedSlots
            repeat(slots) { store.add(intArrayOf(2 * it), 1) }
            assertEquals(slots, store.allocatedSlots)
            assertImplied(store, MAX_DENSE_CLAUSE_LITERAL, emptySet())
        }
        assertTrue(charges.last() > charges.first())
    }

    @Test
    fun `reclamation should shrink a sparse clause page when a window can pay for the copy`() {
        for (window in listOf(32L, 10_000L)) {
            val store = FlatLearnedClauseStore(0)
            val literals = IntArray(500) { 2 * it + 2 }
            val live = store.add(literals, 4)
            store.attach(live, TrailWatchHost())
            val hole = store.add(IntArray(500) { 2 * it + 2_000 }, 4)
            repeat(LEARNED_COMPACTION_MIN_RETIRED - 1) {
                store.retireScoped(store.add(intArrayOf(2 * it + 4), 1))
            }
            store.retireScoped(hole)
            val held = store.usedLiteralInts

            var windows = 0
            while (store.shouldReclaim() && windows < 200) {
                stepReclamation(store, window)
                windows++
            }

            assertFalse(store.shouldReclaim())
            assertEquals(window > 32L, store.usedLiteralInts < held)
            assertEquals(literals.toSet(), store.copyExplanation(live).literals.toSet())
            assertEquals(-1, store.add(literals, 4))
        }
    }

    @Test
    fun `retired unit cleanup should pause before recycling the queued ids`() {
        val store = FlatLearnedClauseStore(0)
        val host = TrailWatchHost()
        repeat(LEARNED_COMPACTION_MIN_RETIRED) {
            val id = store.add(intArrayOf(2 * it), 1)
            store.attach(id, host)
            store.retireScoped(id)
        }

        stepReclamation(store, 16)

        assertTrue(store.unitCount > 0)
        for (window in 1..500) {
            if (!store.reclaimActive) break
            stepReclamation(store, 8)
        }
        assertFalse(store.reclaimActive)
        assertEquals(0, store.unitCount)
    }

    @Test
    fun `a stopped insertion during signature growth should be safe to retry`() {
        var remaining = Int.MAX_VALUE
        val store = FlatLearnedClauseStore(0, WorkMeter {
            if (--remaining < 0) throw ReclamationPreparation.Deferred
        })
        val threshold = LEARNED_INITIAL_SIG_CAPACITY * 3 / 4
        repeat(threshold) { store.add(intArrayOf(2 * it), 1) }
        val pending = intArrayOf(2 * threshold)

        remaining = 3
        assertFailsWith<ReclamationPreparation.Deferred> { store.add(pending, 1) }
        remaining = Int.MAX_VALUE

        assertEquals(threshold, store.size)
        assertEquals(threshold, store.add(pending, 1))
        for (i in 0..threshold) assertEquals(-1, store.add(intArrayOf(2 * i), 1))
    }

    @Test
    fun `permanent clauses should not count against learned clause cap reductions`() {
        val store = FlatLearnedClauseStore(glueLbd = 2)
        val permanentIds = IntArray(20) {
            store.decodeClauseId(store.addPermanent(intArrayOf(it * 4, it * 4 + 2), 4))
        }
        repeat(10) {
            store.add(intArrayOf((it + 30) * 4, (it + 30) * 4 + 2), 4)
        }
        var retired = 0

        store.reduceToCap(cap = 4, budget = unboundedBudget(), onReductionStarted = {}) { retired++ }

        assertEquals(6, retired)
        assertEquals(24, store.size)
        assertTrue(permanentIds.none(store::isRetired))
    }

    @Test
    fun `sparse duplicate detection should scale linearly in clause length`() {
        fun duplicateWork(len: Int): Long {
            var work = 0L
            val store = FlatLearnedClauseStore(0, WorkMeter { work += it })
            val clause = IntArray(len) { if (it == len - 1) LEARNED_MAX_DENSE_EQ_LITERAL else it * 2 }
            assertTrue(store.add(clause, lbd = 4) >= 0)
            val reversed = clause.reversedArray()
            work = 0L
            assertEquals(-1, store.add(reversed, lbd = 4))
            assertEquals(1, store.size)
            return work
        }

        val smallLen = 400
        val largeLen = 3_200
        val smallWork = duplicateWork(smallLen)
        val largeWork = duplicateWork(largeLen)

        assertTrue(largeWork < smallWork * 16L)
        assertTrue(largeWork < largeLen.toLong() * 10L)
    }

    @Test
    fun `sparse duplicate detection should preserve literal multiplicities`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val sparse = LEARNED_MAX_DENSE_EQ_LITERAL

        assertTrue(store.add(intArrayOf(sparse, sparse, 2, 4), lbd = 2) >= 0)
        assertEquals(-1, store.add(intArrayOf(4, sparse, 2, sparse), lbd = 2))
        assertTrue(store.add(intArrayOf(sparse, 2, 2, 4), lbd = 2) >= 0)
        assertTrue(store.add(intArrayOf(sparse, sparse, 2, 6), lbd = 2) >= 0)

        assertTrue(store.add(intArrayOf(0, 0, 2, 4), lbd = 2) >= 0)
        assertEquals(-1, store.add(intArrayOf(4, 0, 2, 0), lbd = 2))
        assertTrue(store.add(intArrayOf(0, 2, 2, 4), lbd = 2) >= 0)

        assertTrue(store.add(intArrayOf(-2, 0, 2), lbd = 2) >= 0)
        assertEquals(-1, store.add(intArrayOf(2, -2, 0), lbd = 2))
        assertTrue(store.add(intArrayOf(-2, 0, 4), lbd = 2) >= 0)
    }

    @Test
    fun `stopped sparse comparison should leave the store unchanged and succeed on retry`() {
        var remaining = Long.MAX_VALUE
        val store = FlatLearnedClauseStore(0, WorkMeter {
            remaining -= it
            if (remaining < 0L) throw ReclamationPreparation.Deferred
        })
        val len = 1_500
        val clause = IntArray(len) { if (it == 0) LEARNED_MAX_DENSE_EQ_LITERAL else it * 2 }
        assertTrue(store.add(clause, lbd = 4) >= 0)
        val reversed = clause.reversedArray()

        remaining = len.toLong() + 200L
        assertFailsWith<ReclamationPreparation.Deferred> { store.add(reversed, lbd = 4) }
        assertEquals(1, store.size)

        remaining = len.toLong() * 10L
        assertEquals(-1, store.add(reversed, lbd = 4))
        assertEquals(1, store.size)
    }

    @Test
    fun `rechecking ternary clauses sharing a falsified watch should keep all watches sound`() {
        var work = 0L
        val store = FlatLearnedClauseStore(glueLbd = 0, charge = WorkMeter { work += it })
        val setupHost = TrailWatchHost()
        val count = 1_500
        val shared = 0
        val ids = IntArray(count) { i ->
            val a = (2 * i + 2) * 2
            val b = (2 * i + 3) * 2
            store.add(intArrayOf(shared, a, b), lbd = 3).also {
                assertIs<ComponentResult.Consistent>(store.attach(it, setupHost))
            }
        }
        val tailBinaryLit = (2 * count + 10) * 2
        val tailBinary = store.add(intArrayOf(shared, tailBinaryLit), lbd = 2)
        assertIs<ComponentResult.Consistent>(store.attach(tailBinary, setupHost))

        val recheckHost = TrailWatchHost()
        recheckHost.assignLiteral(shared xor 1)
        work = 0L
        for (id in ids) {
            val before = work
            assertIs<ComponentResult.Consistent>(store.recheck(id, recheckHost))
            assertTrue(work - before < 32L)
        }
        assertTrue(work < count.toLong() * 32L)

        assertImplied(store, shared, setOf(tailBinaryLit))
        for (idx in intArrayOf(0, count / 2, count - 1)) {
            val a = (2 * idx + 2) * 2
            val b = (2 * idx + 3) * 2
            val hostA = TrailWatchHost()
            hostA.assignLiteral(shared xor 1)
            hostA.assignLiteral(a xor 1)
            assertIs<ComponentResult.Consistent>(store.propagate(a, hostA, hostA.trail))
            assertEquals(listOf(b), hostA.impliedLiterals)

            val hostB = TrailWatchHost()
            hostB.assignLiteral(shared xor 1)
            hostB.assignLiteral(b xor 1)
            assertIs<ComponentResult.Consistent>(store.propagate(b, hostB, hostB.trail))
            assertEquals(listOf(a), hostB.impliedLiterals)
        }
    }

    @Test
    fun `recheck should keep watch positions aligned across watch moves swaps duplicates and reclamation`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val sparse = MAX_DENSE_CLAUSE_LITERAL + 4

        // Cover single-watch replacement (keeping slot 0 or slot 1), double-watch replacement,
        // binary swap, duplicate literals, and sparse watch removal.
        val keep0 = store.add(intArrayOf(2, 0, 10), lbd = 4)
        val keep1 = store.add(intArrayOf(0, 4, 12), lbd = 4)
        val bothMove = store.add(intArrayOf(0, 6, 14, 16), lbd = 4)
        val binarySwap = store.add(intArrayOf(0, 18), lbd = 1)
        val dupClause = store.add(intArrayOf(0, 0, 20, 22), lbd = 1)
        val sparseClause = store.add(intArrayOf(sparse, 24, 26), lbd = 1)
        val liveIds = intArrayOf(keep0, keep1, bothMove, binarySwap, dupClause, sparseClause)
        for (id in liveIds) assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
        // Move live clauses across LBD buckets and promote to permanent before rechecking their watches.
        store.noteUsedInConflict(keep0, setupHost)
        store.addPermanent(intArrayOf(0, 4, 12), lbd = 4)
        store.noteUsedInConflict(bothMove, setupHost)

        val retireBudget = unboundedBudget()
        repeat(LEARNED_COMPACTION_MIN_RETIRED) { i ->
            val id = store.add(intArrayOf(0, (i + 100) * 2), lbd = 4)
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
            store.retire(id, retireBudget)
        }

        val host = TrailWatchHost()
        host.assignLiteral(1) // falsify 0
        host.assignLiteral(7) // falsify 6
        host.assignLiteral(sparse xor 1) // falsify sparse
        for (id in liveIds) assertIs<ComponentResult.Consistent>(store.recheck(id, host))

        var rounds = 0
        while (store.shouldReclaim() && rounds < 200) {
            stepReclamation(store, allowance = 64L)
            rounds++
        }
        assertFalse(store.reclaimActive)

        assertImplied(store, 0, setOf(18))
        assertImplied(store, sparse, emptySet())

        val verifyKeep0 = TrailWatchHost()
        verifyKeep0.assignLiteral(1)
        verifyKeep0.assignLiteral(11)
        assertIs<ComponentResult.Consistent>(store.propagate(10, verifyKeep0, verifyKeep0.trail))
        assertEquals(listOf(2), verifyKeep0.impliedLiterals)

        val verifyBoth = TrailWatchHost()
        verifyBoth.assignLiteral(1)
        verifyBoth.assignLiteral(7)
        verifyBoth.assignLiteral(15)
        assertIs<ComponentResult.Consistent>(store.propagate(14, verifyBoth, verifyBoth.trail))
        assertEquals(listOf(16), verifyBoth.impliedLiterals)

        val verifyDup = TrailWatchHost()
        verifyDup.assignLiteral(1)
        verifyDup.assignLiteral(21)
        assertIs<ComponentResult.Consistent>(store.propagate(20, verifyDup, verifyDup.trail))
        assertEquals(listOf(22), verifyDup.impliedLiterals)

        val verifySparse = TrailWatchHost()
        verifySparse.assignLiteral(sparse xor 1)
        verifySparse.assignLiteral(25)
        assertIs<ComponentResult.Consistent>(store.propagate(24, verifySparse, verifySparse.trail))
        assertEquals(listOf(26), verifySparse.impliedLiterals)
    }

    @Test
    fun `cancelled or work stopped recheck should leave existing watches intact for retry`() {
        var remaining = Long.MAX_VALUE
        val store = FlatLearnedClauseStore(glueLbd = 0, charge = WorkMeter {
            remaining -= it
            if (remaining < 0L) throw ReclamationPreparation.Deferred
        })
        val setupHost = TrailWatchHost()
        val wideLen = 4 * CANCELLATION_POLL_MAX_INTERVAL
        val wideLits = IntArray(wideLen) { it * 2 }
        val wideId = store.add(wideLits, lbd = 4)
        val ternaryId = store.add(intArrayOf(0, 10_000, 10_002), lbd = 3)
        assertIs<ComponentResult.Consistent>(store.attach(wideId, setupHost))
        assertIs<ComponentResult.Consistent>(store.attach(ternaryId, setupHost))

        val host = TrailWatchHost()
        host.assignLiteral(1) // falsify literal 0

        // Cancellation mid-orderWatches returns Indeterminate and keeps original watches untouched.
        var polls = 0
        assertIs<ComponentResult.Indeterminate>(store.recheck(wideId, host, cancelled = { ++polls >= 1 }))
        assertEquals(1, polls)

        // Work stop during recheck leaves ternary watches intact so retry completes cleanly.
        remaining = 1L
        assertFailsWith<ReclamationPreparation.Deferred> { store.recheck(ternaryId, host) }
        remaining = Long.MAX_VALUE

        // Retrying both succeeds and moves their watches off literal 0.
        assertIs<ComponentResult.Consistent>(store.recheck(wideId, host))
        assertIs<ComponentResult.Consistent>(store.recheck(ternaryId, host))
        assertImplied(store, 0, emptySet())

        val verifyTernary = TrailWatchHost()
        verifyTernary.assignLiteral(1)
        verifyTernary.assignLiteral(10_001)
        assertIs<ComponentResult.Consistent>(store.propagate(10_000, verifyTernary, verifyTernary.trail))
        assertEquals(listOf(10_002), verifyTernary.impliedLiterals)
    }

    @Test
    fun `unassignedPermanentLiteral should resume intra-clause scan after cancellation`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val count = 1024
        val lits = IntArray(count) { it * 2 }
        val id = store.addPermanent(lits, lbd = 0)
        assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))

        val host = TrailWatchHost()
        for (i in 0 until count - 1) {
            host.assignLiteral(i * 2 + 1)
        }
        host.trail.enter(SearchDecision.Bool(lits.last()))
        host.assignLiteral(lits.last())

        var firstChecks = 0
        var result = store.unassignedPermanentLiteral(host.trail, cancelled = { ++firstChecks > 2 })
        assertEquals(FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED, result)

        var rounds = 1
        while (result == FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED && rounds < 64) {
            var checks = 0
            result = store.unassignedPermanentLiteral(host.trail, cancelled = { ++checks > 2 })
            rounds++
        }
        assertEquals(FlatLearnedClauseStore.PERMANENT_SCAN_NONE, result)
    }

    @Test
    fun `unassignedPermanentLiteral should restart prefix scan when cached unassigned literal becomes false`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setupHost = TrailWatchHost()
        val count = 1024
        val lits = IntArray(count) { it * 2 }
        val id = store.addPermanent(lits, lbd = 0)
        assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))

        val host = TrailWatchHost()
        for (i in 3 until count) {
            host.assignLiteral(i * 2 + 1)
        }

        var firstChecks = 0
        var result = store.unassignedPermanentLiteral(host.trail, cancelled = { ++firstChecks > 2 })
        assertEquals(FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED, result)

        var rounds = 1
        while (result == FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED && rounds < 64) {
            var checks = 0
            result = store.unassignedPermanentLiteral(host.trail, cancelled = { ++checks > 2 })
            rounds++
        }
        assertEquals(lits[0], result)

        host.assignLiteral(lits[0] xor 1)
        val afterFalsify = store.unassignedPermanentLiteral(host.trail)
        assertEquals(lits[1], afterFalsify)
    }
}
