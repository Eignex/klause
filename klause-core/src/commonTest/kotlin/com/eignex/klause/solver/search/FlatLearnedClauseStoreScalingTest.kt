package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatLearnedClauseStoreScalingTest {
    private fun mix32(value: Int): Int {
        var mixed = value xor (value ushr 16)
        mixed *= -2048144789
        mixed = mixed xor (mixed ushr 13)
        mixed *= -1028477387
        return mixed xor (mixed ushr 16)
    }

    // Generates distinct binary clauses whose hashes all match modulo [modulus] (a power of two).
    private fun collidingBinaryClauses(count: Int, modulus: Int = 8_192): Array<IntArray> {
        val mask = modulus - 1
        val partner = IntArray(modulus) { -1 }
        var filled = 0
        var candidate = 0
        while (filled < modulus && candidate < 1_000_000) {
            val residue = mix32(candidate) and mask
            if (partner[residue] < 0) {
                partner[residue] = candidate
                filled++
            }
            candidate += 2
        }
        val result = ArrayList<IntArray>(count)
        var first = candidate + 2
        while (result.size < count) {
            val second = partner[(-mix32(first)) and mask]
            if (second >= 0 && second != first) {
                result.add(intArrayOf(first, second))
            }
            first += 2
        }
        return result.toTypedArray()
    }

    @Test
    fun `a grant too short for storage growth should stop before reserving an id`() {
        var remaining = Long.MAX_VALUE
        var charged = 0L
        val store = FlatLearnedClauseStore(0, WorkMeter { units ->
            charged += units
            remaining -= units
            if (remaining < 0L) throw ReclamationPreparation.Deferred
        })
        val boundary = 1_024
        for (i in 0 until boundary) {
            charged = 0L
            assertEquals(i, store.add(intArrayOf(i * 2), lbd = 1))
        }

        remaining = charged
        assertFailsWith<ReclamationPreparation.Deferred> { store.add(intArrayOf(boundary * 2), lbd = 1) }
        assertEquals(boundary, store.size)
        assertEquals(boundary, store.allocatedSlots)

        remaining = Long.MAX_VALUE
        assertEquals(boundary, store.add(intArrayOf(boundary * 2), lbd = 1))
        assertEquals(listOf(boundary * 2), store.copyExplanation(boundary).literals.toList())
        assertEquals(-1, store.add(intArrayOf(0), lbd = 1))
    }

    @Test
    fun `clause storage growth should charge in proportion to the expanded capacity`() {
        var charged = 0L
        val store = FlatLearnedClauseStore(glueLbd = 2, charge = WorkMeter { charged += it })
        val span = 4_096
        var firstGrowthWork = 0L
        var steadyWork = 0L
        for (i in 0..2 * span) {
            charged = 0L
            store.add(intArrayOf(0, (i + 2) * 2), lbd = 5)
            if (i == span) firstGrowthWork = charged
            if (i == span + 1) steadyWork = charged
        }
        val secondGrowthWork = charged
        assertTrue(firstGrowthWork > steadyWork)
        assertTrue(secondGrowthWork <= firstGrowthWork * 3L)
    }

    @Test
    fun `reclamation across storage pages should preserve surviving and reused watches`() {
        val store = FlatLearnedClauseStore(glueLbd = 2)
        val setupHost = TrailWatchHost()
        val span = 4_096
        repeat(3 * span + 64) { i ->
            val lits = intArrayOf(0, (i + 2) * 2)
            val lbd = if (i % 7 == 0) 2 else 5
            val id = if (i % 11 == 0) store.decodeClauseId(store.addPermanent(lits, lbd)) else store.add(lits, lbd)
            assertEquals(i, id)
        }
        val sampleIds = intArrayOf(0, span - 1, span, span + 7, 2 * span + 3, 3 * span + 10, 3 * span + 63)
        for (id in sampleIds) {
            val expectedLits = intArrayOf(0, (id + 2) * 2)
            assertEquals(2, store.lengthOf(id))
            assertEquals(if (id % 7 == 0) 2 else 5, store.lbdOf(id))
            assertEquals(id % 11 == 0, store.isPermanent(id))
            assertEquals(expectedLits.toList(), store.copyExplanation(id).literals.toList())
            assertEquals(-1, store.add(expectedLits, lbd = 5))
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
        }

        var retired = 0
        store.reduceToCap(cap = 128, budget = unboundedBudget(), onReductionStarted = {}) { retired++ }
        assertTrue(retired > 2 * span)
        val survivingSamples = sampleIds.filter { !store.isRetired(it) }
        assertTrue(survivingSamples.size >= 4)
        assertTrue(store.shouldReclaim())
        var rounds = 0
        while (store.shouldReclaim() && rounds < 2_000) {
            stepReclamation(store, allowance = 256L)
            rounds++
        }
        assertFalse(store.shouldReclaim())

        val slotsBeforeReuse = store.allocatedSlots
        val reused = IntArray(64) { i ->
            val base = 200_000 + i * 4
            store.add(intArrayOf(base, base + 2), lbd = 4).also {
                assertTrue(it >= 0)
                assertIs<ComponentResult.Consistent>(store.attach(it, setupHost))
            }
        }
        assertEquals(slotsBeforeReuse, store.allocatedSlots)

        val propHost = TrailWatchHost()
        propHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.propagate(0, propHost, propHost.trail))
        for (id in survivingSamples) {
            assertTrue(((id + 2) * 2) in propHost.impliedLiterals)
        }
        for (i in reused.indices) {
            val base = 200_000 + i * 4
            val host = TrailWatchHost()
            host.assignLiteral(base xor 1)
            assertIs<ComponentResult.Consistent>(store.propagate(base, host, host.trail))
            assertEquals(listOf(base + 2), host.impliedLiterals)
        }
    }

    @Test
    fun `retiring colliding signature chains from the tail should preserve siblings and respect reclamation budgets`() {
        var lookupWork = 0L
        val store = FlatLearnedClauseStore(glueLbd = 0, charge = WorkMeter { lookupWork += it })
        val count = 300
        val clauses = collidingBinaryClauses(count)
        val ids = IntArray(count) { i -> store.add(clauses[i], lbd = 4) }

        // Confirm all clauses share a single bucket chain: oldest sits at the tail, newest at the head.
        lookupWork = 0L
        assertEquals(-1, store.add(clauses[0], lbd = 4))
        val tailLookupWork = lookupWork
        lookupWork = 0L
        assertEquals(-1, store.add(clauses[count - 1], lbd = 4))
        val headLookupWork = lookupWork
        assertTrue(tailLookupWork > headLookupWork + count / 2)

        // A budget smaller than LEARNED_RETIRE_WORK stops before retiring or unlinking the tail clause.
        assertFailsWith<ReclamationPreparation.Deferred> {
            store.retire(
                ids[0],
                ReclamationPreparation(LEARNED_RETIRE_WORK - 1L, 64L, { false }, {}),
            )
        }
        assertFalse(store.isRetired(ids[0]))
        assertEquals(-1, store.add(clauses[0], lbd = 4))

        val retiredIndices = (0 until count / 3).toSet() +
            (count / 2 until count / 2 + 50) + (count - 1 downTo count - 50)
        for (i in retiredIndices) {
            store.retire(ids[i], ReclamationPreparation(LEARNED_RETIRE_WORK, 64L, { false }, {}))
        }

        val distinctStore = FlatLearnedClauseStore(glueLbd = 0)
        repeat(retiredIndices.size) { i ->
            val id = distinctStore.add(intArrayOf(i * 4, i * 4 + 2), lbd = 4)
            distinctStore.retire(id, ReclamationPreparation(LEARNED_RETIRE_WORK, 64L, { false }, {}))
        }
        assertTrue(store.signatureUnlinkVisits > 0L)
        assertTrue(store.signatureUnlinkVisits <= distinctStore.signatureUnlinkVisits)

        assertEquals(count - retiredIndices.size, store.size)
        for (i in 0 until count) {
            if (i !in retiredIndices) {
                assertEquals(-1, store.add(clauses[i], lbd = 4))
            }
        }
        for (i in retiredIndices) {
            assertTrue(store.add(clauses[i], lbd = 4) >= 0)
        }
        assertEquals(count, store.size)
    }

    @Test
    fun `retiring colliding clauses during signature migration should keep both tables consistent`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val threshold = LEARNED_INITIAL_SIG_CAPACITY * 3 / 4
        val total = threshold + 60
        val clauses = collidingBinaryClauses(total)
        val ids = IntArray(total)

        // Insert up to the migration trigger plus a few entries so both migratingHead and sigHead hold colliding nodes.
        val initialPhase = threshold + 3
        for (i in 0 until initialPhase) {
            ids[i] = store.add(clauses[i], lbd = 4)
            assertTrue(ids[i] >= 0)
        }

        val live = BooleanArray(total) { it < initialPhase }
        val retireNow = intArrayOf(
            0, // tail of migratingHead chain
            threshold / 2, // middle of migratingHead chain
            threshold - 1, // head of migratingHead chain
            threshold, // tail of sigHead chain
            threshold + 1, // middle of sigHead chain
            threshold + 2, // head of sigHead chain
        )
        val budget = unboundedBudget()
        var retiredCount = 0
        for (idx in retireNow) {
            store.retire(ids[idx], budget)
            live[idx] = false
            retiredCount++
        }

        for (i in initialPhase until total) {
            ids[i] = store.add(clauses[i], lbd = 4)
            assertTrue(ids[i] >= 0)
            live[i] = true
            val retireOld = i - initialPhase + 1
            if (retireOld < threshold && live[retireOld] && i % 2 == 0) {
                store.retire(ids[retireOld], budget)
                live[retireOld] = false
                retiredCount++
            }
            if (i % 3 == 0 && live[i]) {
                store.retire(ids[i], budget)
                live[i] = false
                retiredCount++
            }
        }

        val expectedLive = live.count { it }
        assertEquals(expectedLive, store.size)
        for (i in 0 until total) {
            if (live[i]) {
                assertEquals(-1, store.add(clauses[i], lbd = 4))
            }
        }
        for (i in 0 until total) {
            if (!live[i]) {
                assertTrue(store.add(clauses[i], lbd = 4) >= 0)
            }
        }
        assertEquals(total, store.size)

        var totalRetired = retiredCount
        for (i in 0 until store.allocatedSlots) {
            if (!store.isRetired(i)) {
                store.retire(i, budget)
                totalRetired++
            }
        }
        val baselineStore = FlatLearnedClauseStore(glueLbd = 0)
        repeat(totalRetired) { i ->
            val id = baselineStore.add(intArrayOf(i * 4, i * 4 + 2), lbd = 4)
            baselineStore.retire(id, budget)
        }
        assertTrue(store.signatureUnlinkVisits > 0L)
        assertTrue(store.signatureUnlinkVisits <= baselineStore.signatureUnlinkVisits)

        store.clearAll()
        assertEquals(0, store.size)
        assertEquals(0, store.allocatedSlots)
        assertEquals(0, store.add(clauses[0], lbd = 4))
    }
}
