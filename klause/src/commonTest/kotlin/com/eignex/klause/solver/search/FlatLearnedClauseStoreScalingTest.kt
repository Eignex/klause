package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatLearnedClauseStoreScalingTest {
    private class TrailWatchHost(
        val trail: SearchTrail = SearchTrail(),
    ) : ClauseWatchHost {
        val impliedLiterals = ArrayList<Int>()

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

        override fun conflicted(clause: Int): ComponentResult =
            ComponentResult.Conflict(SearchExplanation(intArrayOf(clause)))
    }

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

    private fun unboundedBudget() = SharedReclamationBudget(
        allowance = Long.MAX_VALUE,
        scratchAllowance = Long.MAX_VALUE,
        cancelled = { false },
        charge = {},
    )

    private fun stepReclamation(store: FlatLearnedClauseStore, allowance: Long) {
        val budget = SharedReclamationBudget(allowance, Long.MAX_VALUE, { false }, {})
        try {
            store.advanceReclamation(budget) {}
        } catch (_: SharedReclamationBudget.Stopped) {
            // Bounded window paused mid-reclamation.
        }
    }

    @Test
    fun `clause capacity growth should charge work and stop before reserving an id on short grants`() {
        var remaining = Long.MAX_VALUE
        var charged = 0L
        val store = FlatLearnedClauseStore(0, WorkMeter { units ->
            charged += units
            remaining -= units
            if (remaining < 0L) throw SharedReclamationBudget.Stopped()
        })

        // Fill initial page-0 capacity and verify doubling page 0 stops cleanly before publishing id.
        repeat(LEARNED_INITIAL_CLAUSE_CAPACITY) { i ->
            assertEquals(i, store.add(intArrayOf(i * 2), lbd = 1))
        }
        val firstGrowthClause = intArrayOf(LEARNED_INITIAL_CLAUSE_CAPACITY * 2)
        remaining = 32L
        assertFailsWith<SharedReclamationBudget.Stopped> { store.add(firstGrowthClause, lbd = 1) }
        assertEquals(LEARNED_INITIAL_CLAUSE_CAPACITY, store.size)
        assertEquals(LEARNED_INITIAL_CLAUSE_CAPACITY, store.allocatedSlots)

        remaining = Long.MAX_VALUE
        charged = 0L
        assertEquals(LEARNED_INITIAL_CLAUSE_CAPACITY, store.add(firstGrowthClause, lbd = 1))
        val growthWork = charged

        charged = 0L
        val steadyId = LEARNED_INITIAL_CLAUSE_CAPACITY + 1
        assertEquals(steadyId, store.add(intArrayOf(steadyId * 2), lbd = 1))
        val steadyWork = charged
        assertTrue(growthWork > steadyWork)

        // Fill the rest of page 0 and verify allocating page 1 stops cleanly before publishing id.
        for (i in LEARNED_INITIAL_CLAUSE_CAPACITY + 2 until LEARNED_CLAUSE_PAGE_SIZE) {
            assertEquals(i, store.add(intArrayOf(i * 2), lbd = 1))
        }
        assertEquals(LEARNED_CLAUSE_PAGE_SIZE, store.allocatedSlots)

        val pageOneClause = intArrayOf(LEARNED_CLAUSE_PAGE_SIZE * 2, LEARNED_CLAUSE_PAGE_SIZE * 2 + 2)
        remaining = 256L
        assertFailsWith<SharedReclamationBudget.Stopped> { store.add(pageOneClause, lbd = 3) }
        assertEquals(LEARNED_CLAUSE_PAGE_SIZE, store.size)
        assertEquals(LEARNED_CLAUSE_PAGE_SIZE, store.allocatedSlots)

        remaining = Long.MAX_VALUE
        assertEquals(-1, store.add(intArrayOf(0), lbd = 1))
        assertEquals(LEARNED_CLAUSE_PAGE_SIZE, store.add(pageOneClause, lbd = 3))
        assertEquals(LEARNED_CLAUSE_PAGE_SIZE + 1, store.size)
        assertEquals(LEARNED_CLAUSE_PAGE_SIZE + 1, store.allocatedSlots)
        assertEquals(pageOneClause.toList(), store.copyExplanation(LEARNED_CLAUSE_PAGE_SIZE).literals.toList())
    }

    @Test
    fun `multi page clause storage should bound boundary growth work and preserve metadata across pages`() {
        var charged = 0L
        val store = FlatLearnedClauseStore(glueLbd = 2, charge = WorkMeter { charged += it })
        val setupHost = TrailWatchHost()
        val total = 3 * LEARNED_CLAUSE_PAGE_SIZE + 64
        var pageOneBoundaryWork = 0L
        var steadyWork = 0L
        var pageThreeBoundaryWork = 0L

        for (i in 0 until total) {
            val lits = intArrayOf(0, (i + 2) * 2)
            val lbd = if (i % 7 == 0) 2 else 5
            charged = 0L
            val id = if (i % 11 == 0) {
                store.decodeClauseId(store.addPermanent(lits, lbd))
            } else {
                store.add(lits, lbd)
            }
            assertEquals(i, id)
            if (i == LEARNED_CLAUSE_PAGE_SIZE) pageOneBoundaryWork = charged
            if (i == LEARNED_CLAUSE_PAGE_SIZE + 1) steadyWork = charged
            if (i == 3 * LEARNED_CLAUSE_PAGE_SIZE) pageThreeBoundaryWork = charged
        }

        assertTrue(pageOneBoundaryWork > steadyWork)
        assertTrue(pageThreeBoundaryWork > steadyWork)
        assertTrue(pageThreeBoundaryWork <= pageOneBoundaryWork * 2L)

        // Check metadata and deduplication across all four pages (include permanent and reducible ids on every page).
        val sampleIds = intArrayOf(
            0,
            LEARNED_CLAUSE_PAGE_SIZE - 1,
            LEARNED_CLAUSE_PAGE_SIZE,
            LEARNED_CLAUSE_PAGE_SIZE + 7,
            2 * LEARNED_CLAUSE_PAGE_SIZE + 3,
            3 * LEARNED_CLAUSE_PAGE_SIZE + 10,
            3 * LEARNED_CLAUSE_PAGE_SIZE + 63,
        )
        for (id in sampleIds) {
            val expectedLits = intArrayOf(0, (id + 2) * 2)
            assertEquals(2, store.lengthOf(id))
            assertEquals(if (id % 7 == 0) 2 else 5, store.lbdOf(id))
            assertEquals(id % 11 == 0, store.isPermanent(id))
            assertEquals(expectedLits.toList(), store.copyExplanation(id).literals.toList())
            assertEquals(-1, store.add(expectedLits, lbd = 5))
            assertIs<ComponentResult.Consistent>(store.attach(id, setupHost))
        }

        // Retire reducible clauses across all pages, reclaim, and verify cross-page id reuse.
        var retired = 0
        store.reduceToCap(cap = 128, budget = unboundedBudget(), onReductionStarted = {}) { retired++ }
        assertTrue(retired > 2 * LEARNED_CLAUSE_PAGE_SIZE)
        val survivingSamples = sampleIds.filter { !store.isRetired(it) }
        assertTrue(survivingSamples.size >= 4)
        assertTrue(store.shouldReclaim())
        var rounds = 0
        while (store.reclaimActive || (store.shouldReclaim() && rounds < 2_000)) {
            stepReclamation(store, allowance = 256L)
            rounds++
        }
        assertFalse(store.reclaimActive)

        val slotsBeforeReuse = store.allocatedSlots
        val reused = IntArray(64) { i ->
            val base = 200_000 + i * 4
            store.add(intArrayOf(base, base + 2), lbd = 4).also {
                assertTrue(it >= 0)
                assertIs<ComponentResult.Consistent>(store.attach(it, setupHost))
            }
        }
        assertEquals(slotsBeforeReuse, store.allocatedSlots)

        // Verify live attached watches spanning pages still propagate soundly.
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
        assertFailsWith<SharedReclamationBudget.Stopped> {
            store.retire(
                ids[0],
                SharedReclamationBudget(LEARNED_RETIRE_WORK - 1L, 64L, { false }, {}),
            )
        }
        assertFalse(store.isRetired(ids[0]))
        assertEquals(-1, store.add(clauses[0], lbd = 4))

        // Retire tail, middle, and head entries each within a bounded per-clause budget.
        val retiredIndices = HashSet<Int>()
        for (i in 0 until count / 3) {
            store.retire(ids[i], SharedReclamationBudget(LEARNED_RETIRE_WORK, 64L, { false }, {}))
            retiredIndices.add(i)
        }
        for (i in count / 2 until count / 2 + 50) {
            store.retire(ids[i], SharedReclamationBudget(LEARNED_RETIRE_WORK, 64L, { false }, {}))
            retiredIndices.add(i)
        }
        for (i in count - 1 downTo count - 50) {
            store.retire(ids[i], SharedReclamationBudget(LEARNED_RETIRE_WORK, 64L, { false }, {}))
            retiredIndices.add(i)
        }

        // Compare unlink visits against retiring the same number of single-entry buckets.
        val distinctStore = FlatLearnedClauseStore(glueLbd = 0)
        repeat(retiredIndices.size) { i ->
            val id = distinctStore.add(intArrayOf(i * 4, i * 4 + 2), lbd = 4)
            distinctStore.retire(id, SharedReclamationBudget(LEARNED_RETIRE_WORK, 64L, { false }, {}))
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

        // Retire head, middle, and tail from both tables while migration is actively in progress.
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

        // Interleave insertions (advancing migration) with retirements across remaining colliding clauses.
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

        // Retire everything and verify unlink traversal stays constant-time even across migrating tables.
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
