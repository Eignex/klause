package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatLearnedClauseStoreRecheckTest {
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
