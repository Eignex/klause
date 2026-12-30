package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class FlatLearnedClauseStorePermanentTest {

    private class TrailHost(val trail: SearchTrail = SearchTrail()) : ClauseWatchHost {
        override fun truth(literal: Int): Boolean? = trail.truth(literal)
        override fun levelOf(literal: Int): Int = trail.levelOf(literal)
        override fun implied(clauseId: Int, literal: Int): ComponentResult = ComponentResult.Consistent
        override fun conflicted(clauseId: Int): ComponentResult =
            ComponentResult.Conflict(SearchExplanation(IntArray(0)))

        fun assignLiteral(literal: Int) {
            trail.assignBool(literal ushr 1, if ((literal and 1) == 0) 1 else 0, source = null, atoms = null)
        }
    }

    @Test
    fun `permanent witness scan should skip surviving blocks after backtracking and recheck retracted ones`() {
        var scanWork = 0L
        val store = FlatLearnedClauseStore(glueLbd = 0, charge = WorkMeter { scanWork += it })
        val setup = TrailHost()
        val blockSize = 1 shl PERMANENT_WITNESS_BLOCK_SHIFT
        val total = blockSize * 3
        val lits = Array(total) { i ->
            intArrayOf((i * 3) * 2, (i * 3 + 1) * 2, (i * 3 + 2) * 2)
        }
        for (clause in lits) {
            val id = store.decodeClauseId(store.addPermanent(clause, lbd = 0))
            store.attach(id, setup)
        }

        val host = TrailHost()
        val trail = host.trail
        // Level 1 satisfies all clauses in blocks 0..2 except clause 0 (level 2) and the last clause (level 3).
        trail.enter(SearchDecision.Bool(lits[1][0]))
        for (i in 1 until total - 1) host.assignLiteral(lits[i][0])
        trail.enter(SearchDecision.Bool(lits[0][0]))
        host.assignLiteral(lits[0][0])
        trail.enter(SearchDecision.Bool(lits[total - 1][0]))
        host.assignLiteral(lits[total - 1][0])

        assertEquals(FlatLearnedClauseStore.PERMANENT_SCAN_NONE, store.unassignedPermanentLiteral(trail))

        // Retract to level 1: clause 0 (block 0) and the last clause (block 2) lose their witnesses,
        // while block 1's witnesses at level 1 survive intact and should be skipped as a block.
        trail.retractTo(1, listener = null)
        store.onRetraction(1)

        assertEquals(lits[0][0], store.unassignedPermanentLiteral(trail))
        trail.enter(SearchDecision.Bool(lits[0][1]))
        host.assignLiteral(lits[0][1])

        scanWork = 0L
        val next = store.unassignedPermanentLiteral(trail)
        assertEquals(lits[total - 1][0], next)
        assertTrue(scanWork < (blockSize * 2).toLong())

        host.assignLiteral(lits[total - 1][1])
        assertEquals(FlatLearnedClauseStore.PERMANENT_SCAN_NONE, store.unassignedPermanentLiteral(trail))

        // Retracting below level 1 and re-entering level 1 must invalidate block 1's old trail stamp.
        trail.retractTo(0, listener = null)
        store.onRetraction(0)
        trail.enter(SearchDecision.Bool(lits[0][0]))
        for (i in 0 until blockSize) host.assignLiteral(lits[i][0])
        for (i in blockSize + 1 until total) host.assignLiteral(lits[i][0])

        assertEquals(lits[blockSize][0], store.unassignedPermanentLiteral(trail))
    }

    @Test
    fun `permanent witness scan should invalidate block stamps when root drops swap clauses`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val setup = TrailHost()
        val blockSize = 1 shl PERMANENT_WITNESS_BLOCK_SHIFT
        val total = blockSize * 2
        val lits = Array(total) { i ->
            intArrayOf((i * 2) * 2, (i * 2 + 1) * 2)
        }
        for (clause in lits) {
            val id = store.decodeClauseId(store.addPermanent(clause, lbd = 0))
            store.attach(id, setup)
        }

        val host = TrailHost()
        val trail = host.trail
        trail.enter(SearchDecision.Bool(lits[0][0]))
        for (i in 0 until total) host.assignLiteral(lits[i][0])
        assertEquals(FlatLearnedClauseStore.PERMANENT_SCAN_NONE, store.unassignedPermanentLiteral(trail))

        trail.retractTo(0, listener = null)
        store.onRetraction(0)
        // Satisfy clause 5 at root (causing swap-remove with the last clause) while leaving the last clause open.
        host.assignLiteral(lits[5][0])
        trail.enter(SearchDecision.Bool(lits[0][0]))
        for (i in 0 until total - 1) {
            if (i != 5) host.assignLiteral(lits[i][0])
        }

        assertEquals(lits[total - 1][0], store.unassignedPermanentLiteral(trail))
    }
}
