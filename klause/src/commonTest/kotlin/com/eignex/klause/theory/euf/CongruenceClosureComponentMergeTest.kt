package com.eignex.klause.theory.euf

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CongruenceClosureComponentMergeTest {
    private class BudgetedHarness(
        val cc: CongruenceClosureComponent,
        bools: Int,
        initialBudget: Long = Long.MAX_VALUE,
    ) {
        var remaining = initialBudget
        val session = SearchSession(
            listOf(cc),
            cancellation = ExecutionControl(
                cancellationPredicate = { remaining <= 0 },
                accounting = WorkMeter { remaining -= it },
            ),
            atoms = SearchAtomRegistry(bools),
        )

        fun drainSlices(slice: Long = 80L, maxSlices: Int = 16, first: ComponentResult = ComponentResult.Indeterminate):
            ComponentResult {
            var result = first
            repeat(maxSlices) {
                if (result is ComponentResult.Indeterminate) {
                    remaining = slice
                    result = session.propagate()
                }
            }
            return result
        }
    }

    private fun SearchSession.pushOk(lit: Int) = assertIs<ComponentResult.Consistent>(push(SearchDecision.Bool(lit)))

    private fun SearchSession.publishAndPropagate(lit: Int) {
        assertIs<ComponentResult.Consistent>(publish(lit))
        assertIs<ComponentResult.Consistent>(propagate())
    }

    @Test
    fun `undo of a partial group transfer should let a fresh merge finish all three passes in slices`() {
        val cc = CongruenceClosureComponent()
        val (a, b, first, last) = IntArray(4) { cc.addConstant() }
        repeat(192) { cc.markDistinctConstant(a, it) }
        cc.markDistinctConstant(first, 0)
        cc.markDistinctConstant(last, 191)
        val merge = Lit.make(0, true)
        assertTrue(cc.addEqualityLiteral(merge, a, b, reified = false))
        val h = BudgetedHarness(cc, 3, initialBudget = 80L)
        assertIs<ComponentResult.Consistent>(h.session.initialize())

        assertIs<ComponentResult.Indeterminate>(h.session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(a, b))
        h.session.popTo(0)
        assertTrue(cc.areDisequal(a, first))
        assertFalse(cc.areDisequal(b, first))

        h.remaining = Long.MAX_VALUE
        val peers = IntArray(192) { cc.addConstant() }
        for (peer in peers) assertTrue(cc.addEqualityLiteral(Lit.make(1, true), a, peer))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), a, b))
        h.session.pushOk(Lit.make(1, false))
        h.remaining = 80L
        assertIs<ComponentResult.Consistent>(h.drainSlices(first = h.session.push(SearchDecision.Bool(merge))))
        assertTrue(cc.areDisequal(b, first) && cc.areDisequal(b, last) && cc.areDisequal(b, peers.last()))
        assertEquals(true, h.session.boolValue(2))
    }

    @Test
    fun `a distinct group collision after a pause should explain the merge and restore earlier groups on undo`() {
        val cc = CongruenceClosureComponent()
        val (a, b, c) = IntArray(3) { cc.addConstant() }
        repeat(193) { cc.markDistinctConstant(a, it) }
        cc.markDistinctConstant(c, 0)
        cc.markDistinctConstant(b, 192)
        val merge = Lit.make(0, true)
        assertTrue(cc.addEqualityLiteral(merge, a, b, reified = false))
        val h = BudgetedHarness(cc, 1, initialBudget = 80L)
        assertIs<ComponentResult.Consistent>(h.session.initialize())

        assertIs<ComponentResult.Indeterminate>(h.session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(a, b))
        val conflict = assertIs<ComponentResult.Conflict>(h.drainSlices(maxSlices = 8))
        assertEquals(setOf(merge xor 1), assertNotNull(conflict.explanation?.literals).toSet())
        h.session.popTo(0)
        assertTrue(cc.areDisequal(a, c))
        assertFalse(cc.areDisequal(b, c))
    }

    @Test
    fun `an active disequality at the end of a paused transfer should explain both premises`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val separate = Lit.make(0, false)
        val merge = Lit.make(1, true)
        repeat(192) { assertTrue(cc.addEqualityLiteral(separate xor 1, a, cc.addConstant())) }
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, b))
        assertTrue(cc.addEqualityLiteral(merge, a, b, reified = false))
        val h = BudgetedHarness(cc, 2)
        assertIs<ComponentResult.Consistent>(h.session.initialize())
        h.session.pushOk(separate)

        h.remaining = 80L
        assertIs<ComponentResult.Indeterminate>(h.session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(a, b))
        val conflict = assertIs<ComponentResult.Conflict>(h.drainSlices(maxSlices = 8))
        assertEquals(setOf(separate xor 1, merge xor 1), assertNotNull(conflict.explanation?.literals).toSet())
    }

    @Test
    fun `undo during a disequality transfer should leave the survivor free of the copied prefix`() {
        val cc = CongruenceClosureComponent()
        val (a, b, c, d) = IntArray(4) { cc.addConstant() }
        val separate = Lit.make(0, false)
        repeat(256) { assertTrue(cc.addEqualityLiteral(separate xor 1, a, cc.addConstant())) }
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), b, c, reified = false))
        val h = BudgetedHarness(cc, 3)
        assertIs<ComponentResult.Consistent>(h.session.initialize())
        h.session.pushOk(separate)

        h.remaining = 40L
        assertIs<ComponentResult.Indeterminate>(h.session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, d))
        h.remaining = 40L
        assertIs<ComponentResult.Indeterminate>(h.session.propagate())
        h.session.popTo(1)
        h.remaining = 40L
        h.session.pushOk(Lit.make(2, true))
        assertTrue(cc.areDisequal(c, d))
    }

    @Test
    fun `missing disequality lookup should charge work and honor cancellation for buckets and distinct groups`() {
        for (distinctGroups in listOf(false, true)) {
            val cc = CongruenceClosureComponent()
            val a = cc.addConstant()
            val b = cc.addConstant()
            val separate = Lit.make(0, false)
            repeat(4_096) { i ->
                if (distinctGroups) {
                    cc.markDistinctConstant(a, i * 2)
                    cc.markDistinctConstant(b, i * 2 + 1)
                } else {
                    assertTrue(cc.addEqualityLiteral(separate xor 1, a, cc.addConstant()))
                    assertTrue(cc.addEqualityLiteral(separate xor 1, b, cc.addConstant()))
                }
            }
            var charged = 0L
            var polls = 0
            var cancel = false
            val control = ExecutionControl(
                cancellationPredicate = {
                    polls++
                    cancel
                },
                accounting = WorkMeter { charged += it },
            )
            val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            if (!distinctGroups) session.pushOk(separate)

            charged = 0L
            polls = 0
            assertFalse(cc.areDisequal(a, b))
            val fullCharged = charged
            assertTrue(fullCharged > 0L && polls > 0)

            charged = 0L
            polls = 0
            cancel = true
            assertFalse(cc.areDisequal(a, b))
            assertTrue(charged in 1L until fullCharged && polls > 0)
        }
    }

    @Test
    fun `multiple conflicting disequalities on one merge should report the first active disequality in order`() {
        val cc = CongruenceClosureComponent()
        val (a, b, c) = IntArray(3) { cc.addConstant() }
        val firstDiseq = Lit.make(0, false)
        val secondDiseq = Lit.make(1, false)
        val padDiseq = Lit.make(2, false)
        val mergeBC = Lit.make(3, true)
        val mergeAB = Lit.make(4, true)
        repeat(96) { assertTrue(cc.addEqualityLiteral(padDiseq xor 1, a, cc.addConstant())) }
        assertTrue(cc.addEqualityLiteral(firstDiseq xor 1, a, b))
        assertTrue(cc.addEqualityLiteral(secondDiseq xor 1, a, c))
        assertTrue(cc.addEqualityLiteral(mergeBC, b, c, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(5))
        assertIs<ComponentResult.Consistent>(session.initialize())
        session.pushOk(mergeBC)
        session.pushOk(padDiseq)
        session.pushOk(secondDiseq)
        session.pushOk(firstDiseq)

        val firstConflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(mergeAB)))
        assertEquals(
            setOf(secondDiseq xor 1, mergeAB xor 1, mergeBC xor 1),
            assertNotNull(firstConflict.explanation?.literals).toSet(),
        )

        session.popTo(2)
        session.pushOk(firstDiseq)
        session.pushOk(secondDiseq)
        val secondConflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(mergeAB)))
        assertEquals(
            setOf(firstDiseq xor 1, mergeAB xor 1),
            assertNotNull(secondConflict.explanation?.literals).toSet(),
        )
    }

    @Test
    fun `empty survivor merges across levels should preserve late disequalities on partial and full undo`() {
        val cc = CongruenceClosureComponent()
        val (a, b, c, x, y) = IntArray(5) { cc.addConstant() }
        val (z, w, u) = IntArray(3) { cc.addConstant() }
        repeat(2) { assertTrue(cc.addUnconditionalEquality(c, cc.addConstant())) }
        val rootSep = Lit.make(0, false)
        val l1Sep = Lit.make(1, false)
        val l2Sep = Lit.make(2, false)
        val l1ExtraSep = Lit.make(3, false)
        val mergeAB = Lit.make(4, true)
        val mergeBC = Lit.make(5, true)
        assertTrue(cc.addEqualityLiteral(rootSep xor 1, a, x) && cc.addEqualityLiteral(rootSep xor 1, a, y))
        assertTrue(cc.addEqualityLiteral(l1Sep xor 1, b, z) && cc.addEqualityLiteral(l2Sep xor 1, c, w))
        assertTrue(cc.addEqualityLiteral(l1ExtraSep xor 1, b, u))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeBC, b, c, reified = false))
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(6))
        assertIs<ComponentResult.Consistent>(session.initialize())
        session.publishAndPropagate(rootSep)

        session.pushOk(mergeAB)
        session.publishAndPropagate(l1Sep)
        session.pushOk(mergeBC)
        session.publishAndPropagate(l2Sep)
        for (peer in intArrayOf(x, y, z, w)) assertTrue(cc.areDisequal(c, peer))

        session.popTo(1)
        assertTrue(cc.areDisequal(b, x) && cc.areDisequal(b, z))
        assertFalse(cc.areDisequal(b, w) || cc.areDisequal(c, x) || cc.areDisequal(c, z))
        session.publishAndPropagate(l1ExtraSep)
        assertTrue(cc.areDisequal(b, u))

        session.popTo(0)
        assertTrue(cc.areDisequal(a, x) && cc.areDisequal(a, y))
        assertFalse(cc.areDisequal(a, z) || cc.areDisequal(a, u) || cc.areDisequal(b, x) || cc.areDisequal(c, x))
    }

    @Test
    fun `late disequality during a paused watch pass after empty survivor merge should survive resume and undo`() {
        val cc = CongruenceClosureComponent()
        val (a, b, peer, latePeer) = IntArray(4) { cc.addConstant() }
        val separate = Lit.make(0, false)
        val mergeAB = Lit.make(1, true)
        val watchCount = 192
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, peer))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        repeat(watchCount) { i -> assertTrue(cc.addEqualityLiteral(Lit.make(i + 2, true), a, cc.addConstant())) }
        val h = BudgetedHarness(cc, watchCount + 2)
        assertIs<ComponentResult.Consistent>(h.session.initialize())
        h.session.pushOk(separate)

        h.remaining = 80L
        assertIs<ComponentResult.Indeterminate>(h.session.push(SearchDecision.Bool(mergeAB)))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, latePeer))
        assertIs<ComponentResult.Consistent>(h.drainSlices())
        assertTrue(cc.areDisequal(b, peer) && cc.areDisequal(b, latePeer))

        h.session.popTo(1)
        h.remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(h.session.propagate())
        assertTrue(cc.areDisequal(a, peer) && cc.areDisequal(b, latePeer))
        assertFalse(cc.areDisequal(a, latePeer) || cc.areDisequal(b, peer))
    }

    @Test
    fun `interrupted non-empty disequality transfer with late registrations should complete and unwind cleanly`() {
        val cc = CongruenceClosureComponent()
        val (a, b, basePeerB, endPeerA, latePeerA) = IntArray(5) { cc.addConstant() }
        val latePeerB = cc.addConstant()
        val separate = Lit.make(0, false)
        val mergeAB = Lit.make(1, true)
        val padPeers = IntArray(192) { cc.addConstant() }
        for (peer in padPeers) assertTrue(cc.addEqualityLiteral(separate xor 1, a, peer))
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, endPeerA))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, basePeerB))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        val h = BudgetedHarness(cc, 2)
        assertIs<ComponentResult.Consistent>(h.session.initialize())
        h.session.pushOk(separate)

        h.remaining = 80L
        assertIs<ComponentResult.Indeterminate>(h.session.push(SearchDecision.Bool(mergeAB)))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, latePeerB))
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, latePeerA))
        assertIs<ComponentResult.Consistent>(h.drainSlices())
        for (peer in intArrayOf(basePeerB, padPeers.first(), endPeerA, latePeerB, latePeerA)) {
            assertTrue(cc.areDisequal(b, peer))
        }

        h.session.popTo(1)
        h.remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(h.session.propagate())
        assertTrue(cc.areDisequal(b, basePeerB) && cc.areDisequal(b, latePeerB))
        assertTrue(cc.areDisequal(a, endPeerA) && cc.areDisequal(a, latePeerA))
        assertFalse(cc.areDisequal(b, padPeers.first()) || cc.areDisequal(b, endPeerA) || cc.areDisequal(b, latePeerA))
    }

    @Test
    fun `conflict in a later chunk of a non-paused disequality transfer should unwind earlier chunks cleanly`() {
        val cc = CongruenceClosureComponent()
        val (a, b, basePeerB) = IntArray(3) { cc.addConstant() }
        val separate = Lit.make(0, false)
        val mergeAB = Lit.make(1, true)
        val padPeers = IntArray(192) { cc.addConstant() }
        for (peer in padPeers) assertTrue(cc.addEqualityLiteral(separate xor 1, a, peer))
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, basePeerB))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        session.pushOk(separate)

        val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(mergeAB)))
        assertEquals(setOf(separate xor 1, mergeAB xor 1), assertNotNull(conflict.explanation?.literals).toSet())

        session.popTo(1)
        assertTrue(cc.areDisequal(b, basePeerB) && cc.areDisequal(a, padPeers.first()))
        assertTrue(cc.areDisequal(a, padPeers.last()))
        assertFalse(cc.areDisequal(b, padPeers.first()) || cc.areDisequal(b, padPeers.last()))
    }
}
