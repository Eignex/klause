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
    @Test
    fun `undo of a partial group transfer should let a fresh merge finish all three passes in slices`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val first = cc.addConstant()
        val last = cc.addConstant()
        repeat(192) { cc.markDistinctConstant(a, it) }
        cc.markDistinctConstant(first, 0)
        cc.markDistinctConstant(last, 191)
        val merge = Lit.make(0, true)
        assertTrue(cc.addEqualityLiteral(merge, a, b, reified = false))
        var remaining = 80L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(3))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(a, b))
        session.popTo(0)
        assertTrue(cc.areDisequal(a, first))
        assertFalse(cc.areDisequal(b, first))

        remaining = Long.MAX_VALUE
        val peers = IntArray(192) { cc.addConstant() }
        for (peer in peers) assertTrue(cc.addEqualityLiteral(Lit.make(1, true), a, peer))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), a, b))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, false))))
        remaining = 80L
        var result = session.push(SearchDecision.Bool(merge))
        repeat(16) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 80L
                result = session.propagate()
            }
        }
        assertIs<ComponentResult.Consistent>(result)
        assertTrue(cc.areDisequal(b, first))
        assertTrue(cc.areDisequal(b, last))
        assertTrue(cc.areDisequal(b, peers.last()))
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `a distinct group collision after a pause should explain the merge and restore earlier groups on undo`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        repeat(193) { cc.markDistinctConstant(a, it) }
        cc.markDistinctConstant(c, 0)
        cc.markDistinctConstant(b, 192)
        val merge = Lit.make(0, true)
        assertTrue(cc.addEqualityLiteral(merge, a, b, reified = false))
        var remaining = 80L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(a, b))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(8) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 80L
                result = session.propagate()
            }
        }
        val conflict = assertIs<ComponentResult.Conflict>(result)
        assertEquals(setOf(merge xor 1), assertNotNull(conflict.explanation?.literals).toSet())
        session.popTo(0)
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
        var remaining = Long.MAX_VALUE
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(separate)))

        remaining = 80L
        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(a, b))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(8) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 80L
                result = session.propagate()
            }
        }
        val conflict = assertIs<ComponentResult.Conflict>(result)
        assertEquals(setOf(separate xor 1, merge xor 1), assertNotNull(conflict.explanation?.literals).toSet())
    }

    @Test
    fun `undo during a disequality transfer should leave the survivor free of the copied prefix`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val separate = Lit.make(0, false)
        repeat(256) { assertTrue(cc.addEqualityLiteral(separate xor 1, a, cc.addConstant())) }
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), b, c, reified = false))
        var remaining = Long.MAX_VALUE
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(3))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(separate)))

        remaining = 40L
        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, d))
        remaining = 40L
        assertIs<ComponentResult.Indeterminate>(session.propagate())
        session.popTo(1)
        remaining = 40L
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
        assertTrue(cc.areDisequal(c, d))
    }

    @Test
    fun `missing disequality lookup should charge work and honor cancellation over a large disequality bucket`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val separate = Lit.make(0, false)
        repeat(4_096) {
            assertTrue(cc.addEqualityLiteral(separate xor 1, a, cc.addConstant()))
            assertTrue(cc.addEqualityLiteral(separate xor 1, b, cc.addConstant()))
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
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(separate)))

        charged = 0L
        polls = 0
        assertFalse(cc.areDisequal(a, b))
        val fullCharged = charged
        assertTrue(fullCharged > 0L)
        assertTrue(polls > 0)

        charged = 0L
        polls = 0
        cancel = true
        assertFalse(cc.areDisequal(a, b))
        assertTrue(charged > 0L)
        assertTrue(charged < fullCharged)
        assertTrue(polls > 0)
    }

    @Test
    fun `missing disequality lookup should charge work and honor cancellation over large distinct groups`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        repeat(4_096) { i ->
            cc.markDistinctConstant(a, i * 2)
            cc.markDistinctConstant(b, i * 2 + 1)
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
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())

        charged = 0L
        polls = 0
        assertFalse(cc.areDisequal(a, b))
        val fullCharged = charged
        assertTrue(fullCharged > 0L)
        assertTrue(polls > 0)

        charged = 0L
        polls = 0
        cancel = true
        assertFalse(cc.areDisequal(a, b))
        assertTrue(charged > 0L)
        assertTrue(charged < fullCharged)
        assertTrue(polls > 0)
    }

    @Test
    fun `multiple conflicting disequalities on one merge should report the first active disequality in order`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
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
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBC)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(padDiseq)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(secondDiseq)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(firstDiseq)))

        val firstConflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(mergeAB)))
        assertEquals(
            setOf(secondDiseq xor 1, mergeAB xor 1, mergeBC xor 1),
            assertNotNull(firstConflict.explanation?.literals).toSet(),
        )

        session.popTo(2)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(firstDiseq)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(secondDiseq)))
        val secondConflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(mergeAB)))
        assertEquals(
            setOf(firstDiseq xor 1, mergeAB xor 1),
            assertNotNull(secondConflict.explanation?.literals).toSet(),
        )
    }

    @Test
    fun `merging into an empty disequality survivor across levels should preserve late disequalities on partial and full undo`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        repeat(2) { assertTrue(cc.addUnconditionalEquality(c, cc.addConstant())) }
        val x = cc.addConstant()
        val y = cc.addConstant()
        val z = cc.addConstant()
        val w = cc.addConstant()
        val u = cc.addConstant()
        val rootSep = Lit.make(0, false)
        val levelOneSep = Lit.make(1, false)
        val levelTwoSep = Lit.make(2, false)
        val levelOneExtraSep = Lit.make(3, false)
        val mergeAB = Lit.make(4, true)
        val mergeBC = Lit.make(5, true)
        assertTrue(cc.addEqualityLiteral(rootSep xor 1, a, x))
        assertTrue(cc.addEqualityLiteral(rootSep xor 1, a, y))
        assertTrue(cc.addEqualityLiteral(levelOneSep xor 1, b, z))
        assertTrue(cc.addEqualityLiteral(levelTwoSep xor 1, c, w))
        assertTrue(cc.addEqualityLiteral(levelOneExtraSep xor 1, b, u))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeBC, b, c, reified = false))
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(6))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.publish(rootSep))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeAB)))
        assertIs<ComponentResult.Consistent>(session.publish(levelOneSep))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBC)))
        assertIs<ComponentResult.Consistent>(session.publish(levelTwoSep))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertTrue(cc.areDisequal(c, x))
        assertTrue(cc.areDisequal(c, y))
        assertTrue(cc.areDisequal(c, z))
        assertTrue(cc.areDisequal(c, w))

        session.popTo(1)
        assertTrue(cc.areDisequal(b, x))
        assertTrue(cc.areDisequal(b, z))
        assertFalse(cc.areDisequal(b, w))
        assertFalse(cc.areDisequal(c, x))
        assertFalse(cc.areDisequal(c, z))
        assertIs<ComponentResult.Consistent>(session.publish(levelOneExtraSep))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertTrue(cc.areDisequal(b, u))

        session.popTo(0)
        assertTrue(cc.areDisequal(a, x))
        assertTrue(cc.areDisequal(a, y))
        assertFalse(cc.areDisequal(a, z))
        assertFalse(cc.areDisequal(a, u))
        assertFalse(cc.areDisequal(b, x))
        assertFalse(cc.areDisequal(c, x))
    }

    @Test
    fun `late disequality during a paused watch pass after empty survivor merge should survive resume and undo`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val peer = cc.addConstant()
        val latePeer = cc.addConstant()
        val separate = Lit.make(0, false)
        val mergeAB = Lit.make(1, true)
        val watchCount = 192
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, peer))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        repeat(watchCount) { i ->
            assertTrue(cc.addEqualityLiteral(Lit.make(i + 2, true), a, cc.addConstant()))
        }
        var remaining = Long.MAX_VALUE
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(watchCount + 2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(separate)))

        remaining = 80L
        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(mergeAB)))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, latePeer))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(16) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 80L
                result = session.propagate()
            }
        }
        assertIs<ComponentResult.Consistent>(result)
        assertTrue(cc.areDisequal(b, peer))
        assertTrue(cc.areDisequal(b, latePeer))

        session.popTo(1)
        remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertTrue(cc.areDisequal(a, peer))
        assertFalse(cc.areDisequal(a, latePeer))
        assertFalse(cc.areDisequal(b, peer))
        assertTrue(cc.areDisequal(b, latePeer))
    }

    @Test
    fun `interrupted non-empty disequality transfer with late registrations should complete and unwind cleanly`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val basePeerB = cc.addConstant()
        val endPeerA = cc.addConstant()
        val latePeerA = cc.addConstant()
        val latePeerB = cc.addConstant()
        val separate = Lit.make(0, false)
        val mergeAB = Lit.make(1, true)
        val padPeers = IntArray(192) { cc.addConstant() }
        for (peer in padPeers) assertTrue(cc.addEqualityLiteral(separate xor 1, a, peer))
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, endPeerA))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, basePeerB))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        var remaining = Long.MAX_VALUE
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(separate)))

        remaining = 80L
        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(mergeAB)))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, latePeerB))
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, latePeerA))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(16) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 80L
                result = session.propagate()
            }
        }
        assertIs<ComponentResult.Consistent>(result)
        assertTrue(cc.areDisequal(b, basePeerB))
        assertTrue(cc.areDisequal(b, padPeers.first()))
        assertTrue(cc.areDisequal(b, endPeerA))
        assertTrue(cc.areDisequal(b, latePeerB))
        assertTrue(cc.areDisequal(b, latePeerA))

        session.popTo(1)
        remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertTrue(cc.areDisequal(b, basePeerB))
        assertFalse(cc.areDisequal(b, padPeers.first()))
        assertFalse(cc.areDisequal(b, endPeerA))
        assertTrue(cc.areDisequal(b, latePeerB))
        assertFalse(cc.areDisequal(b, latePeerA))
        assertTrue(cc.areDisequal(a, endPeerA))
        assertTrue(cc.areDisequal(a, latePeerA))
    }

    @Test
    fun `conflict in a later chunk of a non-paused disequality transfer should unwind earlier chunks cleanly`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val basePeerB = cc.addConstant()
        val separate = Lit.make(0, false)
        val mergeAB = Lit.make(1, true)
        val padPeers = IntArray(192) { cc.addConstant() }
        for (peer in padPeers) assertTrue(cc.addEqualityLiteral(separate xor 1, a, peer))
        assertTrue(cc.addEqualityLiteral(separate xor 1, a, b))
        assertTrue(cc.addEqualityLiteral(separate xor 1, b, basePeerB))
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(separate)))

        val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(mergeAB)))
        assertEquals(setOf(separate xor 1, mergeAB xor 1), assertNotNull(conflict.explanation?.literals).toSet())

        session.popTo(1)
        assertTrue(cc.areDisequal(b, basePeerB))
        assertFalse(cc.areDisequal(b, padPeers.first()))
        assertFalse(cc.areDisequal(b, padPeers.last()))
        assertTrue(cc.areDisequal(a, padPeers.first()))
        assertTrue(cc.areDisequal(a, padPeers.last()))
    }
}
