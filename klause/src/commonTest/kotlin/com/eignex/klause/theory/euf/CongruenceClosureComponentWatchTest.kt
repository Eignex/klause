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
import kotlin.test.assertTrue

class CongruenceClosureComponentWatchTest {
    @Test
    fun `small work slices should finish a watch transfer before the next queued merge`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val count = 512
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        repeat(count) { i ->
            assertTrue(cc.addEqualityLiteral(Lit.make(i + 1, true), a, cc.addConstant()))
        }
        assertTrue(cc.addEqualityLiteral(Lit.make(count + 1, true), a, d))
        assertTrue(cc.addUnconditionalEquality(a, b))
        assertTrue(cc.addUnconditionalEquality(c, d))
        assertTrue(cc.addUnconditionalEquality(b, d))
        var remaining = 100L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(count + 2))

        assertIs<ComponentResult.Indeterminate>(session.initialize())
        assertTrue(cc.areEqual(a, b))
        assertFalse(cc.areEqual(c, d))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(32) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 100L
                result = session.propagate()
            }
        }
        assertIs<ComponentResult.Consistent>(result)
        assertEquals(true, session.boolValue(0))
        assertEquals(true, session.boolValue(count + 1))
    }

    @Test
    fun `retracting a cancelled watch transfer should discard the copied prefix and restart the next merge`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val count = 512
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), b, c, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), a, c, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(3, true), a, c))
        repeat(count) { i ->
            assertTrue(cc.addEqualityLiteral(Lit.make(i + 4, true), a, cc.addConstant()))
        }
        var polls = 0
        var remaining = Long.MAX_VALUE
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 || (cc.areEqual(a, b) && ++polls >= 3) },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(count + 4))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        session.popTo(0)
        remaining = 100L
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertFalse(cc.areEqual(a, c))
        session.popTo(0)
        remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `a stop while publishing watch implications should preserve the unprocessed suffix`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val count = 256
        repeat(count) { i -> assertTrue(cc.addEqualityLiteral(Lit.make(i, true), a, b)) }
        assertTrue(cc.addUnconditionalEquality(a, b))
        lateinit var session: SearchSession
        var interrupt = true
        val control = ExecutionControl(cancellationPredicate = { interrupt && session.boolValue(0) == true })
        session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(count))

        assertIs<ComponentResult.Indeterminate>(session.initialize())
        interrupt = false
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(count - 1))
    }

    @Test
    fun `a stop during shared boolean disequality watch delivery should charge work and resume`() {
        val cc = CongruenceClosureComponent()
        val count = 4_096
        val pairs = Array(count) { cc.addConstant() to cc.addConstant() }
        val shared = Lit.make(0, true)
        for ((lhs, rhs) in pairs) assertTrue(cc.addEqualityLiteral(shared, lhs, rhs))
        var delivered = 0
        var stopRequested = false
        cc.addDisequalityListener { _, _, _ ->
            delivered++
            if (delivered == 1) stopRequested = true
        }
        var polls = 0
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = {
                polls++
                stopRequested
            },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())
        polls = 0
        charged = 0L

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(shared xor 1)))
        assertEquals(1, delivered)
        assertTrue(charged > 0L)
        assertTrue(polls > 0)
        assertTrue(cc.areDisequal(pairs.first().first, pairs.first().second))
        assertFalse(cc.areDisequal(pairs.last().first, pairs.last().second))

        stopRequested = false
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(count, delivered)
        assertTrue(cc.areDisequal(pairs.last().first, pairs.last().second))
    }

    @Test
    fun `retracting a paused shared boolean watch delivery should discard undelivered watches`() {
        val cc = CongruenceClosureComponent()
        val count = 256
        val pairs = Array(count) { cc.addConstant() to cc.addConstant() }
        val shared = Lit.make(0, true)
        for ((lhs, rhs) in pairs) assertTrue(cc.addEqualityLiteral(shared, lhs, rhs))
        var delivered = 0
        var interruptOnFirst = true
        var stopRequested = false
        cc.addDisequalityListener { _, _, _ ->
            delivered++
            if (interruptOnFirst && delivered == 1) stopRequested = true
        }
        val control = ExecutionControl(cancellationPredicate = { stopRequested })
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(shared xor 1)))
        assertEquals(1, delivered)
        assertTrue(cc.areDisequal(pairs.first().first, pairs.first().second))
        session.popTo(0)
        assertFalse(cc.areDisequal(pairs.first().first, pairs.first().second))

        interruptOnFirst = false
        stopRequested = false
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(shared)))
        assertTrue(cc.areEqual(pairs.first().first, pairs.first().second))
        assertTrue(cc.areEqual(pairs.last().first, pairs.last().second))

        session.popTo(0)
        delivered = 0
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(shared xor 1)))
        assertEquals(count, delivered)
        assertTrue(cc.areDisequal(pairs.last().first, pairs.last().second))
    }

    @Test
    fun `a stop during peer watch delivery of an implied literal should preserve undelivered watches`() {
        val cc = CongruenceClosureComponent()
        val x = cc.addConstant()
        val y = cc.addConstant()
        val count = 256
        val pairs = Array(count) { cc.addConstant() to cc.addConstant() }
        val shared = Lit.make(0, true)
        assertTrue(cc.addEqualityLiteral(shared, x, y))
        for ((lhs, rhs) in pairs) assertTrue(cc.addEqualityLiteral(shared xor 1, lhs, rhs))
        assertTrue(cc.addUnconditionalEquality(x, y))
        var delivered = 0
        var stopRequested = false
        cc.addDisequalityListener { _, _, _ ->
            delivered++
            if (delivered == 1) stopRequested = true
        }
        val control = ExecutionControl(cancellationPredicate = { stopRequested })
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(1))

        assertIs<ComponentResult.Indeterminate>(session.initialize())
        assertEquals(true, session.boolValue(0))
        assertEquals(1, delivered)
        assertFalse(cc.areDisequal(pairs.last().first, pairs.last().second))

        stopRequested = false
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(count, delivered)
        assertTrue(cc.areDisequal(pairs.last().first, pairs.last().second))
    }

    @Test
    fun `interrupted watch transfer with interleaved late registrations should propagate and retract cleanly`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val e = cc.addConstant()
        val count = 192
        val mergeAB = Lit.make(0, true)
        val mergeBC = Lit.make(1, true)
        val mergeBD = Lit.make(2, true)
        val mergeAE = Lit.make(3, true)
        val endWatchVar = count + 4
        val lateBVar = count + 5
        val lateAVar = count + 6
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeBC, b, c, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeBD, b, d, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeAE, a, e, reified = false))
        repeat(count) { i ->
            assertTrue(cc.addEqualityLiteral(Lit.make(i + 4, true), a, cc.addConstant()))
        }
        assertTrue(cc.addEqualityLiteral(Lit.make(endWatchVar, true), a, c))
        var remaining = 80L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(count + 7))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(mergeAB)))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(lateBVar, true), b, d))
        assertTrue(cc.addEqualityLiteral(Lit.make(lateAVar, true), a, e))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(16) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 80L
                result = session.propagate()
            }
        }
        assertIs<ComponentResult.Consistent>(result)
        remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBD)))
        assertEquals(true, session.boolValue(lateBVar))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBC)))
        assertEquals(true, session.boolValue(endWatchVar))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeAE)))
        assertEquals(true, session.boolValue(lateAVar))

        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBC)))
        assertEquals(null, session.boolValue(endWatchVar))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBD)))
        assertEquals(true, session.boolValue(lateBVar))
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeAE)))
        assertEquals(true, session.boolValue(lateAVar))
    }

    @Test
    fun `retracting a paused watch transfer after an interleaved registration should discard transferred prefix`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val count = 256
        val mergeAB = Lit.make(0, true)
        val mergeBC = Lit.make(1, true)
        val mergeBD = Lit.make(2, true)
        val firstWatchVar = 3
        val lateWatchVar = count + 4
        assertTrue(cc.addEqualityLiteral(mergeAB, a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeBC, b, c, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeBD, b, d, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(firstWatchVar, true), a, c))
        repeat(count) { i ->
            assertTrue(cc.addEqualityLiteral(Lit.make(i + 4, true), a, cc.addConstant()))
        }
        var remaining = 80L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(count + 5))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(mergeAB)))
        assertTrue(cc.areEqual(a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(lateWatchVar, true), b, d))
        remaining = 80L
        assertIs<ComponentResult.Indeterminate>(session.propagate())

        session.popTo(0)
        remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBC)))
        assertEquals(null, session.boolValue(firstWatchVar))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeBD)))
        assertEquals(true, session.boolValue(lateWatchVar))
    }

    @Test
    fun `repeated merges into one survivor across levels should restore watches after partial and full retraction`() {
        val cc = CongruenceClosureComponent()
        val hub = cc.addConstant()
        repeat(4) { assertTrue(cc.addUnconditionalEquality(hub, cc.addConstant())) }
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val x = cc.addConstant()
        val y = cc.addConstant()
        val z = cc.addConstant()
        val w = cc.addConstant()
        val mergeHubA = Lit.make(0, true)
        val mergeHubB = Lit.make(1, true)
        val mergeHubC = Lit.make(2, true)
        val mergeHubD = Lit.make(3, true)
        val mergeHubX = Lit.make(4, true)
        val mergeHubY = Lit.make(5, true)
        val mergeHubZ = Lit.make(6, true)
        val mergeHubW = Lit.make(7, true)
        val watchAX = 8
        val watchBY = 9
        val watchCZ = 10
        val watchDW = 11
        val mergeAX = Lit.make(12, true)
        val mergeDW = Lit.make(13, true)
        assertTrue(cc.addEqualityLiteral(mergeHubA, hub, a, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubB, hub, b, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubC, hub, c, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubD, hub, d, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubX, hub, x, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubY, hub, y, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubZ, hub, z, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeHubW, hub, w, reified = false))
        assertTrue(cc.addEqualityLiteral(Lit.make(watchAX, true), a, x))
        assertTrue(cc.addEqualityLiteral(Lit.make(watchBY, true), b, y))
        assertTrue(cc.addEqualityLiteral(Lit.make(watchCZ, true), c, z))
        assertTrue(cc.addEqualityLiteral(Lit.make(watchDW, true), d, w))
        assertTrue(cc.addEqualityLiteral(mergeAX, a, x, reified = false))
        assertTrue(cc.addEqualityLiteral(mergeDW, d, w, reified = false))
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(14))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeHubA)))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubB))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeHubC)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeHubX)))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubY))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubZ))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(watchAX))
        assertEquals(true, session.boolValue(watchBY))
        assertEquals(true, session.boolValue(watchCZ))

        session.popTo(1)
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubD))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeHubZ)))
        assertEquals(null, session.boolValue(watchCZ))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubX))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubY))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubW))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(watchAX))
        assertEquals(true, session.boolValue(watchBY))
        assertEquals(true, session.boolValue(watchDW))

        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeHubX)))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubY))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubZ))
        assertIs<ComponentResult.Consistent>(session.publish(mergeHubW))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(null, session.boolValue(watchAX))
        assertEquals(null, session.boolValue(watchBY))
        assertEquals(null, session.boolValue(watchCZ))
        assertEquals(null, session.boolValue(watchDW))
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(mergeAX)))
        assertIs<ComponentResult.Consistent>(session.publish(mergeDW))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(watchAX))
        assertEquals(true, session.boolValue(watchDW))
    }
}
