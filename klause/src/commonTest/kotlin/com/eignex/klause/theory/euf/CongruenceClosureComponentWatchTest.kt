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
}
