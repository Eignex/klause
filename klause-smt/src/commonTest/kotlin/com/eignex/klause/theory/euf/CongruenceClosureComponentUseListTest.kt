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

class CongruenceClosureComponentUseListTest {
    @Test
    fun `short grants should prove the same root conflict as a full resume without charging uses twice`() {
        val work = listOf(Long.MAX_VALUE, 64L).map { grant ->
            val cc = CongruenceClosureComponent()
            val a = cc.addConstant()
            val b = cc.addConstant()
            repeat(128) { cc.addApplication(cc.addFunctionSymbol(), intArrayOf(a)) }
            cc.markDistinctConstant(a)
            cc.markDistinctConstant(b)
            assertTrue(cc.addUnconditionalEquality(a, b))
            var remaining = 64L
            var charged = 0L
            val control = ExecutionControl(
                cancellationPredicate = { remaining <= 0 },
                accounting = WorkMeter {
                    remaining -= it
                    charged += it
                },
            )
            val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(0))

            var result = session.initialize()
            assertIs<ComponentResult.Indeterminate>(result)
            assertFalse(cc.areEqual(a, b))
            repeat(32) {
                if (result is ComponentResult.Indeterminate) {
                    remaining = grant
                    result = session.propagate()
                }
            }

            val conflict = assertIs<ComponentResult.Conflict>(result)
            assertTrue(assertNotNull(conflict.explanation?.literals).isEmpty())
            charged
        }
        assertEquals(work.first(), work.last())
    }

    @Test
    fun `retracting before union should discard the grant and let a new merge explain a late application`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        repeat(128) { cc.addApplication(cc.addFunctionSymbol(), intArrayOf(a)) }
        val first = Lit.make(0, true)
        val second = Lit.make(1, true)
        assertTrue(cc.addEqualityLiteral(first, a, b, reified = false))
        assertTrue(cc.addEqualityLiteral(second, a, c, reified = false))
        var remaining = 64L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(first)))
        assertFalse(cc.areEqual(a, b))
        session.popTo(0)
        remaining = 64L
        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(second)))
        assertFalse(cc.areEqual(a, c))
        val f = cc.addFunctionSymbol()
        val fa = cc.addApplication(f, intArrayOf(a))
        val fc = cc.addApplication(f, intArrayOf(c))
        var result: ComponentResult = ComponentResult.Indeterminate
        repeat(32) {
            if (result is ComponentResult.Indeterminate) {
                remaining = 64L
                result = session.propagate()
            }
        }

        assertIs<ComponentResult.Consistent>(result)
        assertFalse(cc.areEqual(a, b))
        assertEquals(setOf(second xor 1), assertNotNull(cc.explainEquality(fa, fc)).toSet())
        session.popTo(0)
        assertFalse(cc.areEqual(fa, fc))
    }

    @Test
    fun `undo of a resumed use transfer should preserve applications indexed between batches`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val functions = IntArray(128) { cc.addFunctionSymbol() }
        val uses = IntArray(functions.size) { cc.addApplication(functions[it], intArrayOf(a)) }
        val merge = Lit.make(0, true)
        assertTrue(cc.addEqualityLiteral(merge, a, b, reified = false))
        var remaining = 64L
        val control = ExecutionControl(
            cancellationPredicate = { remaining <= 0 },
            accounting = WorkMeter { remaining -= it },
        )
        val session = SearchSession(listOf(cc), cancellation = control, atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(merge)))
        remaining = 64L
        assertIs<ComponentResult.Indeterminate>(session.propagate())
        assertTrue(cc.areEqual(a, b))
        val early = cc.addApplication(functions.first(), intArrayOf(b))
        val late = cc.addApplication(functions.last(), intArrayOf(b))
        remaining = Long.MAX_VALUE
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertTrue(cc.areEqual(uses.first(), early))
        assertTrue(cc.areEqual(uses.last(), late))

        session.popTo(0)
        val suffix = functions.lastIndex - 1
        val restored = cc.addApplication(functions[suffix], intArrayOf(b))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertFalse(cc.areEqual(uses.first(), early))
        assertFalse(cc.areEqual(uses.last(), late))
        assertFalse(cc.areEqual(uses[suffix], restored))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(merge)))
        assertTrue(cc.areEqual(uses.first(), early))
        assertTrue(cc.areEqual(uses.last(), late))
        assertTrue(cc.areEqual(uses[suffix], restored))
    }
}
