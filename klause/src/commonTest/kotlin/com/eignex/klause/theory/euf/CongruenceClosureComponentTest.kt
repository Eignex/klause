package com.eignex.klause.theory.euf

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CongruenceClosureComponentTest {
    @Test
    fun `nested unary congruence cycle should refute disequality with minimal proof`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val a = cc.addConstant()
        val fa = cc.addApplication(f, intArrayOf(a))
        val f2a = cc.addApplication(f, intArrayOf(fa))
        val f3a = cc.addApplication(f, intArrayOf(f2a))
        val f4a = cc.addApplication(f, intArrayOf(f3a))
        val f5a = cc.addApplication(f, intArrayOf(f4a))

        val unrelatedX = cc.addConstant()
        val unrelatedY = cc.addConstant()

        // b0: f^3(a) = a, b1: f^5(a) = a, b2: f(a) = a, b3: x = y (unrelated).
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), f3a, a))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), f5a, a))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), fa, a))
        assertTrue(cc.addEqualityLiteral(Lit.make(3, true), unrelatedX, unrelatedY))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(4))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

        // Congruence derives f(a) = a and implies b2 = true without involving b3.
        assertEquals(true, session.boolValue(2))
        val explanation = assertNotNull(cc.explainEquality(fa, a))
        assertTrue(Lit.make(0, false) in explanation)
        assertTrue(Lit.make(1, false) in explanation)
        assertFalse(Lit.make(3, false) in explanation)
    }

    @Test
    fun `n-ary congruence should propagate implied equality across curried arguments`() {
        val cc = CongruenceClosureComponent()
        val g = cc.addFunctionSymbol()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val gab = cc.addApplication(g, intArrayOf(a, b))
        val gcd = cc.addApplication(g, intArrayOf(c, d))

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, c))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), b, d))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), gab, gcd))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(3))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertEquals(null, session.boolValue(2))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `higher-order apply should enforce congruence on function heads`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addConstant()
        val g = cc.addConstant()
        val x = cc.addConstant()
        val fx = cc.addApply(f, x)
        val gx = cc.addApply(g, x)

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), f, g))
        assertTrue(cc.addUnconditionalDisequality(fx, gx))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val result = assertIs<SearchResult.Satisfied>(session.solve(1))
        assertEquals(false, session.boolValue(0))
        val model = cc.snapshotModel()
        assertFalse(model.areEqual(f, g))
        assertFalse(model.areEqual(fx, gx))
        assertNotNull(result.model)
    }

    @Test
    fun `distinct constant groups should refute merges and restore cleanly on backtrack`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val c0 = cc.addConstant()
        val c1 = cc.addConstant()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val fa = cc.addApplication(f, intArrayOf(a))
        val fb = cc.addApplication(f, intArrayOf(b))

        cc.markDistinctConstant(c0, group = 0)
        cc.markDistinctConstant(c1, group = 0)
        assertTrue(cc.addUnconditionalEquality(fa, c0))
        assertTrue(cc.addUnconditionalEquality(fb, c1))
        // b0: a = b (must be forced false after backtracking from conflict).
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        // Pushing a = b conflicts via f(a) = c0 != c1 = f(b).
        val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        val clause = assertNotNull(conflict.explanation?.literals)
        assertTrue(Lit.make(0, false) in clause)

        session.popTo(0)
        assertFalse(cc.areEqual(a, b))
        assertFalse(cc.areEqual(c0, c1))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
        assertTrue(cc.areDisequal(a, b))
    }

    @Test
    fun `dynamic terms and watches added mid-search should survive backtracking`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()

        // b0: a = b, b1: c = d
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), c, d))

        var dynamicLit = -1
        var dynamicFa = -1
        var dynamicFb = -1
        val peer = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (dynamicLit < 0 && context.decisionLevel > 0) {
                    dynamicFa = cc.addApplication(f, intArrayOf(a))
                    dynamicFb = cc.addApplication(f, intArrayOf(b))
                    dynamicLit = assertNotNull(cc.equalityLiteral(context, dynamicFa, dynamicFb))
                }
                return ComponentResult.Consistent
            }
        }

        val session = SearchSession(listOf(peer, cc), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(session.initialize())
        // Decide c = d at level 1 so peer allocates f(a), f(b), and watch dynamicLit at level 1.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertTrue(dynamicLit >= 0)

        // Backtrack to level 0: dynamic terms and watch must survive and be re-indexed at root.
        session.popTo(0)
        assertFalse(cc.areEqual(dynamicFa, dynamicFb))

        // Now assert a = b at level 1: the surviving watch must propagate dynamicLit = true.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertTrue(cc.areEqual(dynamicFa, dynamicFb))
        assertEquals(true, session.boolValue(dynamicLit ushr 1))
    }

    @Test
    fun `non-reified equality literal should assert equality only when true`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b, reified = false))
        assertTrue(cc.addUnconditionalEquality(a, b))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())
        // One-way implication (b0 -> a = b) must allow b0 = false even when a = b holds.
        assertEquals(null, session.boolValue(0))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
        assertTrue(cc.areEqual(a, b))
    }

    @Test
    fun `shared boolean variable across multiple equality watches should enforce all bound equalities`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), c, d))
        assertTrue(cc.addUnconditionalEquality(a, b))
        assertTrue(cc.addUnconditionalDisequality(c, d))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Conflict>(session.initialize())
    }

    @Test
    fun `opposite polarity watches on same boolean variable should conflict with valid explanation`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()

        // b0: a = b, b1: c = d, b2: a = b (reified), !b2: c = d (reified).
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), c, d))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, false), c, d))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(3))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertEquals(true, session.boolValue(2))

        val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        val literals = assertNotNull(conflict.explanation?.literals)
        // Every literal in the conflict clause must be false under the current trail.
        for (lit in literals) {
            val expected = (lit and 1) == 0
            assertEquals(!expected, session.boolValue(lit ushr 1))
        }
    }

    @Test
    fun `work budget exhaustion should stop propagation cleanly as indeterminate`() {
        val cc = CongruenceClosureComponent()
        val terms = IntArray(20) { cc.addConstant() }
        for (i in 0 until terms.lastIndex) {
            assertTrue(cc.addUnconditionalEquality(terms[i], terms[i + 1]))
        }

        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { charged >= 10L },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(0))
        session.attachExecutionControls(SearchExecutionControlAdapter(control))

        val initResult = session.initialize()
        assertIs<ComponentResult.Indeterminate>(initResult)
        assertNotEquals(0L, charged)
    }
}
