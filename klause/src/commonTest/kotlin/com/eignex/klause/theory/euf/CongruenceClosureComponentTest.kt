package com.eignex.klause.theory.euf

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.startedSession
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

        val session = startedSession(4, cc)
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

        val session = startedSession(3, cc)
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
        val fx = cc.addApplication(f, intArrayOf(x))
        val gx = cc.addApplication(g, intArrayOf(x))

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), f, g))
        cc.separate(fx, gx)

        val session = startedSession(1, cc)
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

        val session = startedSession(1, cc)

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

        val session = startedSession(2, peer, cc)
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

        val session = startedSession(1, cc)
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
        cc.separate(c, d)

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

        val session = startedSession(3, cc)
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

    @Test
    fun `distinct constants merged across levels should restore cleanly on retract and re-merge`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val c0 = cc.addConstant(sort = 1)
        val c1 = cc.addConstant(sort = 1)
        val x = cc.addConstant(sort = 1)
        val fx = cc.addApplication(f, intArrayOf(x), sort = 1)
        val fc0 = cc.addApplication(f, intArrayOf(c0), sort = 1)
        cc.markDistinctConstant(c0, group = 0)
        cc.markDistinctConstant(c1, group = 0)

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), x, c0))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), fx, c1))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), fc0, c1))

        val session = startedSession(4, cc)
        // Level 1: x = c0 (merges fx with fc0), Level 2: fx = c1 (moves c1 into fx/fc0), Level 3: fc0 = c0 -> conflict.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertTrue(cc.areEqual(fc0, c1))

        session.popTo(0)
        assertTrue(!cc.areEqual(x, c0))
        assertTrue(!cc.areEqual(fc0, c1))

        // Re-merging x = c0 and fc0 = c1 after retract must still detect conflict with c0 = c1.
        assertTrue(cc.addEqualityLiteral(Lit.make(3, true), c0, c1))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
        assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(3, true))))
    }

    @Test
    fun `cancelled unconditional merge should be preserved and enforced when resumed`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val a = cc.addConstant(sort = 1)
        val b = cc.addConstant(sort = 1)
        repeat(64) {
            val arg = cc.addConstant(sort = 1)
            cc.addApplication(f, intArrayOf(arg, a), sort = 1)
        }
        cc.markDistinctConstant(a, group = 0)
        cc.markDistinctConstant(b, group = 0)
        assertTrue(cc.addUnconditionalEquality(a, b))

        var budget = 1L
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { charged >= budget },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(0))
        session.attachExecutionControls(SearchExecutionControlAdapter(control))

        assertIs<ComponentResult.Indeterminate>(session.initialize())
        assertFalse(cc.areEqual(a, b))

        budget = Long.MAX_VALUE
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `late equality watch backtracking with many active disequalities should stay bounded and keep propagating`() {
        val cc = CongruenceClosureComponent()
        val constants = IntArray(40) { cc.addConstant(sort = 1) }
        var nextVar = 0
        // Register 120 root equality literals that will be asserted false as active disequalities.
        val rootDiseqLits = ArrayList<Int>(120)
        for (i in 0 until 20) {
            for (j in i + 1 until 20) {
                if (rootDiseqLits.size < 120) {
                    val lit = Lit.make(nextVar++, true)
                    assertTrue(cc.addEqualityLiteral(lit, constants[i], constants[j]))
                    rootDiseqLits.add(lit xor 1)
                }
            }
        }
        val extraVar = nextVar++
        val lateEqVar = nextVar++
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(nextVar))
        session.attachExecutionControls(SearchExecutionControlAdapter(control))
        assertIs<ComponentResult.Consistent>(session.initialize())
        for (diseqLit in rootDiseqLits) {
            assertIs<ComponentResult.Consistent>(session.addLemma(
                com.eignex.klause.solver.search.SearchExplanation(intArrayOf(diseqLit)),
            ))
        }
        assertIs<ComponentResult.Consistent>(session.propagate())

        // Register a late equality watch at level 1 while its variable is already false, then backtrack repeatedly.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(lateEqVar, false))))
        assertTrue(cc.addEqualityLiteral(Lit.make(lateEqVar, true), constants[0], constants[1]))
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.propagate())

        val workBeforeCycles = charged
        repeat(30) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(extraVar, true))))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
        }
        val cycleWork = charged - workBeforeCycles

        assertTrue(cycleWork < 5_000L, "Expected bounded work across backtracks, got $cycleWork")
        assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(lateEqVar, true))))
    }

    @Test
    fun `auto allocated distinct groups should stay isolated from explicit groups and detect conflicts`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant(sort = 1)
        val b = cc.addConstant(sort = 1)
        val c = cc.addConstant(sort = 1)
        val d = cc.addConstant(sort = 1)
        cc.markDistinctConstant(a, group = 0)
        cc.markDistinctConstant(b, group = 0)
        val autoGroup = cc.allocateDistinctGroup()
        cc.markDistinctConstant(c, group = autoGroup)
        cc.markDistinctConstant(d, group = autoGroup)
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, c))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), c, d))

        val session = startedSession(2, cc)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
    }

    @Test
    fun `root distinct constant conflict on already merged class should persist across repeated propagations`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant(sort = 1)
        val b = cc.addConstant(sort = 1)
        assertTrue(cc.addUnconditionalEquality(a, b))

        val session = startedSession(0, cc)
        assertTrue(cc.areEqual(a, b))

        val group = cc.allocateDistinctGroup()
        cc.markDistinctConstant(a, group)
        cc.markDistinctConstant(b, group)

        assertIs<ComponentResult.Conflict>(session.propagate())
        assertIs<ComponentResult.Conflict>(session.propagate())
    }

    @Test
    fun `nested equality explanation from work meter should preserve outer explanation`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val x = cc.addConstant()
        val y = cc.addConstant()
        val u = cc.addConstant()
        val v = cc.addConstant()

        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), x, y))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, true), u, v))

        var armed = false
        var explainCharges = 0
        var firstNested: IntArray? = null
        var secondNested: IntArray? = null
        val control = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter {
                if (!armed) return@WorkMeter
                explainCharges++
                when (explainCharges) {
                    3 -> firstNested = cc.explainEquality(x, y)
                    6 -> secondNested = cc.explainEquality(u, v)
                }
            },
        )
        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(3))
        session.attachExecutionControls(SearchExecutionControlAdapter(control))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))

        armed = true
        val outer = assertNotNull(cc.explainEquality(a, b))
        armed = false

        assertEquals(listOf(Lit.make(2, false)), assertNotNull(secondNested).toList())
        assertEquals(listOf(Lit.make(1, false)), assertNotNull(firstNested).toList())
        assertEquals(listOf(Lit.make(0, false)), outer.toList())
    }

    @Test
    fun `a merge of terms added deep in the search should survive a partial retraction`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val a = cc.addConstant()
        val b = cc.addConstant()
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        val session = startedSession(4, cc)
        session.push(SearchDecision.Bool(Lit.make(0, true)))
        session.push(SearchDecision.Bool(Lit.make(1, true)))
        session.push(SearchDecision.Bool(Lit.make(2, true)))
        val fa = cc.addApplication(f, intArrayOf(a))
        val fb = cc.addApplication(f, intArrayOf(b))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertTrue(cc.areEqual(fa, fb))

        session.popTo(2)
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertTrue(cc.areEqual(fa, fb))
    }

    @Test
    fun `a merge redone after a retraction should survive the retraction of the next decision`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val a = cc.addConstant()
        val b = cc.addConstant()
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), cc.addConstant(), cc.addConstant()))
        val session = startedSession(3, cc)
        session.push(SearchDecision.Bool(Lit.make(0, true)))
        session.push(SearchDecision.Bool(Lit.make(1, true)))
        val fa = cc.addApplication(f, intArrayOf(a))
        val fb = cc.addApplication(f, intArrayOf(b))
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(1)

        session.push(SearchDecision.Bool(Lit.make(2, true)))
        session.popTo(1)

        assertTrue(cc.areEqual(fa, fb))
    }
}
