package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SearchSessionAssumptionsTest {
    @Test
    fun `solveWithAssumptions should extract minimal assumption core without unrelated assumptions`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()

        // b0: a = b, b1: b = c, b2: a != c, b3: c = d (unrelated).
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))
        assertTrue(cc.addEqualityLiteral(Lit.make(1, true), b, c))
        assertTrue(cc.addEqualityLiteral(Lit.make(2, false), a, c))
        assertTrue(cc.addEqualityLiteral(Lit.make(3, true), c, d))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(4))
        assertIs<ComponentResult.Consistent>(session.initialize())

        val result = session.solveWithAssumptions(
            intArrayOf(Lit.make(3, true), Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
        )
        val unsat = assertIs<AssumptionSearchResult.Unsatisfiable>(result)
        val core = unsat.unsatCore.toSet()
        assertTrue(Lit.make(0, true) in core)
        assertTrue(Lit.make(1, true) in core)
        assertTrue(Lit.make(2, true) in core)
        assertTrue(Lit.make(3, true) !in core)
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `solveWithAssumptions should retract cleanly and succeed after dropping conflicting assumption`() {
        val cc = CongruenceClosureComponent()
        val a = cc.addConstant()
        val b = cc.addConstant()
        assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())

        val first = assertIs<AssumptionSearchResult.Unsatisfiable>(
            session.solveWithAssumptions(intArrayOf(Lit.make(0, true), Lit.make(0, false))),
        )
        assertContentEquals(intArrayOf(Lit.make(0, true), Lit.make(0, false)), first.unsatCore)
        assertEquals(0, session.decisionLevel)

        val second = assertIs<AssumptionSearchResult.Satisfied>(
            session.solveWithAssumptions(intArrayOf(Lit.make(0, true))),
        )
        assertEquals(0, session.decisionLevel)
        assertTrue(second.model.valueOf(SearchBoolValue(0)) == true)
    }

    @Test
    fun `solveWithAssumptions should extract minimal assumption core after search above query root`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())

        val a1 = (session.allocateBoolean()!! shl 1)
        val a2 = (session.allocateBoolean()!! shl 1)
        val x = (session.allocateBoolean()!! shl 1)
        val y = (session.allocateBoolean()!! shl 1)

        // Under a1: (x \/ y), (~x \/ y), (x \/ ~y), (~x \/ ~y) is unsat; a2 is unrelated.
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a1 xor 1, x, y))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a1 xor 1, x xor 1, y))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a1 xor 1, x, y xor 1))))
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(a1 xor 1, x xor 1, y xor 1))),
        )

        val result = session.solveWithAssumptions(intArrayOf(a2, a1))
        val unsat = assertIs<AssumptionSearchResult.Unsatisfiable>(result)
        assertContentEquals(intArrayOf(a1), unsat.unsatCore)
        assertEquals(0, session.decisionLevel)
        // Solving with only a2 must succeed after retracting a1.
        assertIs<AssumptionSearchResult.Satisfied>(session.solveWithAssumptions(intArrayOf(a2)))
    }

    @Test
    fun `solveWithAssumptions should preserve permanent lemma satisfaction across restarts and dynamic atoms`() {
        val session = SearchSession(
            emptyList(),
            learnedDb = SearchLearnedDbParams(maxClauses = 2, glueLbd = 2),
            atoms = SearchAtomRegistry(0),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        val a = session.allocateBoolean()!! shl 1
        val b = session.allocateBoolean()!! shl 1
        val x = session.allocateBoolean()!! shl 1
        val y = session.allocateBoolean()!! shl 1
        val z = session.allocateBoolean()!! shl 1
        val w = session.allocateBoolean()!! shl 1
        val u = session.allocateBoolean()!! shl 1

        // Permanent clauses: (a => (x v y)), (a => (~x v z)), (a => (~y v z)), (a => ~z) -> a is unsat;
        // (b => (w v u)) and (b => ~w) -> under b, u must be true (disjoint from a's conflict).
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a xor 1, x, y))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a xor 1, x xor 1, z))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a xor 1, y xor 1, z))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(a xor 1, z xor 1))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(b xor 1, w, u))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(b xor 1, w xor 1))))

        val unsat = assertIs<AssumptionSearchResult.Unsatisfiable>(
            session.solveWithAssumptions(
                assumptions = intArrayOf(b, a),
                params = SearchSolveParams(restart = SearchRestart.Every(1)),
            ),
        )
        assertContentEquals(intArrayOf(a), unsat.unsatCore)
        assertEquals(0, session.decisionLevel)

        val sat = assertIs<AssumptionSearchResult.Satisfied>(
            session.solveWithAssumptions(
                assumptions = intArrayOf(b),
                params = SearchSolveParams(restart = SearchRestart.Every(1)),
            ),
        )
        assertEquals(false, sat.model.valueOf(SearchBoolValue(w ushr 1)))
        assertEquals(true, sat.model.valueOf(SearchBoolValue(u ushr 1)))
    }

    @Test
    fun `solveWithAssumptions should keep unexplained component publications out of the assumption core`() {
        val a = Lit.make(0, true)
        val b = Lit.make(1, true)
        val notB = Lit.make(1, false)
        val component = onAssertion { decision, context ->
            if (decision == SearchDecision.Bool(a)) context.publish(b) else ComponentResult.Consistent
        }
        val session = initializedSession(component)

        val unsat = assertIs<AssumptionSearchResult.Unsatisfiable>(
            session.solveWithAssumptions(intArrayOf(a, notB)),
        )

        assertEquals(setOf(a, notB), unsat.unsatCore.toSet())
        assertTrue(b !in unsat.unsatCore)
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `solveWithAssumptions should honor cancellation during assumption core extraction`() {
        val n = 2_000
        val clause = Clause(IntArray(n) { Lit.make(it, false) })
        val assumptions = IntArray(n) { Lit.make(it, true) }
        var armed = false
        var pollsAfterArmed = 0
        val cancellation = ExecutionControl { armed && ++pollsAfterArmed >= 2 }
        val trigger = onAssertion { decision, _ ->
            if (decision == SearchDecision.Bool(Lit.make(n - 2, true))) armed = true
            ComponentResult.Consistent
        }
        val session = initializedSession(ClauseSearchComponent(listOf(clause)), trigger, cancellation = cancellation)

        val result = session.solveWithAssumptions(assumptions)

        assertIs<AssumptionSearchResult.Indeterminate>(result)
        assertTrue(pollsAfterArmed >= 2)
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `solveWithAssumptions should stay unsatisfiable across repeated queries after a root clause refutation`() {
        val x = Lit.make(0, true)
        val y = Lit.make(1, true)
        val clauses = listOf(
            Clause(intArrayOf(x, y)),
            Clause(intArrayOf(x, y xor 1)),
            Clause(intArrayOf(x xor 1, y)),
            Clause(intArrayOf(x xor 1, y xor 1)),
        )
        val session = initializedSession(ClauseSearchComponent(clauses))

        repeat(4) { query ->
            val result = assertIs<AssumptionSearchResult.Unsatisfiable>(
                session.solveWithAssumptions(IntArray(0), numBoolVars = 2),
                "query $query",
            )
            assertContentEquals(IntArray(0), result.unsatCore)
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `solveWithAssumptions should stay unsatisfiable across repeated queries after a root theory refutation`() {
        val cc = CongruenceClosureComponent()
        val f = cc.addFunctionSymbol()
        val u = cc.addConstant()
        val v = cc.addConstant()
        val w = cc.addConstant()
        val fu = cc.addApplication(f, intArrayOf(u))
        val fv = cc.addApplication(f, intArrayOf(v))
        val fw = cc.addApplication(f, intArrayOf(w))
        val neq = Lit.make(0, false)
        val vEq = Lit.make(1, true)
        val uEq = Lit.make(2, true)
        val unrelated = Lit.make(3, true)
        assertTrue(cc.addEqualityLiteral(neq xor 1, fv, fu))
        assertTrue(cc.addEqualityLiteral(vEq, v, fw))
        assertTrue(cc.addEqualityLiteral(uEq, u, fw))

        val session = SearchSession(listOf(cc), atoms = SearchAtomRegistry(4))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(neq))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(vEq))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(uEq))))

        repeat(3) { query ->
            val assumptions = if (query == 2) intArrayOf(unrelated) else IntArray(0)
            val result = assertIs<AssumptionSearchResult.Unsatisfiable>(
                session.solveWithAssumptions(assumptions),
                "query $query",
            )
            assertContentEquals(IntArray(0), result.unsatCore)
            assertEquals(0, session.decisionLevel)
        }
    }
}
