package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.search.ClauseSearchComponent
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialSearchComponentTest {
    @Test
    fun `square consequence should tighten the finite root before a decision`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const r Real)
            (assert (and (>= x 0) (<= x 10) (>= r 3) (= (* r r) x)))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val session = SearchSession(listOf(PolynomialSearchComponent(service, invocation, mapOf(0 to 0))))
            val root = SearchAtomPremise.All(emptyList())
            session.publish(SearchDecision.IntAtLeast(0, 0), root)
            session.publish(SearchDecision.IntAtMost(0, 10), root)

            assertIs<ComponentResult.Consistent>(session.initialize())

            assertEquals(9L, session.intLowerBound(0))
            assertEquals(0, session.decisionLevel)
            assertEquals(emptyList(), session.explainAtoms(session.intLowerBoundPremise(0))?.literals?.toList())
        }
    }

    @Test
    fun `guarded square consequence should explain and retract its guard`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const r Real) (declare-const b Bool)
            (assert (and (>= x 0) (<= x 10) (=> b (>= r 3)) (= (* r r) x)))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val session = SearchSession(listOf(PolynomialSearchComponent(service, invocation, mapOf(0 to 0))))
            val root = SearchAtomPremise.All(emptyList())
            session.publish(SearchDecision.IntAtLeast(0, 0), root)
            session.publish(SearchDecision.IntAtMost(0, 10), root)
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertEquals(0L, session.intLowerBound(0))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

            assertEquals(9L, session.intLowerBound(0))
            assertEquals(listOf(1), session.explainAtoms(session.intLowerBoundPremise(0))?.literals?.toList())
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertEquals(0L, session.intLowerBound(0))
        }
    }

    @Test
    fun `numeric square consequences should retain their named bound premise through rollback`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const k Real)
            (assert (and (>= x 0) (<= x 10) (>= k 0) (<= k 3) (= (* k k) x)))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation, mapOf(0 to 0, 1 to 1))
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            val branch = SearchDecision.IntAtLeast(1, 3L)

            assertIs<ComponentResult.Consistent>(session.push(branch))

            val literal = assertNotNull(session.atomLiteral(branch))
            assertEquals(9L, session.intLowerBound(0))
            assertEquals(listOf(literal xor 1),
                session.explainAtoms(session.intLowerBoundPremise(0))?.literals?.toList())
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertEquals(0L, session.intLowerBound(0))
        }
    }

    @Test
    fun `propagate conflict returns compact explanation excluding unrelated Booleans`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const y Real) (declare-const z Real)
            (declare-const b0 Bool) (declare-const b1 Bool) (declare-const b2 Bool)
            (assert (and
                (=> b0 (and (> x 0) (> y 0) (< (* x y) 0)))
                (=> b1 (= z 1))
                (=> b2 (> z 0))))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation)
            val session = SearchSession(listOf(component))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))

            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            val explanation = assertNotNull(conflict.explanation)
            assertEquals(listOf(Lit.make(0, false)), explanation.literals.toList())
        }
    }

    @Test
    fun `integer upper bound conflict explanation excludes lower bound and unrelated Booleans`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const k Real) (declare-const z Real)
            (declare-const b0 Bool) (declare-const b1 Bool)
            (assert (and (= (* x x) k) (=> b0 (= z 1)) (=> b1 (= z 1))))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation, mapOf(0 to 1))
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(source.boolCount))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            val lower = SearchDecision.IntAtLeast(0, -1L)
            assertIs<ComponentResult.Consistent>(session.push(lower))
            val upper = SearchDecision.IntAtMost(0, -1L)

            val conflict = assertIs<ComponentResult.Conflict>(session.push(upper))

            val explanation = assertNotNull(conflict.explanation)
            val upperLit = assertNotNull(session.atomLiteral(upper))
            assertEquals(listOf(upperLit xor 1), explanation.literals.toList())
        }
    }

    @Test
    fun `root unsatisfiable formula produces empty explanation in prepareInitialization`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real)
            (assert (= (+ (* x x) 1) 0))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation)
            val session = SearchSession(listOf(component))

            val pending = component.prepareInitialization(session)
            var result: ComponentResult? = null
            while (result == null) result = pending.next()

            val conflict = assertIs<ComponentResult.Conflict>(result)
            val explanation = assertNotNull(conflict.explanation)
            assertEquals(emptyList(), explanation.literals.toList())
        }
    }

    @Test
    fun `check conflict returns compact CAD explanation excluding unrelated Booleans`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const y Real)
            (declare-const b0 Bool) (declare-const b1 Bool)
            (assert (and (=> b0 (= (+ (* x x) 1) 0)) (=> b1 (= y 2))))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation)
            val session = SearchSession(listOf(component))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertEquals(listOf(Lit.make(0, false)), assertNotNull(conflict.explanation).literals.toList())
            val leafCheck = assertIs<ComponentCheck.Infeasible>(component.check(session))
            assertEquals(listOf(Lit.make(0, false)), assertNotNull(leafCheck.explanation).literals.toList())
        }
    }

    @Test
    fun `compact conflict explanation lets SearchSession backjump over exponential Boolean branches`() {
        val dummyCount = 14
        val decls = (0 until dummyCount).joinToString(" ") { "(declare-const d$it Bool)" }
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) $decls (declare-const b0 Bool) (declare-const b1 Bool)
            (assert (and (=> b0 (= (+ (* x x) 1) 0)) (=> b1 (= (+ (* x x) 1) 0))))
        """.trimIndent())
        // Clause component requires (b0 or b1) while the polynomial component refutes b0 and b1 individually.
        val clauses = listOf(Clause(intArrayOf(Lit.make(dummyCount, true), Lit.make(dummyCount + 1, true))))
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation)
            val session = SearchSession(listOf(ClauseSearchComponent(clauses), component))
            assertIs<ComponentResult.Consistent>(session.initialize())

            val outcome = session.solve(
                numBoolVars = source.boolCount,
                params = SearchSolveParams(maxDecisions = 100L),
            )

            assertIs<SearchResult.Exhausted>(outcome)
        }
    }

    @Test
    fun `implied last assumption does not leak an arbitrary leaf decision into forced atoms`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const y Real) (declare-const z Real)
            (declare-const a Bool) (declare-const b Bool)
            (assert (and
                (=> a b)
                (=> a (and (> x 0) (> y 0)))
                (or (not (>= (* x y) 0)) (> z 0))))
        """.trimIndent())
        val arithmetic = PolynomialArithmetic()
        val normalized = PolynomialFormula.normalize(source.formula, arithmetic)
        val assumptions = normalized.conditionedAssumptions(
            PolynomialCondition(bools = mapOf(0 to true, 1 to true)),
            arithmetic,
        )

        val forced = assertIs<ForcedAssumptionState.Consistent>(assumptions.forcedAtomsWithAssumptions(arithmetic))

        assertEquals(2, forced.atoms.size)
    }

    @Test
    fun `CAD only conflict explanation excludes unrelated Booleans`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const y Real)
            (declare-const b0 Bool) (declare-const b1 Bool)
            (assert (and
                (=> b0 (= (+ (* (* x x) (* x x)) (* (- 2) (* x x)) 2) 0))
                (=> b1 (= y 2))))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation().use { invocation ->
            val component = PolynomialSearchComponent(service, invocation)
            val session = SearchSession(listOf(component))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertEquals(listOf(Lit.make(0, false)), assertNotNull(conflict.explanation).literals.toList())
        }
    }

    @Test
    fun `resumable backtrack slice pauses during polynomial prepareInitialization and charges theory work`() {
        val source = SmtLibPolynomial.parse("""
            (declare-const x Real) (declare-const y Real) (declare-const z Real)
            (assert (= (+ (* x x) (* y y) (* z z)) 1))
            (assert (= (+ (* x y) (* y z) (* z x)) 2))
        """.trimIndent())
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        val solver = BacktrackSolver(Problem(0, 0, emptyArray(), emptyArray()).bake())
        service.invocation().use { invocation ->
            val params = BacktrackParams(
                cancellation = ExecutionControl.workScheduled(),
                componentFactory = { listOf(PolynomialSearchComponent(service, invocation)) },
            )
            solver.resumableSolve(params).use { handle ->
                val first = handle.runSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 1L)
                assertNull(first)
                assertTrue(handle.work > 0L, "expected polynomial theory work to be charged to the backtrack slice")

                var verdict: SolveResult? = null
                while (verdict == null) {
                    verdict = handle.runSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 1_000L)
                }
                assertIs<SolveResult.Unsat>(verdict)
            }
        }
    }
}
