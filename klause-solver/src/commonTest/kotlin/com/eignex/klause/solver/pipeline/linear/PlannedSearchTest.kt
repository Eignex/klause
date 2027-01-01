package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.boundsUpTo
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.CpIntId
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.plan.FactorOwner
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.search.BooleanSearchResult
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class PlannedSearchTest {

    @Test
    fun `planned pure real search should use the shared Boolean engine`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 2.0),
            numBoolVars = 1,
            intBounds = boundsUpTo(),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(3.0),
        )

        val planned = model.componentPlan().search(model, emptyMap())

        assertIs<ComponentResult.Consistent>(planned.session.initialize())
        val result = assertIs<BooleanSearchResult.Satisfied>(planned.session.solveBoolean(1))

        assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(0))))
    }

    @Test
    fun `shared engine should branch a finite global constraint and assemble its model`() {
        val model = Problem(0, boundsUpTo(3, 3),
            arrayOf(AllDifferent(intArrayOf(0, 1))))
        val planned = model.componentPlan().search(model, mapOf(0 to IntDomain(0, 3), 1 to IntDomain(0, 3)))

        assertIs<ComponentResult.Consistent>(planned.session.initialize())
        val result = assertIs<SearchResult.Satisfied>(planned.session.solve(0))

        val sample = checkNotNull(result.model.valueOf(checkNotNull(planned.cp).assignmentKey))
        assertEquals(0L, sample.ints[0])
        assertEquals(bigIntOf(0), result.model.valueOf(SearchExactIntValue(SourceIntId(0))))
    }

    @Test
    fun `shared engine should combine CP branching with a symbolic theory`() {
        val model = openMiddleColumn(upper = 4)
        val planned = model.componentPlan().search(model, mapOf(0 to IntDomain(0, 3), 2 to IntDomain(0, 3)))

        assertIs<ComponentResult.Consistent>(planned.session.initialize())

        val result = assertIs<SearchResult.Satisfied>(planned.session.solve(0))

        assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(1))))
        val projection = model.componentPlan().cpProjection(model, mapOf(0 to IntDomain(0, 3), 2 to IntDomain(0, 3)))
        assertEquals(CpIntId(1), projection.cpId(SourceIntId(2)))
        assertEquals(SourceIntId(2), projection.sourceId(CpIntId(1)))
        assertNull(projection.cpId(SourceIntId(1)))
    }

    // Two finite columns that have to differ around an open column with a row that keeps it at most `upper`.
    private fun openMiddleColumn(upper: Int) = Problem(0, boundsUpTo(3, null, 3), arrayOf(
        AllDifferent(intArrayOf(0, 2)),
        Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, upper),
    ))

    @Test
    fun `hybrid theory rows should receive CP-owned values through the shared trail`() {
        val model = Problem(0, boundsUpTo(1, 1, null), arrayOf(
            AllDifferent(intArrayOf(0, 1)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 2), intArrayOf(0, 2), LinearOp.EQ, 1),
        ))
        val plan = model.componentPlan()
        val planned = plan.search(model, mapOf(0 to IntDomain(0, 1), 1 to IntDomain(0, 1)))

        assertEquals(FactorOwner.CP, plan.factorOwner(0))
        assertEquals(FactorOwner.CP, plan.factorOwner(1))
        assertEquals(true, plan.factorEncoded(1))
        assertEquals(FactorOwner.THEORY, plan.factorOwner(2))

        assertIs<ComponentResult.Consistent>(planned.session.initialize())

        assertIs<SearchResult.Exhausted>(planned.session.solve(0))
    }

    @Test
    fun `hybrid QF LIRA rows should receive CP-owned values through the shared trail`() {
        val model = realProblem(
            AllDifferent(intArrayOf(0, 1)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 1), longArrayOf(1, 1), null, null),
        )
        val planned = model.componentPlan().search(
            model,
            mapOf(0 to IntDomain(0, 1), 1 to IntDomain(1, 1)),
        )

        assertIs<ComponentResult.Conflict>(planned.session.initialize())
    }

    @Test
    fun `unconditional difference root bounds should expose a hybrid root conflict`() {
        val model = differenceHybridFixture(fixZAtSeven = true)
        val planned = model.componentPlan().search(model, differenceHybridDomains())

        assertIs<ComponentResult.Conflict>(planned.session.initialize())
    }

    @Test
    fun `an interrupted root should retain its prepared propagation projection`() {
        val source = requireNotNull(differenceHybridFixture().prepareExecutionPlan().prepareConditionedLinearQuery())
        val model = requireNotNull(source.model)
        val plan = requireNotNull(source.componentPlan)
        val prepared = PreparedSearchComponents(plan, model, plan.cpSourceDomains(model))
        var stopped = false
        val interrupted = prepared.open(cancellation = ExecutionControl { stopped })
        val projection = requireNotNull(interrupted.cp).session.projection
        stopped = true
        interrupted.use {
            assertIs<ComponentResult.Indeterminate>(it.session.initialize())
        }

        prepared.open().use { sibling ->
            assertIs<ComponentResult.Consistent>(sibling.session.initialize())

            assertSame(projection, requireNotNull(sibling.cp).session.projection)
            assertIs<SearchResult.Satisfied>(sibling.session.solve(1))
        }
    }

    @Test
    fun `a stop should end the finite projection of the components being built`() {
        val source = requireNotNull(differenceHybridFixture().prepareExecutionPlan().prepareConditionedLinearQuery())
        val domains = requireNotNull(source.componentPlan).cpSourceDomains(requireNotNull(source.model))
        var polls = 0

        assertNull(PreparedSearchComponents.within(source, domains, ExecutionControl { ++polls > 1 }))
    }

    @Test
    fun `prepared component sources should create independent mutable trails`() {
        val model = differenceHybridFixture()
        val prepared = PreparedSearchComponents(model.componentPlan(), model, differenceHybridDomains())

        prepared.open().use { first ->
            assertIs<ComponentResult.Consistent>(first.session.initialize())
            assertIs<ComponentResult.Consistent>(first.session.push(SearchDecision.IntEqual(HYBRID_Z, 3L)))
            prepared.open().use { sibling ->
                assertIs<ComponentResult.Consistent>(sibling.session.initialize())

                assertEquals(0L, sibling.session.intLowerBound(HYBRID_Z))
                assertEquals(7L, sibling.session.intUpperBound(HYBRID_Z))
            }
        }
    }

    @Test
    fun `open linear search should refute fixed real element contradiction during initialization`() {
        val model = realProblem(
            Clause(intArrayOf(Lit.make(0, true))),
            Linear.reified(Lit.make(0, true), longArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
            Element.real(0, 2, intArrayOf(1, 0), indexOffset = 0),
            Linear.exact(
                intArrayOf(Term.ofRealVar(2), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                LinearOp.LE,
                BigFraction.ZERO,
                strict = true,
            ),
            numBoolVars = 1,
            intBounds = boundsUpTo(1),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val plan = model.componentPlan()

        plan.search(model, plan.cpSourceDomains(model)).use { planned ->
            assertIs<ComponentResult.Conflict>(planned.session.initialize())
        }
    }

    private fun differenceHybridDomains(): Map<Int, IntDomain> =
        mapOf(HYBRID_X to IntDomain(0, 7), HYBRID_Z to IntDomain(0, 7))

    private fun differenceHybridFixture(fixZAtSeven: Boolean = false): Problem {
        val openLower = Bits(4).also { it.set(HYBRID_Y) }
        val openUpper = Bits(4).also { it.set(HYBRID_Y) }
        val factors = ArrayList<Factor>().apply {
            add(Clause(intArrayOf(Lit.make(0, true))))
            add(Linear(intArrayOf(1), intArrayOf(HYBRID_X), LinearOp.GE, 0))
            add(Linear(intArrayOf(1), intArrayOf(HYBRID_X), LinearOp.LE, 7))
            add(Linear(intArrayOf(1), intArrayOf(HYBRID_Z), LinearOp.GE, 0))
            add(Linear(intArrayOf(1), intArrayOf(HYBRID_Z), LinearOp.LE, 7))
            add(NValue(3, intArrayOf(HYBRID_X, HYBRID_Z)))
            add(Linear(intArrayOf(1), intArrayOf(HYBRID_Y), LinearOp.EQ, 0))
            add(Linear(intArrayOf(1, -1), intArrayOf(HYBRID_X, HYBRID_Y), LinearOp.EQ, 7))
            if (fixZAtSeven) add(Linear(intArrayOf(1), intArrayOf(HYBRID_Z), LinearOp.EQ, 7))
        }
        return Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(0, 0, 0, 2),
                longArrayOf(7, 7, 0, 2),
                openLower,
                openUpper,
            ),
            factors = factors.toTypedArray(),
        )
    }

    private companion object {
        const val HYBRID_X = 0
        const val HYBRID_Z = 1
        const val HYBRID_Y = 2
    }

    @Test
    fun `planned search should enforce source cardinalities kept by their finite owner`() {
        for (minimum in listOf(0, 1)) {
            val source = realProblem(
                Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), minimum, 1),
                reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
                numBoolVars = 3,
                intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(0.0),
            )
            val plan = source.componentPlan()
            assertEquals(FactorOwner.CP, plan.factorOwner(0))
            plan.search(source, emptyMap()).use { planned ->
                assertIs<ComponentResult.Consistent>(planned.session.initialize())
                val result = assertIs<SearchResult.Satisfied>(
                    planned.session.solve(3, SearchSolveParams(maxDecisions = 3)),
                )
                assertEquals(true, result.model.valueOf(SearchBoolValue(0)))
                assertEquals(false, result.model.valueOf(SearchBoolValue(1)))
                assertEquals(false, result.model.valueOf(SearchBoolValue(2)))
                assertEquals(BigFraction.ZERO, result.model.valueOf(SearchExactRealValue(SourceRealId(0))))
            }
        }
    }
}
