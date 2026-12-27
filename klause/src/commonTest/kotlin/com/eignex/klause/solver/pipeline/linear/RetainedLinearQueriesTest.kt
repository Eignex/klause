package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.PlannedSearch
import com.eignex.klause.solver.execution.PreparedSearchRegistration
import com.eignex.klause.solver.execution.PreparedSearchRegistrations
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.neighborhood.pinned
import com.eignex.klause.solver.neighborhood.unrestricted
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.ExecutionComponentDescriptor
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class RetainedLinearQueriesTest {
    private fun plannedQueries(
        model: Problem,
        params: TheoryParams = TheoryParams(),
        maxChecks: Long = Long.MAX_VALUE,
    ): RetainedLinearQueries {
        val plan = model.componentPlan()
        return RetainedLinearQueries(model, params, null) { stop, _ ->
            plan.search(model, plan.cpSourceDomains(model), maxChecks, stop)
        }
    }

    private fun Problem.registered(name: String, components: () -> List<SearchComponent>): PreparedSearchRegistrations {
        val descriptor = ExecutionComponentDescriptor(
            name, ComponentResponsibility.BOOLEAN, emptyList(), emptyList(), emptyList(),
        )
        return PreparedSearchRegistrations(this, listOf(PreparedSearchRegistration(this, descriptor) { components() }))
    }

    private fun PreparedSearchRegistrations.openWithin(stop: ExecutionControl): PlannedSearch =
        open(Long.MAX_VALUE, stop, SearchLearnedDbParams(), null, null)

    @Test
    fun `point checking should debit and retain its containing work allowance`() {
        val model = Problem(0, 0, emptyArray(), arrayOf(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofLong(2)),
                LinearOp.EQ, BigFraction.ONE)),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        var charged = 0L
        var limit = Long.MAX_VALUE
        val stop = ExecutionControl(Cancellation { charged >= limit }, WorkMeter { charged += it })
        val queries = plannedQueries(model)
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.5),
            exactReals = listOf(BigFraction.ofLong(2).reciprocal()))

        queries.use {
            assertIs<Verification.Accepted<*, *>>(it.checkPoint(point, stop))
            assertTrue(charged > 1)
            limit = charged

            assertIs<Verification.Indeterminate>(it.checkPoint(point, stop))
        }
    }

    @Test
    fun `point checking should fix original Boolean integer and rational coordinates together`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val model = Problem(1, 1, arrayOf(IntDomain(0, 1)), arrayOf(Clause(intArrayOf(0)),
            Linear.exact(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ofLong(-3)), LinearOp.EQ, BigFraction.ZERO)),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val queries = plannedQueries(model)
        val point = Sample(booleanArrayOf(true), longArrayOf(1), doubleArrayOf(third.toDouble()),
            exactReals = listOf(third))

        val checked = queries.use { it.checkPoint(point, ExecutionControl.Never) }

        assertIs<Verification.Accepted<*, *>>(checked)
    }

    @Test
    fun `point checking should reject individually feasible coordinates without a common completion`() {
        val model = Problem(0, 1, arrayOf(IntDomain(0, 1)), arrayOf(
            Linear.exact(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE), LinearOp.EQ, BigFraction.ZERO)),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val queries = plannedQueries(model)
        val point = Sample(booleanArrayOf(), longArrayOf(1), doubleArrayOf(0.0), exactReals = listOf(BigFraction.ZERO))

        val checked = queries.use { it.checkPoint(point, ExecutionControl.Never) }

        assertIs<Verification.Rejected>(checked)
    }

    @Test
    fun `a refuted point should not constrain a sibling source point`() {
        val model = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val queries = plannedQueries(model)

        queries.use {
            assertIs<Verification.Rejected>(it.checkPoint(Sample(booleanArrayOf(false), longArrayOf()),
                ExecutionControl.Never))
            assertIs<Verification.Accepted<*, *>>(it.checkPoint(Sample(booleanArrayOf(true), longArrayOf()),
                ExecutionControl.Never))
        }
    }

    @Test
    fun `point checking should not renew its native check allowance`() {
        val model = Problem(0, 0, emptyArray(), emptyArray())
        val queries = plannedQueries(model, TheoryParams(maxLeaves = 1), maxChecks = 1)
        val point = Sample(booleanArrayOf(), longArrayOf())

        queries.use {
            assertIs<Verification.Accepted<*, *>>(it.checkPoint(point, ExecutionControl.Never))
            assertIs<Verification.Indeterminate>(it.checkPoint(point, ExecutionControl.Never))
        }
    }

    @Test
    fun `cancelled point checking should withhold acceptance`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        val queries = plannedQueries(model)

        val checked = queries.use {
            it.checkPoint(Sample(booleanArrayOf(false), longArrayOf()), ExecutionControl { true })
        }

        assertIs<Verification.Indeterminate>(checked)
    }

    @Test
    fun `unpinned retained query should select its prepared component preference`() {
        val model = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.EQ, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.LE, 0.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(0.0, 0.0),
        )
        val plan = model.componentPlan()
        val queries = RetainedLinearQueries(model, TheoryParams(), null) { stop, state ->
            plan.search(model, emptyMap(), Long.MAX_VALUE, stop, SearchLearnedDbParams(), state.smt)
        }

        queries.use {
            val result = it.check(unrestricted, ExecutionControl.Never)

            assertEquals(true, assertIs<ExactNeighborhoodResult.Witness>(result).sample.boolValue(0))
            assertEquals(1L, it.stats.openHints.componentSelections)
        }
    }

    @Test
    fun `retained query should search the complement of a refuted component preference`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        val checked = ArrayList<Boolean>()
        val component = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck {
                val value = requireNotNull(context.boolValue(0))
                checked += value
                return if (value) ComponentCheck.Infeasible() else ComponentCheck.Feasible
            }
        }
        val queries = RetainedLinearQueries(model, TheoryParams(), null) { _, _ ->
            PlannedSearch(SearchSession(listOf(component)), emptyList(), emptyList(),
                SearchInvocationResources(),
                SearchCandidateHints { true })
        }

        queries.use {
            val result = it.check(unrestricted, ExecutionControl.Never)

            assertEquals(false, assertIs<ExactNeighborhoodResult.Witness>(result).sample.boolValue(0))
            assertEquals(listOf(true, false), checked)
        }
    }

    @Test
    fun `fully pinned retained query should not consult component preferences`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        val queries = RetainedLinearQueries(model, TheoryParams(), null) { _, _ ->
            PlannedSearch(SearchSession(emptyList()), emptyList(), emptyList(),
                SearchInvocationResources(),
                SearchCandidateHints { error("a pinned Boolean has no split") })
        }

        queries.use {
            val condition = ExactNeighborhoodCondition(mapOf(0 to false), emptyMap(), emptyMap())
            val result = it.check(condition, ExecutionControl.Never)

            assertEquals(false, assertIs<ExactNeighborhoodResult.Witness>(result).sample.boolValue(0))
            assertEquals(0L, it.stats.openHints.componentConsultations)
        }
    }

    @Test
    fun `retained component preferences should not outlive a query point or owner`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        lateinit var search: PlannedSearch
        var live = false
        val component = object : SearchComponent, AutoCloseable {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                live = true
                return ComponentResult.Consistent
            }
            override fun retract(decisionLevel: Int) {
                live = false
            }
            override fun close() {
                live = false
            }
        }
        val resources = SearchInvocationResources().apply { ownComponent(component) }
        val queries = RetainedLinearQueries(model, TheoryParams(), null) { stop, _ ->
            PlannedSearch(SearchSession(listOf(component)), emptyList(), emptyList(),
                resources,
                SearchCandidateHints { true.takeIf { live && !stop() } }).also { search = it }
        }
        assertIs<ExactNeighborhoodResult.Witness>(queries.check(unrestricted, ExecutionControl.Never))

        assertNull(search.candidateHints.preferredBool(0))
        assertIs<ExactNeighborhoodResult.Undecided>(queries.check(unrestricted, ExecutionControl { true }))
        assertIs<ExactNeighborhoodResult.Witness>(queries.check(unrestricted, ExecutionControl.Never))
        queries.close()

        assertNull(search.candidateHints.preferredBool(0))
        assertEquals(2L, queries.stats.openHints.componentSelections)
    }

    @Test
    fun `retained queries should not renew their containing node allowance`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        val budget = NodeBudget(1)
        val queries = plannedQueries(model, TheoryParams(nodeBudget = budget))

        queries.use {
            assertIs<ExactNeighborhoodResult.Witness>(it.check(unrestricted, ExecutionControl.Never))
            assertIs<ExactNeighborhoodResult.Undecided>(it.check(unrestricted, ExecutionControl.Never))

            assertEquals(1L, budget.spent)
        }
    }

    @Test
    fun `generated center preparation should preserve cancellation and one root opening`() {
        val source = Problem(1, 0, emptyArray(), emptyArray())
        var openings = 0
        val prepared = source.registered("root") {
            openings++
            listOf(object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult = context.publish(Lit.make(0, true))
            })
        }
        val queries = RetainedLinearQueries(source, TheoryParams(), null) { stop, _ ->
            prepared.openWithin(stop)
        }

        queries.use {
            assertFalse(it.prepareBooleanCenter(ExecutionControl { true }))
            assertEquals(0, openings)
            assertTrue(it.prepareBooleanCenter(ExecutionControl.Never))
            assertTrue(it.prepareBooleanCenter(ExecutionControl.Never))

            assertEquals(1, openings)
            assertEquals(true, it.rootBooleanValue(0))
            assertEquals(0L, it.work)
        }
    }

    @Test
    fun `a source decline should exhaust retained queries without reopening the source`() {
        val source = Problem(1, 0, emptyArray(), emptyArray())
        val prepared = source.registered("root") {
            listOf(object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult = ComponentResult.Indeterminate
            })
        }
        val declines = listOf<(ExecutionControl) -> PlannedSearch?>(
            { stop -> prepared.openWithin(stop) },
            { null },
        )
        for (decline in declines) {
            var openings = 0
            val queries = RetainedLinearQueries(source, TheoryParams(), null) { stop, _ ->
                openings++
                decline(stop)
            }

            queries.use {
                assertFalse(it.prepareBooleanCenter(ExecutionControl.Never))
                val result = it.check(unrestricted, ExecutionControl.Never)

                assertEquals(ExactNeighborhoodResult.Undecided, result)
                assertTrue(it.declined)
                assertTrue(it.exhausted)
                assertEquals(1, openings)
            }
        }
    }

    @Test
    fun `a source preparation stopped by its token should leave retained queries reopenable`() {
        val source = Problem(1, 0, emptyArray(), emptyArray())
        var stopped = false
        val queries = RetainedLinearQueries(source, TheoryParams(), null) { _, _ ->
            stopped = true
            null
        }

        queries.use {
            assertFalse(it.prepareBooleanCenter(ExecutionControl { stopped }))

            assertFalse(it.declined)
            assertFalse(it.exhausted)
        }
    }

    @Test
    fun `failed root initialization should preserve its failure and release every peer`() {
        val source = Problem(0, 0, emptyArray(), emptyArray())
        val primary = IllegalArgumentException("initialization")
        val cleanup = IllegalStateException("cleanup")
        val closed = ArrayList<Int>()
        val prepared = source.registered("peers") {
            List(2) { index ->
                object : SearchComponent, AutoCloseable {
                    override fun initialize(context: SearchContext): ComponentResult = throw primary
                    override fun close() {
                        closed += index
                        if (index == 1) throw cleanup
                    }
                }
            }
        }
        val queries = RetainedLinearQueries(source, TheoryParams(), null) { stop, _ ->
            prepared.openWithin(stop)
        }

        val failure = assertFailsWith<IllegalArgumentException> {
            queries.check(unrestricted, ExecutionControl.Never)
        }
        queries.close()

        assertSame(primary, failure)
        assertSame(cleanup, failure.suppressedExceptions.single())
        assertEquals(listOf(1, 0), closed)
    }

    @Test
    fun `refuted bound should leave a sibling exact source witness available`() {
        val model = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val queries = plannedQueries(model)

        queries.use {
            val atMostZero = ExactNeighborhoodCondition(emptyMap(), emptyMap(), mapOf(0 to BigFraction.ZERO))
            assertIs<ExactNeighborhoodResult.Refuted>(it.check(atMostZero, ExecutionControl.Never))
            val result = it.check(unrestricted, ExecutionControl.Never)

            val sample = assertIs<ExactNeighborhoodResult.Witness>(result).sample
            assertEquals("1/3", sample.exactReals?.single().toString())
        }
    }

    @Test
    fun `incomplete query should leave no sibling bounds`() {
        val model = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val queries = plannedQueries(model)
        val huge = BigFraction.of(parseBigInt("1" + "0".repeat(1300)), BIG_ONE)

        queries.use {
            assertIs<ExactNeighborhoodResult.Witness>(
                it.check(ExactNeighborhoodCondition(emptyMap(), emptyMap(), mapOf(0 to huge)), ExecutionControl.Never),
            )
            var spent = 0L
            val tightWork = ExecutionControl({ spent >= 10L }, WorkMeter { spent += it })
            for ((condition, stop) in listOf(
                ExactNeighborhoodCondition(emptyMap(), mapOf(0 to BigFraction.ONE), mapOf(0 to huge)) to tightWork,
                ExactNeighborhoodCondition(emptyMap(), mapOf(0 to BigFraction.ONE), emptyMap()) to
                    ExecutionControl { true },
            )) {
                assertIs<ExactNeighborhoodResult.Undecided>(it.check(condition, stop))
                val result = it.check(pinned(0 to BigFraction.ZERO), ExecutionControl.Never)

                val sample = assertIs<ExactNeighborhoodResult.Witness>(result).sample
                assertEquals(BigFraction.ZERO, sample.exactReals?.single())
            }
        }
    }
}
