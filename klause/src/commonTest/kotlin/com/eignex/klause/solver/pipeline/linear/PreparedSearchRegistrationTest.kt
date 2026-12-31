package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.inertProviders
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.execution.PlannedSearch
import com.eignex.klause.solver.execution.PreparedSearchRegistration
import com.eignex.klause.solver.execution.PreparedSearchRegistrations
import com.eignex.klause.solver.execution.SearchComponentOpening
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.ExecutionComponentDescriptor
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ClauseSearchComponent
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertSame

class PreparedSearchRegistrationTest {
    private class ClosingPeer(private val onClose: () -> Unit) : SearchComponent, AutoCloseable {
        override fun close() = onClose()
    }

    private fun booleanRegistration(
        source: Problem,
        name: String,
        booleans: List<Int> = emptyList(),
        factors: List<Int> = emptyList(),
        create: (SearchComponentOpening) -> List<SearchComponent>,
    ) = PreparedSearchRegistration(
        source,
        ExecutionComponentDescriptor(
            name, ComponentResponsibility.BOOLEAN, factors, emptyList(), emptyList(), booleans,
        ),
        create,
    )

    private fun PlannedSearch.startWith(literal: Int) {
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(literal)))
    }

    private fun guardedRealSearch(): PreparedSearchComponents {
        val source = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        return PreparedSearchComponents(source.componentPlan(), source, emptyMap())
            .also { it.prepareSource(ExecutionControl.Never) }
    }

    @Test
    fun `partial factory construction should release earlier peers and scratch resources`() {
        val source = Problem(0, 0, emptyArray(), emptyArray())
        val closed = ArrayList<String>()
        val primary = IllegalArgumentException("construction")
        val cleanup = IllegalStateException("scratch cleanup")
        val registrations = listOf(
            booleanRegistration(source, "first") { listOf(ClosingPeer { closed += "peer" }) },
            booleanRegistration(source, "second") { opening ->
                opening.own(
                    AutoCloseable {
                        closed += "scratch"
                        throw cleanup
                    },
                )
                throw primary
            },
        )
        val prepared = PreparedSearchRegistrations(source, registrations)

        val failure = assertFailsWith<IllegalArgumentException> {
            prepared.openUnlimited()
        }

        assertSame(primary, failure)
        assertSame(cleanup, failure.suppressedExceptions.single())
        assertEquals(listOf("scratch", "peer"), closed)
    }

    @Test
    fun `failed component installation should release each constructed peer once`() {
        val source = Problem(0, 0, emptyArray(), emptyArray())
        var closes = 0
        val peer = ClosingPeer { closes++ }
        val registration = booleanRegistration(source, "duplicate") { listOf(peer, peer) }
        val prepared = PreparedSearchRegistrations(source, listOf(registration))

        assertFailsWith<IllegalArgumentException> {
            prepared.openUnlimited()
        }

        assertEquals(1, closes)
    }

    @Test
    fun `planned search should close every installed peer in reverse order`() {
        val source = Problem(0, 0, emptyArray(), emptyArray())
        val closed = ArrayList<Int>()
        val registration = booleanRegistration(source, "peers") {
            List(2) { index -> ClosingPeer { closed += index } }
        }
        val search = PreparedSearchRegistrations(source, listOf(registration)).openUnlimited()

        search.close()
        search.close()

        assertEquals(listOf(1, 0), closed)
    }

    @Test
    fun `selected inert clause should be checked without reinstalling default deduction`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = inertProviders("The original clause is checked at the complete point.")
        val ownership = source.componentPlan(providers.prepare(source), preferFinite = true)
        val prepared = PreparedSearchComponents(ownership, source, emptyMap())

        for (value in listOf(false, true)) {
            prepared.open().use { search ->
                assertIs<ComponentResult.Consistent>(search.session.initialize())
                assertNull(search.session.boolValue(0))
                assertIs<ComponentResult.Consistent>(search.session.push(SearchDecision.Bool(Lit.make(0, value))))

                if (value) {
                    assertIs<ComponentCheck.Feasible>(search.session.check())
                } else {
                    assertIs<ComponentCheck.Infeasible>(search.session.check())
                }
            }
        }
    }

    @Test
    fun `prepared openings should keep mutable custom deduction private`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 1))))
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                PropagationProjection(PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.EXACT) {
                    object : Propagator {
                        private var owner: PropagationState? = null
                        override fun propagate(state: PropagationState, factorId: Int): Boolean {
                            if (owner == null) owner = state
                            check(owner === state) { "mutable deduction belongs to one live state" }
                            return true
                        }
                    }
                }
            },
        )
        val ownership = source.componentPlan(providers.prepare(source), preferFinite = true)
        val prepared = PreparedSearchComponents(ownership, source, emptyMap())

        prepared.open().use { first ->
            first.startWith(0)
            prepared.open().use { sibling ->
                sibling.startWith(1)
                assertIs<ComponentCheck.Feasible>(sibling.session.check())
            }

            assertIs<ComponentCheck.Feasible>(first.session.check())
            assertEquals(true, first.session.boolValue(0))
        }
    }

    @Test
    fun `registered Boolean peers should enforce all source clauses`() {
        val source = boolProblem(2, Clause(intArrayOf(0, 2)), Clause(intArrayOf(1, 2)))
        val registrations = source.factors.indices.map { factor ->
            booleanRegistration(
                source, "clauses-$factor", if (factor == 0) listOf(0, 1) else emptyList(), listOf(factor),
            ) { listOf(ClauseSearchComponent(listOf(source.factors[factor] as Clause))) }
        }
        val plan = PreparedSourcePlan(
            source, PreparedExecution.FiniteLinear(source, source.componentPlan()),
            registrations.map { it.descriptor }, source.numBoolVars, 0, 0,
        )
        val prepared = PreparedSearchRegistrations(source, registrations, plan)

        prepared.openUnlimited().use { search ->
            assertIs<ComponentResult.Consistent>(search.session.initialize())
            val result = assertIs<SearchResult.Satisfied>(search.session.solve(2))

            assertEquals(true, result.model.valueOf(SearchBoolValue(1)))
        }
    }

    @Test
    fun `prepared Boolean openings should isolate asserted levels`() {
        val source = Problem(numBoolVars = 1, numIntVars = 0, intDomains = emptyArray(), factors = emptyArray())
        val registration = booleanRegistration(source, "boolean", booleans = listOf(0)) {
            listOf(ClauseSearchComponent(emptyList()))
        }
        val prepared = PreparedSearchRegistrations(source, listOf(registration))

        prepared.openUnlimited().use { first ->
            first.startWith(0)
            prepared.openUnlimited().use { sibling ->
                sibling.startWith(1)

                assertEquals(true, first.session.boolValue(0))
                assertEquals(false, sibling.session.boolValue(0))
            }
        }
    }

    @Test
    fun `prepared exact openings should isolate cached outcomes`() {
        val prepared = guardedRealSearch()
        val coordinate = SearchExactRealValue(SourceRealId(0))

        prepared.open().use { first ->
            first.startWith(0)
            assertIs<ComponentCheck.Feasible>(first.session.check())
            prepared.open().use { sibling ->
                sibling.startWith(1)
                assertIs<ComponentCheck.Feasible>(sibling.session.check())

                assertNotEquals(BigFraction.ONE, sibling.session.model().valueOf(coordinate))
            }
            assertIs<ComponentCheck.Feasible>(first.session.check())
            assertEquals(BigFraction.ONE, first.session.model().valueOf(coordinate))
        }
    }

    @Test
    fun `published exact coordinates should outlive their producer`() {
        val prepared = guardedRealSearch()

        val published = prepared.open().use { search ->
            search.startWith(0)
            assertIs<ComponentCheck.Feasible>(search.session.check())
            search.session.model()
        }

        assertEquals(BigFraction.ONE, published.valueOf(SearchExactRealValue(SourceRealId(0))))
    }

    @Test
    fun `unplanned registrations should reject overlapping contiguous factor ownership`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
        )

        assertFailsWith<IllegalArgumentException> {
            PreparedSearchRegistrations(
                source,
                listOf(
                    booleanRegistration(source, "a", booleans = listOf(0, 1), factors = listOf(0, 1)) {
                        listOf(ClauseSearchComponent(emptyList()))
                    },
                    booleanRegistration(source, "b", booleans = listOf(2), factors = listOf(1, 2)) {
                        listOf(ClauseSearchComponent(emptyList()))
                    },
                ),
            )
        }
        PreparedSearchRegistrations(
            source,
            listOf(
                booleanRegistration(source, "a", booleans = listOf(0, 1), factors = listOf(0, 1)) {
                    listOf(ClauseSearchComponent(emptyList()))
                },
                booleanRegistration(source, "b", booleans = listOf(2), factors = listOf(2)) {
                    listOf(ClauseSearchComponent(emptyList()))
                },
            ),
        )
    }

    @Test
    fun `unplanned registrations should reject overlapping sparse coordinate ownership`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
        )

        assertFailsWith<IllegalArgumentException> {
            PreparedSearchRegistrations(
                source,
                listOf(
                    booleanRegistration(source, "a", booleans = listOf(0, 2), factors = listOf(0, 2)) {
                        listOf(ClauseSearchComponent(emptyList()))
                    },
                    booleanRegistration(source, "b", booleans = listOf(2), factors = listOf(1)) {
                        listOf(ClauseSearchComponent(emptyList()))
                    },
                ),
            )
        }
        PreparedSearchRegistrations(
            source,
            listOf(
                booleanRegistration(source, "a", booleans = listOf(0, 2), factors = listOf(0, 2)) {
                    listOf(ClauseSearchComponent(emptyList()))
                },
                booleanRegistration(source, "b", booleans = listOf(1), factors = listOf(1)) {
                    listOf(ClauseSearchComponent(emptyList()))
                },
            ),
        )
    }

    @Test
    fun `unplanned registrations should reject out-of-range factor ownership`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
        )

        assertFailsWith<IllegalArgumentException> {
            PreparedSearchRegistrations(
                source,
                listOf(
                    booleanRegistration(source, "a", booleans = listOf(0, 1, 2), factors = listOf(0, 3)) {
                        listOf(ClauseSearchComponent(emptyList()))
                    },
                ),
            )
        }
        PreparedSearchRegistrations(
            source,
            listOf(
                booleanRegistration(source, "a", booleans = listOf(0, 1, 2), factors = listOf(0, 2)) {
                    listOf(ClauseSearchComponent(emptyList()))
                },
            ),
        )
    }
}
