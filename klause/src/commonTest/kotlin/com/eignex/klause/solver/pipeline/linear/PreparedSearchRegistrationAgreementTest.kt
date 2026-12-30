package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.boundsUpTo
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.openBounds
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.execution.PreparedSearchRegistration
import com.eignex.klause.solver.execution.PreparedSearchRegistrations
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.ExecutionComponentDescriptor
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactAlgebraicRealValue
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealExpressionValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.TypedSearchValueKey
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PreparedSearchRegistrationAgreementTest {
    private fun freeReal(upper: Double) = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(upper))

    // One component per factor of [source]; the first owns its only numeric column and [ownedBools].
    private fun registrations(source: Problem, ownedBools: List<Int> = emptyList()) =
        source.factors.indices.map { index ->
            val fragment = source.withFactors(arrayOf(source.factors[index]))
            val owner = index == 0
            PreparedSearchRegistration(
                source,
                ExecutionComponentDescriptor(
                    "linear-$index",
                    ComponentResponsibility.COMPLETION,
                    listOf(index),
                    if (owner) List(source.numIntVars) { it } else emptyList(),
                    if (owner) List(source.numRealVars) { it } else emptyList(),
                    if (owner) ownedBools else emptyList(),
                ),
            ) { opening ->
                listOf(
                    opening.own(
                        ExactLiraSearchComponent(fragment) { assignment, model ->
                            if (owner && source.numIntVars > 0) {
                                model.contribute(SearchExactIntValue(SourceIntId(0)), assignment.ints[0])
                            } else if (owner) {
                                model.contribute(SearchExactRealValue(SourceRealId(0)), assignment.reals[0])
                            }
                        },
                    ),
                )
            }
        }

    private fun open(source: Problem, registrations: List<PreparedSearchRegistration>) =
        PreparedSearchRegistrations(source, registrations).openUnlimited()

    // The first of the two peers is the declared owner of the one real column.
    private fun solvePeers(source: Problem, peer: (index: Int) -> ExactLiraSearchComponent): SearchResult {
        val registrations = List(2) { index ->
            PreparedSearchRegistration(
                source,
                ExecutionComponentDescriptor(
                    "linear-$index", ComponentResponsibility.COMPLETION, emptyList(), emptyList(),
                    if (index == 0) listOf(0) else emptyList(),
                ),
            ) { opening -> listOf(opening.own(peer(index))) }
        }
        return open(source, registrations).use { search ->
            assertIs<ComponentResult.Consistent>(search.session.initialize())
            search.session.solve(0)
        }
    }

    // An integer just outside the range of Long on either side.
    private val wideIntegers = listOf("9223372036854775808", "-9223372036854775810").map(::parseBigInt)

    private fun adjacentRows(op: LinearOp, value: BigInt) = Problem(0, openBounds(), arrayOf(
        Linear(intArrayOf(0), arrayOf(BIG_ONE), op, value),
        Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, value + BIG_ONE),
    ))

    private fun checkZeroAfterRaise(update: (SearchSession) -> Unit = {}): ComponentCheck {
        val source = realProblem(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            intBounds = boundsUpTo(2),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(0.0),
        )
        return ExactLiraSearchComponent(source).use { component ->
            val session = SearchComponentSet(listOf(component)).session()
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.IntAtLeast(0, 1L)))
            assertIs<ComponentCheck.Feasible>(session.check())
            update(session)
            val point = AssembledSearchModel(
                mapOf(
                    SearchExactIntValue(SourceIntId(0)) to bigIntOf(0),
                    SearchExactRealValue(SourceRealId(0)) to BigFraction.ZERO,
                ),
            )
            component.checkSourceCoordinates(point, session)
        }
    }

    @Test
    fun `peer equality should condition the sole real coordinate owner`() {
        val source = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
        )

        open(source, registrations(source)).use { search ->
            assertIs<ComponentResult.Consistent>(search.session.initialize())
            val result = assertIs<SearchResult.Satisfied>(search.session.solve(0))

            assertEquals(BigFraction.ONE, result.model.valueOf(SearchExactRealValue(SourceRealId(0))))
        }
    }

    @Test
    fun `strict peer bounds should exclude the owner closure point`() {
        val source = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0, strict = true),
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(2.0),
        )

        open(source, registrations(source)).use { search ->
            assertIs<ComponentResult.Consistent>(search.session.initialize())
            val result = assertIs<SearchResult.Satisfied>(search.session.solve(0))
            val value = requireNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(0))))

            assertTrue(value > BigFraction.ONE && value <= BigFraction.ofLong(2))
        }
    }

    @Test
    fun `incompatible shared real equalities should refute the combined scope`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            Array(2) { index ->
                realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, index.toDouble())
            },
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )

        open(source, registrations(source)).use { search ->
            val result = search.session.initialize()

            assertIs<ComponentResult.Conflict>(result)
        }
    }

    @Test
    fun `wide integer completion should keep adjacent exact values`() {
        for (lower in wideIntegers) {
            val expected = lower + BIG_ONE
            val source = adjacentRows(LinearOp.GE, lower)

            open(source, registrations(source)).use { search ->
                assertIs<ComponentResult.Consistent>(search.session.initialize())
                val result = assertIs<SearchResult.Satisfied>(search.session.solve(0))

                assertEquals(expected, result.model.valueOf(SearchExactIntValue(SourceIntId(0))))
            }
        }
    }

    @Test
    fun `retracting a guard should remove its shared real condition`() {
        val source = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )

        open(source, registrations(source, ownedBools = listOf(0))).use { search ->
            assertIs<ComponentResult.Consistent>(search.session.initialize())
            assertIs<ComponentResult.Consistent>(search.session.push(SearchDecision.Bool(0)))
            assertIs<ComponentCheck.Feasible>(search.session.check())
            val first = search.session.model()

            search.session.popTo(0)
            assertIs<ComponentResult.Consistent>(search.session.push(SearchDecision.Bool(1)))
            assertIs<ComponentCheck.Feasible>(search.session.check())
            val value = requireNotNull(search.session.model().valueOf(SearchExactRealValue(SourceRealId(0))))

            assertTrue(value >= BigFraction.ZERO && value < BigFraction.ONE)
            assertTrue(requireNotNull(first.valueOf(SearchExactRealValue(SourceRealId(0)))) >= BigFraction.ONE)
        }
    }

    @Test
    fun `missing authoritative coordinates should stay indeterminate`() {
        val source = freeReal(1.0)

        val result = solvePeers(source) { ExactLiraSearchComponent(source) }

        assertIs<SearchResult.Indeterminate>(result)
    }

    @Test
    fun `peer should not replace the declared coordinate owner`() {
        val source = freeReal(1.0)

        val result = solvePeers(source) { index ->
            ExactLiraSearchComponent(source) { assignment, model ->
                if (index == 1) model.contribute(SearchExactRealValue(SourceRealId(0)), assignment.reals[0])
            }
        }

        assertIs<SearchResult.Indeterminate>(result)
    }

    @Test
    fun `rational peers should decline algebraic and symbolic authoritative coordinates`() {
        val source = freeReal(4.0)
        val arithmetic = AlgebraicArithmetic(PolynomialArithmetic())
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val coordinates: List<Map<TypedSearchValueKey<*>, Any>> = listOf(
            mapOf(SearchExactAlgebraicRealValue(SourceRealId(0)) to root),
            mapOf(SearchExactRealExpressionValue(SourceRealId(0)) to ExactRealValue(ExactRealExpression.Pi)),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchComponentSet(listOf(component)).session()
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentCheck.Feasible>(session.check())

            for (values in coordinates) {
                val result = component.checkSourceCoordinates(AssembledSearchModel(values), session)

                assertIs<ComponentCheck.Indeterminate>(result)
            }
        }
    }

    @Test
    fun `coordinate agreement should reject a point outside a published integer side`() {
        assertIs<ComponentCheck.Indeterminate>(checkZeroAfterRaise())
    }

    @Test
    fun `coordinate agreement should release a retracted published integer side`() {
        val result = checkZeroAfterRaise { session ->
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertIs<ComponentCheck.Feasible>(session.check())
        }

        assertIs<ComponentCheck.Feasible>(result)
    }

    @Test
    fun `coordinate checks should keep cancellation from the containing native meter`() {
        val source = freeReal(1.0)
        var armed = false
        var cancelled = false
        val stop = ExecutionControl({ cancelled }, WorkMeter { if (armed) cancelled = true })
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchComponentSet(listOf(component)).session(cancellation = stop)
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentCheck.Feasible>(session.check())
            val point = AssembledSearchModel(mapOf(SearchExactRealValue(SourceRealId(0)) to BigFraction.ZERO))
            armed = true

            val result = component.checkSourceCoordinates(point, session)

            assertTrue(cancelled)
            assertIs<ComponentCheck.Indeterminate>(result)
        }
    }

    @Test
    fun `source deductions should respect a predicate registered in reverse polarity`() {
        val template = SearchComponentSet(emptyList()).session(atoms = SearchAtomRegistry(0))
        val bound = requireNotNull(
            SourceBoundAtom.rationalSplit(
                template,
                listOf(SourceBoundTerm(SearchRealValue(0), BigFraction.ONE)),
                BigFraction.ONE,
            ),
        )
        val source = freeReal(1.0)
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchComponentSet(listOf(component)).session(atoms = SearchAtomRegistry(0))
            val reversed = requireNotNull(session.registerAtom(bound.negative.payload, bound.positive.payload))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.publish(SearchDecision.Theory(reversed.positive)))

            val result = component.shareSourcePredicates(session)

            assertIs<ComponentResult.Conflict>(result)
        }
    }

    @Test
    fun `adjacent wide integer equalities should conflict without narrowing`() {
        for (lower in wideIntegers) {
            val source = adjacentRows(LinearOp.EQ, lower)

            open(source, registrations(source)).use { search ->
                val result = search.session.initialize()

                assertIs<ComponentResult.Conflict>(result)
            }
        }
    }

    @Test
    fun `coordinate agreement should not publish one side of an undecided real disequality`() {
        for (target in listOf(5.0, 1.0)) {
            val source = realProblem(
                realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.NE, 3.0),
                realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, target),
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(10.0),
            )

            open(source, registrations(source)).use { search ->
                assertIs<ComponentResult.Consistent>(search.session.initialize())
                val result = assertIs<SearchResult.Satisfied>(search.session.solve(0))

                assertEquals(
                    BigFraction.ofLong(target.toLong()),
                    result.model.valueOf(SearchExactRealValue(SourceRealId(0))),
                )
            }
        }
    }

    @Test
    fun `coordinate agreement should not publish one side of an undecided integer disequality`() {
        for (target in listOf(5L, 1L)) {
            val source = Problem(
                0,
                boundsUpTo(10),
                arrayOf(
                    Linear(longArrayOf(1L), intArrayOf(0), LinearOp.NE, 3L),
                    Linear(longArrayOf(1L), intArrayOf(0), LinearOp.EQ, target),
                ),
            )

            open(source, registrations(source)).use { search ->
                assertIs<ComponentResult.Consistent>(search.session.initialize())
                val result = assertIs<SearchResult.Satisfied>(search.session.solve(0))

                assertEquals(bigIntOf(target), result.model.valueOf(SearchExactIntValue(SourceIntId(0))))
            }
        }
    }

    @Test
    fun `coordinate agreement should still refute a peer equality hitting a disequality point`() {
        val source = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.NE, 3.0),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 3.0),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )

        open(source, registrations(source)).use { search ->
            val initialized = search.session.initialize()
            val refuted = initialized is ComponentResult.Conflict || search.session.solve(0) is SearchResult.Exhausted

            assertTrue(refuted)
        }
    }
}
