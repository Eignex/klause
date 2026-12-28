package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactBasisLimits
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.pipeline.linear.theory
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QfLiraSolverLpTest {
    @Test
    fun `a compatible mixed guard should complete without another numerical query`() {
        var unavailable = false
        val factory = TrackingLpFactory { solver, allowance ->
            check(!unavailable) { "numerical repair is unavailable" }
            solver.resolveBounds(allowance)
        }
        val source = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 4.0),
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(4), null, null),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(4.0),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(factory))
            val session = startedSession(1, component)
            unavailable = true

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertEquals(BigFraction.of(point.ints.single(), BIG_ONE), point.reals.single())
        }
    }

    @Test
    fun `mixed point reuse should repair changed integer bounds`() {
        val source = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 4.0),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(4), null, null),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(4.0),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = startedSession(2, component, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(point.ints.single() >= BIG_ONE)
            assertEquals(BigFraction.of(point.ints.single(), BIG_ONE), point.reals.single())
        }
    }

    @Test
    fun `complete traversal should resolve a disequality before reusing its point`() {
        val factor = reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, -2.5).withRows(
            TaggedLinearRow(
                intArrayOf(Term.ofRealVar(0)),
                RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(1.0)), -2.5, false),
                LinearOp.EQ, activator = 0,
            ),
        )
        val source = Problem(1, 0, emptyArray(), arrayOf(factor), numRealVars = 1,
            realLower = doubleArrayOf(0.125), realUpper = doubleArrayOf(0.125))
        ExactLiraSearchComponent(source).use { component ->
            component.observeCompleteTraversal()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            session.initialize()

            session.push(SearchDecision.Bool(Lit.make(0, false)))
            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val value = assertNotNull(result.model.valueOf(component.assignmentKey)).reals.single()
            assertEquals(BigFraction.ofLong(8).reciprocal(), value)
        }
    }

    @Test
    fun `production ownership should close on initialization conflict terminal decline and solve exception`() {
        for (scenario in listOf("conflict", "decline", "exception")) {
            val factory = TrackingLpFactory { solver, allowance ->
                if (scenario == "exception") error("injected source solve failure")
                solver.resolveBounds(allowance)
            }
            val source = realProblem(
                Linear(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(2.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = if (scenario == "conflict") 3.0 else 1.0,
                ),
                intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(0.0),
            )
            source.componentPlan().search(source, emptyMap()).use { planned ->
                val component = assertIs<ExactLiraSearchComponent>(planned.theory)
                component.solveWith(LpSolveContext(factory))
                when (scenario) {
                    "conflict" -> assertIs<ComponentResult.Conflict>(planned.session.initialize())

                    "exception" -> assertFailsWith<IllegalStateException> { planned.session.initialize() }

                    else -> {
                        assertIs<ComponentResult.Consistent>(planned.session.initialize())
                        assertIs<SearchResult.Indeterminate>(
                            planned.session.solve(0, SearchSolveParams(maxDecisions = 0)),
                        )
                        assertNull(planned.session.model().valueOf(component.assignmentKey))
                    }
                }
            }
            val expected = if (scenario == "conflict") 0 else 1
            assertEquals(expected, factory.created, scenario)
            assertEquals(expected, factory.closed, scenario)
        }
    }

    @Test
    fun `a cancelled completed float package should be withheld and its owner closed once`() {
        var stopped = false
        val factory = TrackingLpFactory { solver, allowance -> solver.resolveBounds(allowance).also { stopped = true } }
        ExactLiraSearchComponent(halfIntegerSource()).use { component ->
            component.solveWith(LpSolveContext(factory))
            val session = SearchSession(
                listOf(component),
                cancellation = ExecutionControl { stopped },
                atoms = SearchAtomRegistry(0),
            )
            assertIs<ComponentResult.Indeterminate>(session.initialize())
            assertIs<ComponentCheck.Indeterminate>(session.check())
            assertNull(session.model().valueOf(component.assignmentKey))
        }
        assertEquals(1, factory.created)
        assertEquals(1, factory.closed)
    }

    @Test
    fun `cancellation should invalidate an earlier feasible complete check`() {
        var stopped = false
        ExactLiraSearchComponent(halfIntegerSource()).use { component ->
            val session = SearchSession(
                listOf(component),
                cancellation = ExecutionControl { stopped },
                atoms = SearchAtomRegistry(0),
            )
            session.initialize()
            val solved = assertIs<SearchResult.Satisfied>(session.solve(0))
            val original = assertNotNull(solved.model.valueOf(component.assignmentKey)).ints.single()
            assertEquals(bigIntOf(0), original)
            stopped = true
            assertIs<ComponentCheck.Indeterminate>(session.check())
            assertNull(session.model().valueOf(component.assignmentKey))
            stopped = false
            assertIs<ComponentCheck.Feasible>(session.check())
            val restored = assertNotNull(session.model().valueOf(component.assignmentKey)).ints.single()
            assertEquals(bigIntOf(0), restored)
        }
    }

    @Test
    fun `closed real and integer leaves should not bypass withheld shared proofs`() {
        for (integer in listOf(false, true)) {
            val source = if (integer) {
                intProblem(
                    IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(2), null, null),
                    Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 1L),
                )
            } else {
                realProblem(
                    realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
                    intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                    realLower = doubleArrayOf(0.0),
                    realUpper = doubleArrayOf(2.0),
                )
            }
            val stats = SmtStatsSink()
            ExactLiraSearchComponent(source).use { component ->
                component.solveWith(LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false }))
                component.observeWith(stats)
                val session = startedSession(0, component)

                assertNull(component.nextBranch(session))
                assertIs<SearchResult.Indeterminate>(session.solve(0))
                assertNull(session.model().valueOf(component.assignmentKey))
                assertEquals(0L, stats.snapshot().sourceLp.operations)
            }
        }
    }

    @Test
    fun `shared theory should recover a stopped float owner`() {
        val source = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(3.0, 5.0), LinearOp.EQ, 1.0),
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(2.0, 2.0),
        )
        var injectedFailures = 0
        val factory = persistentEngineFactory { request ->
            RevisedSimplex(request.model, request.cancellation, basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        injectedFailures++
                        throw BasisArithmeticException("injected numerical solve failure")
                    }
                }
            })
        }
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(engineFactory = factory))
            val session = startedSession(0, component)

            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val point = assertNotNull(result.model.valueOf(component.assignmentKey)).reals
            assertEquals(BigFraction.ONE, BigFraction.ofLong(3) * point[0] + BigFraction.ofLong(5) * point[1])
            assertTrue(injectedFailures > 0)
        }
    }

    @Test
    fun `pure integer open Boolean branches should keep full complete witness checks`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
            numBoolVars = 2,
        )
        ExactLiraSearchComponent(source).use { component ->
            component.observeCompleteTraversal()
            val session = startedSession(2, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val values = assertNotNull(session.model().valueOf(component.assignmentKey)).ints
            assertTrue(values[0] + values[1] >= bigIntOf(2))
            assertTrue(values[0] <= bigIntOf(5))
        }
    }

    @Test
    fun `pure integer partial conflict only checks should still refute infeasible branches`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
            Linear.reified(Lit.make(1, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear.reified(Lit.make(2, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            numBoolVars = 3,
        )
        ExactLiraSearchComponent(source).use { component ->
            component.observeCompleteTraversal()
            val session = startedSession(3, component, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))

            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            val explanation = assertNotNull(conflict.explanation)
            assertContentEquals(
                intArrayOf(Lit.make(0, false), Lit.make(1, false)),
                explanation.literals.sortedArray(),
            )
        }
    }

    @Test
    fun `integer only complete leaves should recover a checked witness when exact LP reconstruction declines`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 3),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 2),
            numBoolVars = 1,
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction())
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = startedSession(1, component, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            assertEquals(bigIntOf(1), values[0])
            assertEquals(bigIntOf(2), values[1])
        }
    }

    @Test
    fun `a declined strict refutation should not repeat its numerical query`() {
        var queries = 0
        val factory = TrackingLpFactory { solver, allowance ->
            queries++
            solver.resolveBounds(allowance)
        }
        val source = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 2.0, strict = true),
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), LinearOp.LE, 2.0),
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 1.0),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(
                engineFactory = factory,
                certificationPolicy = LpCertificationPolicy { _, _ -> false },
                refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
            ))
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))

            session.initialize()

            assertIs<SearchResult.Indeterminate>(session.solve(0))
            assertEquals(1, queries)
        }
    }

    @Test
    fun `a fractional integer leaf should branch from a recovered point when exact LP reconstruction declines`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 1),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 3),
            numBoolVars = 1,
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction(error = 1e-8))
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = startedSession(1, component, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            assertEquals(listOf(bigIntOf(1), bigIntOf(2)), values.toList())
        }
    }

    @Test
    fun `a false residual should conflict on its cited rows and integer bounds alone`() {
        // Bool 0 and bool 1 contradict each other through the equation; bool 2 only bounds an unrelated real.
        val source = residualSource(
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction())
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = startedSession(3, component)
            for (variable in listOf(2, 0, 1)) {
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(variable, true))))
            }

            assertNull(component.nextBranch(session))

            val conflict = assertIs<ComponentCheck.Infeasible>(component.check(session))
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `a false residual should exclude only the guessed integer when live bounds allow another`() {
        val source = residualSource(
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 1),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction(column = 4, error = 1.0))
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = startedSession(3, component)
            for (variable in listOf(2, 0, 1)) {
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(variable, true))))
            }

            val split = assertNotNull(component.nextBranch(session)).map {
                val decision = assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(it).decision)
                assertIs<SourceBoundAtom>(decision.payload)
            }

            assertEquals(
                setOf(true to BigFraction.ZERO, false to BigFraction.ONE),
                split.map { it.upper to it.threshold }.toSet(),
            )
        }
    }

    @Test
    fun `partial infeasible subtrees with more than 128 rows should still certify conflicts`() {
        val extra = 128
        val factors = buildList {
            add(reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 3.0))
            add(realRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), LinearOp.LE, 1.0))
            add(realRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), LinearOp.LE, 1.0))
            add(reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0))
            repeat(extra) { idx ->
                add(realRow(intArrayOf(idx, idx + 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 20.0))
            }
        }.toTypedArray()
        val source = realProblem(
            *factors,
            numBoolVars = 2,
            realLower = DoubleArray(extra + 1) { -10.0 },
            realUpper = DoubleArray(extra + 1) { 10.0 },
        )
        val noFloatRayFactory = persistentEngineFactory { request ->
            object : PersistentLpSolver by request.production() {
                override val infeasibleRay: DoubleArray? get() = null
            }
        }
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(engineFactory = noFloatRayFactory))
            component.observeCompleteTraversal()
            val session = startedSession(2, component)

            val result = session.push(SearchDecision.Bool(Lit.make(0, true)))

            val conflict = assertIs<ComponentResult.Conflict>(result)
            assertContentEquals(intArrayOf(Lit.make(0, false)), assertNotNull(conflict.explanation).literals)
        }
    }

    // Bool 0 states r0 + r1 - r2 < 1 over r0 + r1 - r2 = x, whose closure keeps x = 1 feasible.
    private fun residualSource(bound: Linear) = realProblem(
        Linear(
            intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0),
            LinearOp.EQ, 0.0,
        ),
        Linear.reified(
            Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0),
            LinearOp.LE, 1.0, strict = true,
        ),
        bound,
        reifiedRealRow(Lit.make(2, true), intArrayOf(3), doubleArrayOf(1.0), LinearOp.GE, 1.0),
        numBoolVars = 3,
        intBounds = openBounds(),
        realLower = DoubleArray(4) { 0.0 },
        realUpper = DoubleArray(4) { 8.0 },
    )

    private fun halfIntegerSource() = intProblem(
        IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
        Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 1),
    )
}

internal class TrackingLpFactory(
    private val resolve: (PersistentLpSolver, LpFloatAllowance?) -> FloatLpResult? = { solver, allowance ->
        solver.resolveBounds(allowance)
    },
) : LpEngineFactory by ProductionLpEngineFactory {
    var created = 0
    var closed = 0
    lateinit var lastCancellation: ExecutionControl

    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver {
        created++
        lastCancellation = cancellation
        val delegate = ProductionLpEngineFactory.newPersistentSolver(
            model,
            cancellation,
            refactorUpdateLimit,
            iterationLimit,
            workLimit,
            trackDegeneracy,
            pricing,
        )
        return object : PersistentLpSolver by delegate {
            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = resolve(delegate, allowance)

            override fun close() {
                closed++
                delegate.close()
            }
        }
    }
}

// The float optimum survives while every exact reconstruction, refinement and continuation declines.
internal fun declinedReconstruction(column: Int = 0, error: Double = 1e-6) = LpSolveContext(
    engineFactory = TrackingLpFactory { solver, allowance ->
        solver.resolveBounds(allowance)?.let { res ->
            FloatLpResult(
                res.basis,
                res.objective,
                res.duals,
                res.primal.copyOf().also { it[column] += error },
                optimal = true,
                exactState = res.exactState,
            )
        }
    },
    refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
    exactContinuationLimits = ExactContinuationLimits(maxRows = 0, maxColumns = 0),
    reconstructionLimits = ReconstructionLimits(maxCoordinates = 0),
    basisLimits = ExactBasisLimits(
        factor = RationalBasisLimits(dimension = 0),
        verification = ReconstructionLimits(maxCoordinates = 0),
    ),
)
