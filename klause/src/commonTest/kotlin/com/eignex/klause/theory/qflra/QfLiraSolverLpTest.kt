package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearForm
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
import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solver.pipeline.componentPlan
import com.eignex.klause.solver.pipeline.search
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus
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
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(4), null, null),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(4.0),
            factors = arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0),
                Linear.reified(
                    Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 4.0,
                ),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(factory))
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            unavailable = true

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertEquals(BigFraction.of(point.ints.single(), BIG_ONE), point.reals.single())
        }
    }

    @Test
    fun `mixed point reuse should repair changed integer bounds`() {
        val source = Problem(
            2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(4), null, null),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(4.0),
            factors = arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0),
                Linear.reified(
                    Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 4.0,
                ),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(point.ints.single() >= BIG_ONE)
            assertEquals(BigFraction.of(point.ints.single(), BIG_ONE), point.reals.single())
        }
    }

    @Test
    fun `complete traversal should resolve a disequality before reusing its point`() {
        val factor = object : Factor by Linear.reified(
            Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, -2.5,
        ) {
            override val linearForm = LinearForm.Conjunction(listOf(TaggedLinearRow(
                intArrayOf(Term.ofRealVar(0)),
                RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(1.0)), -2.5, false),
                LinearOp.EQ, activator = 0,
            )))
        }
        val source = Problem(1, 0, emptyArray(), arrayOf(factor), numRealVars = 1,
            realLower = doubleArrayOf(0.125), realUpper = doubleArrayOf(0.125))
        ExactLiraSearchComponent(source).use { component ->
            component.observeCompleteTraversal()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            session.initialize()

            session.push(SearchDecision.Bool(Lit.make(0, false)))
            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val value = assertNotNull(result.model.valueOf(component.realAssignmentKey)).reals.single()
            assertEquals(BigFraction.ofLong(8).reciprocal(), value)
        }
    }

    @Test
    fun `registered source bounds should receive learned implications after a restart`() {
        val source = Problem(
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            numRealVars = 1,
            realLower = doubleArrayOf(-2.0),
            realUpper = doubleArrayOf(2.0),
            factors = arrayOf(
                Linear.reified(
                    Lit.make(0, true),
                    intArrayOf(),
                    doubleArrayOf(),
                    intArrayOf(0),
                    doubleArrayOf(2.0),
                    LinearOp.GE,
                    1.0,
                ),
            ),
        )
        source.componentPlan().search(source, emptyMap()).use { planned ->
            val session = planned.session
            session.initialize()
            val split = assertNotNull(
                SourceBoundAtom.rationalSplit(
                    session,
                    listOf(SourceBoundTerm(SearchRealValue(0), BigFraction.ONE)),
                    BigFraction.ZERO,
                ),
            )
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            session.push(SearchDecision.Bool(Lit.make(2, true)))
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(split.positive)))
            val clause = assertNotNull(conflict.explanation)
            assertContentEquals(intArrayOf(Lit.make(0, false), split.negative.literal), clause.literals.sortedArray())
            val learned = assertIs<SearchConflictResolution.Backjump>(
                session.explainedConflict(clause),
            ).conflict
            assertEquals(1, learned.decisionLevel)
            session.popTo(learned.decisionLevel)
            assertIs<SearchLearnedConflictResult.Resume>(learned.apply(session))
            assertIs<ComponentResult.Consistent>(session.restart())
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertEquals(1, session.learnedClauseCount)
            assertEquals(false, session.boolValue(split.positive.literal ushr 1))
        }
    }

    @Test
    fun `learned transformed and free source bounds should replay after restart and extend a witness`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
                Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        source.componentPlan().search(source, emptyMap()).use { planned ->
            val component = assertIs<ExactLiraSearchComponent>(planned.theory)
            val session = planned.session
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val alternatives = assertNotNull(component.nextBranch(session)).map {
                assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(it).decision)
            }
            val transformed = alternatives.first {
                val atom = assertIs<SourceBoundAtom>(it.payload)
                val activity = atom.terms.filter { term -> term.source == SearchIntValue(0) }
                    .fold(BigFraction.ZERO) { sum, term -> sum + term.coefficient }
                if (atom.upper) activity > atom.threshold else activity < atom.threshold
            }
            val free = assertNotNull(
                SourceBoundAtom.integerSplit(
                    session,
                    listOf(
                        SourceBoundTerm(SearchIntValue(0), BigFraction.ONE),
                        SourceBoundTerm(SearchIntValue(1), BigFraction.ONE),
                    ),
                    BigFraction.ZERO,
                ),
            ).positive
            for (excluded in listOf(transformed, free)) {
                val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(excluded)))
                val expected = if (excluded == transformed) {
                    intArrayOf(Lit.make(0, false), excluded.literal xor 1)
                } else {
                    intArrayOf(excluded.literal xor 1)
                }
                assertContentEquals(expected.sortedArray(), assertNotNull(conflict.explanation).literals.sortedArray())
                val learned = assertIs<SearchConflictResolution.Backjump>(
                    session.explainedConflict(conflict.explanation),
                ).conflict
                session.popTo(learned.decisionLevel)
                assertIs<SearchLearnedConflictResult.Resume>(learned.apply(session))
                assertIs<ComponentResult.Consistent>(session.restart())
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
                assertEquals(!Lit.isPositive(excluded.literal), session.boolValue(excluded.literal ushr 1))
            }
            assertEquals(2, session.learnedClauseCount)
            val result = assertIs<SearchRunEvent.Satisfied>(session.openConditionedRun(source.numBoolVars).next())
            assertEquals(true, session.boolValue(0))
            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            for (excluded in listOf(transformed, free)) {
                val atom = assertIs<SourceBoundAtom>(excluded.payload)
                val activity = atom.terms.fold(BigFraction.ZERO) { sum, term ->
                    sum + term.coefficient * BigFraction.of(
                        values[assertIs<SearchIntValue>(term.source).variable],
                        BIG_ONE,
                    )
                }
                assertTrue(if (atom.upper) activity > atom.threshold else activity < atom.threshold)
            }
        }
    }

    @Test
    fun `Boolean substitutions should restore source thresholds and cancelled premises on siblings`() {
        for (coefficients in listOf(doubleArrayOf(1.0), doubleArrayOf(1.0, -1.0))) {
            val factor = object : Factor by Linear.reified(
                Lit.make(0, true),
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(0),
                doubleArrayOf(1.0),
                LinearOp.LE,
                1.0,
            ) {
                override val linearForm = LinearForm.Conjunction(
                    listOf(
                        TaggedLinearRow(
                            intArrayOf(
                                Term.ofLit(Lit.make(0, false)),
                            ) + IntArray(coefficients.size) { Term.ofRealVar(0) },
                            RealConstants(RealConsts(doubleArrayOf(2.0)), RealConsts(coefficients), 1.0, false),
                            LinearOp.LE,
                        ),
                    ),
                )
            }
            val source = Problem(
                1,
                intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(2.0),
                factors = arrayOf(factor),
            )
            ExactLiraSearchComponent(source).use { component ->
                val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
                session.initialize()
                repeat(2) {
                    val conflict = assertIs<ComponentResult.Conflict>(
                        session.push(SearchDecision.Bool(Lit.make(0, false))),
                    )
                    assertContentEquals(intArrayOf(Lit.make(0, true)), assertNotNull(conflict.explanation).literals)
                    session.popTo(0)
                    assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
                    val result = assertIs<SearchResult.Satisfied>(session.solve(1))
                    val value = assertNotNull(result.model.valueOf(component.realAssignmentKey)).reals.single()
                    assertTrue(value >= BigFraction.ZERO && value <= BigFraction.ofLong(2))
                    assertTrue(
                        coefficients.fold(BigFraction.ZERO) { sum, coefficient ->
                            sum + assertNotNull(BigFraction.ofDouble(coefficient)) * value
                        } <= BigFraction.ONE,
                    )
                    session.popTo(0)
                }
            }
        }
    }

    @Test
    fun `a false equality should explore its disequality arms and restore equality on a sibling`() {
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(-1), longArrayOf(0), null, null),
            factors = arrayOf(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0)),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            session.initialize()
            for (truth in listOf(false, true)) {
                session.push(SearchDecision.Bool(Lit.make(0, truth)))
                val result = assertIs<SearchResult.Satisfied>(session.solve(1))
                val value = assertNotNull(result.model.valueOf(component.assignmentKey)).ints.single()
                assertEquals(if (truth) BIG_ZERO else -BIG_ONE, value)
                session.popTo(0)
            }
        }
    }

    @Test
    fun `registered integers beyond Long should retain exact thresholds and witnesses`() {
        val limit = parseBigInt("18446744073709551617")
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(0),
                longArrayOf(0),
                Bits(1).also { it.set(0) },
                Bits(1).also { it.set(0) },
            ),
            factors = emptyArray(),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            session.initialize()
            val split = assertNotNull(
                SourceBoundAtom.integerSplit(
                    session,
                    listOf(SourceBoundTerm(SearchIntValue(0), BigFraction.ONE)),
                    BigFraction.of(limit, BIG_ONE),
                ),
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(split.negative)))
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val value = assertNotNull(result.model.valueOf(component.assignmentKey)).ints.single()
            assertTrue(value > limit)
        }
    }

    @Test
    fun `unbounded integer sources should split a bounded transformed coordinate and extend a witness`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(0, 0),
                longArrayOf(0, 0),
                open,
                open,
            ),
            factors = arrayOf(
                Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
                Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            session.initialize()
            val alternatives = assertNotNull(component.nextBranch(session))
            val branch = assertIs<SearchDecision.Theory>(alternatives.first()).decision
            val atom = assertIs<RegisteredTheoryDecision>(branch)
            assertEquals(2, assertIs<SourceBoundAtom>(atom.payload).terms.size)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            assertEquals(BIG_ONE, values[0] - values[1])
            assertTrue(values[0] + values[1] >= BIG_ONE)
        }
    }

    @Test
    fun `a required transformed split should decline when its source registry is full`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(0, 0),
                longArrayOf(0, 0),
                open,
                open,
            ),
            factors = arrayOf(
                Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0, maxAtoms = 0))
            session.initialize()
            assertIs<SearchResult.Indeterminate>(session.solve(0))
            assertNull(session.model().valueOf(component.assignmentKey))
        }
    }

    @Test
    fun `complementary registered integer conflicts should refute the full source through shared learning`() {
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
            factors = arrayOf(Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1)),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            val split = assertNotNull(
                SourceBoundAtom.integerSplit(
                    session,
                    listOf(SourceBoundTerm(SearchIntValue(0), BigFraction.ONE)),
                    BigFraction.ZERO,
                ),
            )
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(split.positive)))
            assertContentEquals(intArrayOf(split.negative.literal), assertNotNull(conflict.explanation).literals)
            val learned = assertIs<SearchConflictResolution.Backjump>(
                session.explainedConflict(conflict.explanation),
            ).conflict
            session.popTo(learned.decisionLevel)
            assertIs<SearchLearnedConflictResult.Chronological>(learned.apply(session))
            val opposite = assertIs<ComponentCheck.Infeasible>(component.check(session))
            assertContentEquals(intArrayOf(split.positive.literal), assertNotNull(opposite.explanation).literals)
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `production ownership should close on initialization conflict terminal decline and solve exception`() {
        for (scenario in listOf("conflict", "decline", "exception")) {
            val factory = TrackingLpFactory { solver, allowance ->
                if (scenario == "exception") error("injected source solve failure")
                solver.resolveBounds(allowance)
            }
            val source = Problem(
                0,
                intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(0.0),
                factors = arrayOf(
                    Linear(
                        intVars = intArrayOf(0),
                        intCoeffs = doubleArrayOf(2.0),
                        realVars = intArrayOf(0),
                        realCoeffs = doubleArrayOf(1.0),
                        op = LinearOp.GE,
                        bound = if (scenario == "conflict") 3.0 else 1.0,
                    ),
                ),
            )
            source.componentPlan().search(source, emptyMap()).use { planned ->
                val component = assertIs<ExactLiraSearchComponent>(planned.theory)
                component.solveWith(LpSolveContext(factory))
                when (scenario) {
                    "conflict" -> assertIs<ComponentResult.Conflict>(planned.session.initialize())

                    "exception" -> assertEquals(
                        "injected source solve failure",
                        assertFailsWith<IllegalStateException> { planned.session.initialize() }.message,
                    )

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
                Problem(
                    0,
                    intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(2), null, null),
                    factors = arrayOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 1L)),
                )
            } else {
                Problem(
                    0,
                    intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                    numRealVars = 1,
                    realLower = doubleArrayOf(0.0),
                    realUpper = doubleArrayOf(2.0),
                    factors = arrayOf(
                        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
                    ),
                )
            }
            val stats = SmtStatsSink()
            ExactLiraSearchComponent(source).use { component ->
                component.solveWith(LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false }))
                component.observeWith(stats)
                val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
                assertIs<ComponentResult.Consistent>(session.initialize())

                assertNull(component.nextBranch(session))
                assertIs<SearchResult.Indeterminate>(session.solve(0))
                assertNull(session.model().valueOf(component.assignmentKey))
                assertEquals(0L, stats.snapshot().sourceLp.operations)
                assertTrue(stats.snapshot().continuation.calls > 0L)
            }
        }
    }

    @Test
    fun `shared theory should recover a stopped float owner and record continuation work`() {
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(2.0, 2.0),
            factors = arrayOf(
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(3.0, 5.0), LinearOp.EQ, 1.0),
            ),
        )
        var injectedFailures = 0
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                refactorUpdateLimit: Int,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
            ): PersistentLpSolver = RevisedSimplex(model, cancellation, basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        injectedFailures++
                        throw BasisArithmeticException("injected numerical solve failure")
                    }
                }
            })
        }
        val stats = SmtStatsSink()
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(engineFactory = factory))
            component.observeWith(stats)
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())

            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val point = assertNotNull(result.model.valueOf(component.realAssignmentKey)).reals
            assertEquals(BigFraction.ONE, BigFraction.ofLong(3) * point[0] + BigFraction.ofLong(5) * point[1])
            assertTrue(injectedFailures > 0)
            assertTrue(stats.snapshot().continuation.successes > 0L)
            assertEquals(0L, stats.snapshot().sourceLp.operations)
        }
    }

    @Test
    fun `a free coordinate restriction should replace a retained reduction before shared branching`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
                Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        val stats = SmtStatsSink()
        ExactLiraSearchComponent(source).use { component ->
            component.observeWith(stats)
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertNotNull(component.nextBranch(session))
            val requests = stats.snapshot().reductionRequests
            val split = assertNotNull(
                SourceBoundAtom.integerSplit(
                    session,
                    listOf(
                        SourceBoundTerm(SearchIntValue(0), BigFraction.ONE),
                        SourceBoundTerm(SearchIntValue(1), BigFraction.ONE),
                    ),
                    BigFraction.ofLong(2),
                ),
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(split.negative)))

            component.nextBranch(session)
            assertTrue(stats.snapshot().reductionRequests > requests)
            repeat(8) {
                if (component.check(session) !is ComponentCheck.Feasible) {
                    val alternatives = assertNotNull(component.nextBranch(session))
                    val branch = alternatives.first { decision ->
                        val atom = assertIs<SourceBoundAtom>(
                            assertIs<RegisteredTheoryDecision>(
                                assertIs<SearchDecision.Theory>(decision).decision,
                            ).payload,
                        )
                        val activity = atom.terms.fold(BigFraction.ZERO) { sum, term ->
                            val sourceValue = if (assertIs<SearchIntValue>(term.source).variable == 0) 2L else 1L
                            sum + term.coefficient * BigFraction.ofLong(sourceValue)
                        }
                        if (atom.upper) activity <= atom.threshold else activity >= atom.threshold
                    }
                    assertIs<ComponentResult.Consistent>(session.push(branch))
                }
            }
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey)).ints
            assertEquals(BIG_ONE, point[0] - point[1])
            assertTrue(point[0] + point[1] >= bigIntOf(3))
        }
    }

    @Test
    fun `pure integer retained point reuse should skip redundant LP queries on compatible guards`() {
        var unavailable = false
        val factory = TrackingLpFactory { solver, allowance ->
            check(!unavailable) { "numerical repair is unavailable" }
            solver.resolveBounds(allowance)
        }
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(4), null, null),
            factors = arrayOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(factory))
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            unavailable = true

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val value = assertNotNull(session.model().valueOf(component.assignmentKey)).ints.single()
            assertTrue(value >= BIG_ZERO && value <= bigIntOf(4))
        }
    }

    @Test
    fun `pure integer open Boolean branches should keep full complete witness checks`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.observeCompleteTraversal()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(2))
            assertIs<ComponentResult.Consistent>(session.initialize())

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
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
                Linear.reified(Lit.make(1, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
                Linear.reified(Lit.make(2, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.observeCompleteTraversal()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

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
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 3),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 2),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction())
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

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
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 1.0),
            factors = arrayOf(
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 2.0,
                    strict = true),
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), LinearOp.LE, 2.0),
            ),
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
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 1),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 3),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction(error = 1e-8))
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            assertEquals(listOf(bigIntOf(1), bigIntOf(2)), values.toList())
        }
    }

    @Test
    fun `a strict integer leaf should not stop at the endpoint its row excludes`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 1),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 3),
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction(error = 1e-8))
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val (x, y) = assertNotNull(result.model.valueOf(component.assignmentKey)).ints.toList()
            assertTrue(x + x > y)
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
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())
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
        // The float optimum meets 2x + r3 >= 2 at x = 1, while x = 0 satisfies it through r3.
        val source = residualSource(
            Linear.reified(
                Lit.make(1, true), intArrayOf(0), doubleArrayOf(2.0), intArrayOf(3), doubleArrayOf(1.0),
                LinearOp.GE, 2.0,
            ),
        )
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction())
            component.observeCompleteTraversal()
            component.useMixedPointCompletion()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())
            for (variable in listOf(2, 0, 1)) {
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(variable, true))))
            }

            val result = assertIs<SearchResult.Satisfied>(session.solve(3))

            val point = assertNotNull(result.model.valueOf(component.assignmentKey))
            assertTrue(point.ints.single() <= bigIntOf(0))
        }
    }

    // Bool 0 states r0 + r1 - r2 < 1 over r0 + r1 - r2 = x, whose closure keeps x = 1 feasible.
    private fun residualSource(bound: Linear) = Problem(
        3,
        intBounds = IntBounds.fromModelBounds(
            longArrayOf(0), longArrayOf(0), Bits(1).also { it.set(0) }, Bits(1).also { it.set(0) },
        ),
        numRealVars = 4,
        realLower = DoubleArray(4) { 0.0 },
        realUpper = DoubleArray(4) { 8.0 },
        factors = arrayOf(
            Linear(
                intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0), LinearOp.EQ, 0.0,
            ),
            Linear.reified(
                Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0),
                LinearOp.LE, 1.0, strict = true,
            ),
            bound,
            Linear.reified(
                Lit.make(2, true), intArrayOf(), doubleArrayOf(), intArrayOf(3), doubleArrayOf(1.0), LinearOp.GE, 1.0,
            ),
        ),
    )

    // The float optimum survives while every exact reconstruction, refinement and continuation declines.
    private fun declinedReconstruction(error: Double = 1e-6) = LpSolveContext(
        engineFactory = TrackingLpFactory { solver, allowance ->
            solver.resolveBounds(allowance)?.let { res ->
                FloatLpResult(
                    res.basis,
                    res.objective,
                    res.duals,
                    res.primal.copyOf().also { it[0] += error },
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

    private fun halfIntegerSource() = Problem(
        0,
        intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
        factors = arrayOf(Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 1)),
    )

    private class TrackingLpFactory(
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
}
