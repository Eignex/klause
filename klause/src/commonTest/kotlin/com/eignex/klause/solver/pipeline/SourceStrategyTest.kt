package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.compile
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.intProblem
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.inertPropagation
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.schema.FloatHandle
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.times
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.util.RationalPolynomial
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

internal fun heuristicParams(localSearch: LocalSearchParams) =
    PolynomialTheoryParams(strategy = PolynomialStrategyParams(localSearch = localSearch))

class SourceStrategyTest {
    private val seededEngines = PolynomialTheoryParams(
        strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L),
            localSearch = LocalSearchParams(randomSeed = 0L),
        ),
    )

    private fun bothStrategies(source: Problem) =
        listOf(BacktrackSolver.source(source), LocalSearchSolver.source(source))

    private fun openInteger(vararg rows: Factor) = Problem(
        0,
        1,
        arrayOf(IntDomain(-3, 3)),
        arrayOf(*rows),
        openIntLo = booleanArrayOf(true),
        openIntHi = booleanArrayOf(true),
    )

    private fun distinctProductSource(realLower: DoubleArray) = Problem(
        0,
        2,
        arrayOf(IntDomain(0, 2), IntDomain(0, 2).excludeValue(1)),
        arrayOf(
            Product.mixed(0, 0, 1),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1),
            AllDifferent(intArrayOf(0, 1)),
        ),
        openIntHi = booleanArrayOf(true, false),
        numRealVars = 2,
        realLower = realLower,
        realUpper = doubleArrayOf(1.0, 1.0),
    )

    @Test
    fun `an explicit source portfolio should retain the compiled coordinate frame`() {
        val x = FloatHandle("x", 0.125, 0.125)
        val compiled = SchemaDef<SchemaEntry>(mapOf("x" to FloatSpec(0.125, 0.125))).compile()
        val strategy = BacktrackSolver.source(compiled)

        val result = strategy.solve(FiniteEngine.MIXED)

        val point = assertIs<OpenTheoryAssignment.Sampled>(assertIs<OpenTheoryResult.Sat>(result).assignment).sample
        assertSame(strategy.source, point.coordinateFrame)
        assertEquals(0.125, compiled.decode(x, point))
    }

    @Test
    fun `finite source heuristic should retain the common node allowance`() {
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf(AllDifferent(intArrayOf(0, 1))))
        val budget = NodeBudget(0)

        val result = LocalSearchSolver.source(source).solve(
            LocalSearchParams(initialAssignment = Sample(booleanArrayOf(), longArrayOf(0, 0)), randomSeed = 17),
            theory = TheoryParams(nodeBudget = budget),
        )

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result).reason)
        assertEquals(0L, budget.spent)
    }

    @Test
    fun `open source traversal should accept its typed node allowance`() {
        val source = Problem(1, 1, arrayOf(IntDomain(0, 1)), emptyArray(),
            openIntLo = booleanArrayOf(true), openIntHi = booleanArrayOf(true))
        val budget = NodeBudget(1)

        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L, nodeBudget = budget))

        assertIs<OpenTheoryResult.Sat>(result)
        assertEquals(1L, budget.spent)
    }

    @Test
    fun `every finite operation should report an exhausted node budget`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
        // Without its reductions, presolve leaves the clause to a decision the budget does not allow.
        val options = ExecutionOptions().withTuning(listOf("presolve.max-presolve-rounds=0"))
        val reasons = LinkedHashMap<String, TerminationReason>()

        for (engine in listOf(
            FiniteEngine.FIXED, FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED,
        )) {
            val strategy = BacktrackSolver.source(source)
            val solved = strategy.solve(engine, options, nodeBudget = NodeBudget(0))
            val scored = strategy.optimize(Objective { 0.0 }, engine, options, nodeBudget = NodeBudget(0))
            reasons["solve $engine"] = assertIs<OpenTheoryResult.Unknown>(solved, "$engine").reason
            reasons["score $engine"] = assertIs<MinimizeResult.Unknown>(scored, "$engine").reason
        }
        for (strategy in bothStrategies(source)) {
            val execution = strategy.optimizeOpen(LinearObjective(boolWeights = longArrayOf(1, 2)),
                theory = TheoryParams(nodeBudget = NodeBudget(0)))
            reasons["optimize ${strategy.engine}"] = assertIs<OpenTheoryOptimum.Bounded>(
                assertIs<OpenTheoryExecution.Optimize>(execution).result, "${strategy.engine}",
            ).reason
        }

        assertEquals(reasons.mapValues { TerminationReason.BudgetExhausted }, reasons)
    }

    // A FlatZinc source whose float rows read its default slack, so finite execution carries its tolerance acceptance.

    @Test
    fun `affine optimization should retain a source preparation refutation`() {
        val source = openInteger(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1),
        )

        val execution = BacktrackSolver.source(source).optimizeOpen(LinearObjective(intCoefficients = longArrayOf(1)))

        assertIs<OpenTheoryOptimum.Infeasible>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
    }

    @Test
    fun `source optimize should publish an algebraic optimum as its nearest binary64 value`() {
        val program = parseFlatZinc(
            "var 0.0..3.0: x; var 0.0..9.0: y; constraint float_times(x, x, y); constraint float_eq(y, 2.0); " +
                "solve minimize x;",
            exactFloats = true,
        )
        val x = program.sourceProgram.floatVarsByName.getValue("x").varId
        val coefficients = DoubleArray(program.problem.numRealVars).also { it[x] = 1.0 }

        val result = BacktrackSolver.source(program.problem).optimize(LinearObjective(realCoefficients = coefficients))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result)
        assertEquals(sqrt(2.0), optimum.incumbent.sample.approximateRealValue(x))
    }

    @Test
    fun `source optimize should close open integer bounds before exact continuous preparation`() {
        val source = distinctProductSource(realLower = doubleArrayOf(1.0, 0.0))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 0))

        val result = BacktrackSolver.source(source).optimize(objective).result

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result)
        assertEquals(BigFraction.ZERO, optimum.incumbent.value.rational)
        assertEquals(0L, optimum.incumbent.sample.intValue(0))
        assertEquals(2L, optimum.incumbent.sample.intValue(1))
        assertTrue(source.intBounds.isOpenUpper(0))
    }

    @Test
    fun `source solve should keep exact products beyond double integer precision`() {
        val integer = 9007199254740993L
        val source = realProblem(
            Product.mixed(0, 0, 1),
            intDomains = arrayOf(IntDomain(integer, integer)),
            realLower = doubleArrayOf(1.0, 9007199254740992.0),
            realUpper = doubleArrayOf(1.0, 9007199254740994.0),
        )

        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

        val witness = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertEquals(integer.toString(), witness.intValue(0))
        assertEquals(integer.toString(), witness.realValue(1))
    }

    @Test
    fun `source solve should keep finite holes beside an open linear integer`() {
        val source = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 2).excludeValue(1), IntDomain(0, 2), IntDomain(0, 1)),
            arrayOf(
                Product.mixed(0, 0, 1),
                AllDifferent(intArrayOf(0, 1)),
                Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, 0),
            ),
            openIntHi = booleanArrayOf(false, false, true),
            numRealVars = 2,
            realLower = doubleArrayOf(1.0, 2.0),
            realUpper = doubleArrayOf(1.0, 2.0),
        )
        val params = heuristicParams(LocalSearchParams(maxFlips = 128, randomSeed = 17)).copy(maximumWork = 0)

        for (strategy in bothStrategies(source)) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(params)).assignment

            assertEquals("2", witness.intValue(0))
            assertTrue(witness.intValue(1).toLong() in 0L..1L)
            assertTrue(witness.intValue(2).toLong() >= 0)
        }
        assertTrue(source.intBounds.isOpenUpper(2))
    }

    @Test
    fun `source solve should share one integer across product checks`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            arrayOf(
                Product.mixed(0, 0, 1),
                Product.mixed(0, 0, 2),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            ),
            openIntHi = booleanArrayOf(false, true),
            numRealVars = 3,
            realLower = doubleArrayOf(1.0, 0.0, 1.0),
            realUpper = doubleArrayOf(1.0, 0.0, 1.0),
        )

        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `source solve should report budget exhausted when continuous completion needs polynomial work`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(-2.0, 1.0),
            realUpper = doubleArrayOf(2.0, 1.0),
        )

        val result = BacktrackSolver.source(source).solve(PolynomialTheoryParams(maximumWork = 0))

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result).reason)
    }

    @Test
    fun `source solve should open an inert propagation projection and check its witness`() {
        val source = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1), IntDomain(0, 2))
        var openings = 0
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                inertPropagation("The original source is checked at complete points.") { openings++ }
            },
        )

        val result = BacktrackSolver.source(source).withProjectionProviders(providers)
            .solve(BacktrackParams(randomSeed = 1, maxDecisions = 10))

        val witness = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertTrue(witness.intValue(0).toLong() in 1L..2L)
        assertTrue(openings > 0)
        assertEquals(IntDomain(0, 2), source.intDomainOrNull(0))
    }

    @Test
    fun `scorer refusal should only make local search unsupported`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = FactorProjectionProviders(scoring = ScoringProjectionProvider { null })

        val complete = BacktrackSolver.source(source).withProjectionProviders(providers).solve()
        val local = LocalSearchSolver.source(source).withProjectionProviders(providers).solve()

        assertTrue(assertIs<OpenTheoryResult.Sat>(complete).assignment.boolValue(0))
        assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryResult.Unknown>(local).reason)
    }

    @Test
    fun `a selected engine should report a scorer refusal as unsupported`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = FactorProjectionProviders(scoring = ScoringProjectionProvider { null })

        val result = BacktrackSolver.source(source).withProjectionProviders(providers).solve(FiniteEngine.LOCAL_SEARCH)

        assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryResult.Unknown>(result).reason)
    }

    @Test
    fun `custom scorer should accept cumulative starts beyond Int range`() {
        val lower = Int.MAX_VALUE.toLong() + 10
        val source = intProblem(
            Cumulative(intArrayOf(0), longArrayOf(1), longArrayOf(1), 1),
            IntDomain(lower, lower + 2),
        )
        val providers = FactorProjectionProviders(
            scoring = ScoringProjectionProvider {
                ScoringProjection(ScoringCapability.GRADED, AssignmentCheckCapability.EXACT) { _, _ ->
                    object : Invariant {
                        override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = false
                    }
                }
            },
        )

        val result = LocalSearchSolver.source(source).withProjectionProviders(providers)
            .solve(LocalSearchParams(randomSeed = 1, maxFlips = 1))

        val witness = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertTrue(witness.intValue(0).toLong() in lower..lower + 2)
    }

    @Test
    fun `compiled square should yield exact algebraic coordinates for both strategies`() {
        val x = FloatHandle("x", -2.0, 2.0)
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(-2.0, 2.0),
                "square" to NamedConstraint((x * x) eq 2.0),
            ),
        ).compile()
        val strategies = listOf(BacktrackSolver.source(compiled), LocalSearchSolver.source(compiled))

        for (strategy in strategies) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(seededEngines)).assignment
            val exact = assertNotNull(witness.algebraicRealValue(compiled.realVarIdByName.getValue("x")))

            assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), exact))
        }
    }

    @Test
    fun `schema product chain should yield exact shared coordinates`() {
        val schema = object : VariableSchema() {
            val x by floatVar(-2.0, 2.0)
            val cube by constraint { (x * x * x) eq x }
        }

        for (strategy in listOf(BacktrackSolver.source(schema), LocalSearchSolver.source(schema))) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(seededEngines)).assignment
            val compiled = assertNotNull(strategy.compiledSchema)
            val id = assertNotNull(compiled.sourceRealId(schema.x))
            val exact = assertNotNull(witness.algebraicRealValue(id.index))

            assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(0, -1, 0, 1), exact))
        }
    }

    @Test
    fun `source solve should satisfy finite globals beside exact continuous completion`() {
        val source = realProblem(
            Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
            Product.real(0, 0, 1),
            intDomains = Array(2) { IntDomain(0, 1) },
            realLower = doubleArrayOf(-2.0, 2.0),
            realUpper = doubleArrayOf(2.0, 2.0),
        )

        for (strategy in bothStrategies(source)) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(seededEngines)).assignment
            val first = witness.intValue(0).toLong()
            val second = witness.intValue(1).toLong()
            val exact = assertNotNull(witness.algebraicRealValue(0))

            assertEquals(1L, first + second)
            assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), exact))
        }
    }

    @Test
    fun `source solve should keep exact reals in finite linear completion`() {
        val source = realProblem(
            Table(intArrayOf(0), longArrayOf(1)),
            Linear(intArrayOf(0), doubleArrayOf(0.1), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.3),
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(-1.0),
            realUpper = doubleArrayOf(1.0),
        )
        val params = heuristicParams(LocalSearchParams(maxFlips = 16, randomSeed = 17))
        for (strategy in bothStrategies(source)) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(params)).assignment
            val real = assertNotNull(assertIs<OpenTheoryAssignment.Sampled>(witness).sample.exactReals)[0]

            assertEquals("1", witness.intValue(0))
            assertEquals(assertNotNull(BigFraction.ofDouble(0.3)), real + assertNotNull(BigFraction.ofDouble(0.1)))
            assertEquals(real.toString(), witness.realValue(0))
        }
    }

    @Test
    fun `source solve should be unsupported for factors without execution checks`() {
        val unchecked = object : Factor by Clause(intArrayOf(Lit.make(0, true))) {
            override val linearForm: LinearForm? = null
        }
        val source = Problem(1, 0, emptyArray(), arrayOf<Factor>(unchecked))
        for (strategy in bothStrategies(source)) {
            val result = strategy.solve(seededEngines)

            assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryResult.Unknown>(result).reason)
        }
    }

    @Test
    fun `polynomial assumptions should be scoped to a single solve`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            numBoolVars = 1,
            realLower = doubleArrayOf(-1.0, 0.0),
            realUpper = doubleArrayOf(1.0, 0.0),
        )
        for (strategy in bothStrategies(source)) {
            for (pin in listOf(true, false)) {
                val params = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        assumptions = Assumptions(bools = mapOf(0 to pin)),
                        localSearch = LocalSearchParams(maxFlips = 2, randomSeed = 17),
                    ),
                )

                val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(params)).assignment

                assertEquals(pin, witness.boolValue(0))
            }
        }
    }

    @Test
    fun `source solve should keep wide open integer values exact`() {
        val value = parseBigInt("18446744073709551617")
        val source = openInteger(Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, value))
        for (strategy in bothStrategies(source)) {
            val params = heuristicParams(LocalSearchParams(maxFlips = 4, maxInstructions = 1000, randomSeed = 17))

            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(params)).assignment

            assertEquals(value.toString(), witness.intValue(0))
        }
    }

    @Test
    fun `source optimize should keep exact products and engine specific optimality`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(-1.0, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(1.0, Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(constant = 7, realCoefficients = doubleArrayOf(0.0, 1.0))
        val params = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17))

        for (strategy in bothStrategies(source)) {
            val execution = strategy.optimize(objective, params)
            val result = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result)
            val point = assertNotNull(result.incumbent.sample.algebraicReals)
            val arithmetic = AlgebraicArithmetic()

            assertEquals(0, arithmetic.compare(arithmetic.multiply(point[0], point[0]), point[1]))
            assertEquals(BigFraction.ofLong(7), result.incumbent.value.rational)
            if (strategy.engine == FiniteEngine.LOCAL_SEARCH) {
                assertIs<QuadraticOptimizationResult.BestFound>(result)
            } else {
                assertIs<QuadraticOptimizationResult.Optimal>(result)
            }
        }
    }

    @Test
    fun `open optimize should keep exact wide integer objective values`() {
        val value = parseBigInt("18446744073709551617")
        val source = openInteger(Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, value))
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val params = heuristicParams(LocalSearchParams(maxFlips = 2, maxInstructions = 1000, randomSeed = 17))

        for (strategy in bothStrategies(source)) {
            val execution = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective, params))
            val actual = when (val result = execution.result) {
                is OpenTheoryOptimum.Optimal -> result.value
                else -> assertIs<OpenTheoryOptimum.Bounded>(result).value
            }

            assertEquals(BigFraction.ofInteger(value), actual)
        }
    }

    @Test
    fun `source optimize should retain open integer lower bounds`() {
        val source = openInteger(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 42))

        val result = BacktrackSolver.source(source).optimize(LinearObjective(intCoefficients = longArrayOf(1))).result

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result)
        assertEquals(BigFraction.ofLong(42), optimum.incumbent.value.rational)
        assertEquals("42", optimum.incumbent.sample.exactIntValue(0).toString())
        assertTrue(source.intBounds.isOpenLower(0))
        assertTrue(source.intBounds.isOpenUpper(0))
    }

    @Test
    fun `source optimize should retain the native certificate after bound refutation`() {
        val source = openInteger(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
        )

        val result = BacktrackSolver.source(source).optimize(LinearObjective(intCoefficients = longArrayOf(1))).result

        val infeasible = assertIs<QuadraticOptimizationResult.Infeasible>(result)
        assertEquals(QuadraticClaim.Infeasible, infeasible.certificate.claim)
    }
}
