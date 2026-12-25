package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.compile.compile
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.ArrayMinMax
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
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.projection.FactorProjectionProviders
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
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourceStrategyTest {
    private val seededEngines = PolynomialTheoryParams(
        strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L),
            localSearch = LocalSearchParams(randomSeed = 0L),
        ),
    )

    private fun heuristicParams(localSearch: LocalSearchParams) =
        PolynomialTheoryParams(strategy = PolynomialStrategyParams(localSearch = localSearch))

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
            AllDifferent(intArrayOf(0, 1), 0, 3),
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
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf(AllDifferent(intArrayOf(0, 1), 0, 2)))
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
    fun `finite affine optimization should preserve complete decision limits`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(Clause(
            intArrayOf(Lit.make(0, true), Lit.make(1, true)),
        )))
        val objective = LinearObjective(boolWeights = longArrayOf(1, 2), constant = 7)
        val strategy = BacktrackSolver.source(source)
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L, maxDecisions = 0L, nativeSat = false),
        ))

        val stopped = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective, params)).result
        val completed = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective)).result

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryOptimum.Bounded>(stopped).reason)
        assertEquals(BigFraction.ofLong(8), assertIs<OpenTheoryOptimum.Optimal>(completed).value)
    }

    @Test
    fun `every finite operation should report an exhausted node budget`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
        // Without its reductions, presolve leaves the clause to a decision the budget does not allow.
        val options = ExecutionOptions.parse(listOf("presolve-max-rounds=0"))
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

    @Test
    fun `finite affine optimization should keep assumption scopes isolated`() {
        val source = Problem(1, 0, emptyArray(), emptyArray())
        val objective = LinearObjective(boolWeights = longArrayOf(1), constant = 7)
        val strategy = BacktrackSolver.source(source)
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(0 to true))),
        ))

        val pinned = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective, params)).result
        val unpinned = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective)).result

        assertEquals(BigFraction.ofLong(8), assertIs<OpenTheoryOptimum.Optimal>(pinned).value)
        assertEquals(BigFraction.ofLong(7), assertIs<OpenTheoryOptimum.Optimal>(unpinned).value)
    }

    @Test
    fun `finite affine optimization should retain a heuristic starting point`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 100)), emptyArray())
        val initial = Sample(booleanArrayOf(), longArrayOf(73))
        val objective = LinearObjective(constant = 7)
        val params = heuristicParams(LocalSearchParams(initialAssignment = initial, maxFlips = 1L, randomSeed = 17L))

        val execution = LocalSearchSolver.source(source).optimizeOpen(objective, params)

        val result = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals("73", assertNotNull(result.incumbent).intValue(0))
        assertEquals(BigFraction.ofLong(7), result.value)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertEquals(73L, initial.intValue(0))
    }

    @Test
    fun `finite affine heuristic completion should optimize its real objective in the original direction`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray(),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val objective = LinearObjective(constant = 7, realCoefficients = doubleArrayOf(3.0))
        for (sense in ObjectiveSense.entries) {
            val budget = NodeBudget(1000)
            val params = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17, nodeBudget = budget,
                initialAssignment = Sample(booleanArrayOf(), longArrayOf(0), doubleArrayOf(0.0))))

            val execution = assertIs<OpenTheoryExecution.Optimize>(LocalSearchSolver.source(source).optimizeOpen(
                objective, params, TheoryParams(randomSeed = 17, nodeBudget = budget), sense,
            ))

            val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
            val maximize = sense == ObjectiveSense.MAXIMIZE
            assertEquals(if (maximize) "1" else "0", assertNotNull(result.incumbent).realValue(0))
            assertEquals(BigFraction.ofLong(if (maximize) -10 else 7), result.value)
            assertEquals(BigFraction.ofLong(if (maximize) 10 else 7),
                assertIs<SourceValue.Rational>(assertNotNull(execution.acceptedIncumbent).value).value)
            assertEquals("ls", result.stats.run.backend)
        }
    }

    @Test
    fun `finite affine heuristic optimization should complete rational coordinates without a supplied start`() {
        val source = Problem(0, 1, arrayOf(IntDomain(1, 2)),
            arrayOf(Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(3.0),
                LinearOp.EQ, 0.0)), numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        for (sense in ObjectiveSense.entries) {
            val budget = NodeBudget(1000)
            val params = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17, nodeBudget = budget))

            val execution = assertIs<OpenTheoryExecution.Optimize>(LocalSearchSolver.source(source).optimizeOpen(
                objective, params, TheoryParams(randomSeed = 17, nodeBudget = budget), sense,
            ))

            val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
            val point = assertNotNull(result.incumbent)
            val exact = assertIs<SourceValue.Rational>(assertNotNull(execution.acceptedIncumbent).value).value
            assertEquals(exact.toString(), point.realValue(0))
            assertTrue(point.intValue(0) in setOf("1", "2"))
            assertEquals(BigFraction.of(parseBigInt(point.intValue(0)), BIG_ONE), exact * BigFraction.ofLong(3))
            assertEquals(if (sense == ObjectiveSense.MAXIMIZE) exact.negated() else exact, result.value)
            assertEquals("ls", result.stats.run.backend)
        }
    }

    @Test
    fun `affine optimization should retain original direction after source bound closure`() {
        val source = Problem(
            0, 1, arrayOf(IntDomain(0, 3)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2)),
            openIntHi = booleanArrayOf(true),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(3), constant = 7)
        val strategy = BacktrackSolver.source(source)

        for (sense in ObjectiveSense.entries) {
            val execution = strategy.optimizeOpen(objective, sense = sense)

            val completed = assertIs<OpenTheoryExecution.Optimize>(execution)
            val result = assertIs<OpenTheoryOptimum.Optimal>(completed.result)
            val maximize = sense == ObjectiveSense.MAXIMIZE
            assertEquals(if (maximize) "2" else "0", result.assignment.intValue(0))
            assertEquals(BigFraction.ofLong(if (maximize) -13 else 7), result.value)
            val publication = assertNotNull(completed.acceptedIncumbent)
            assertEquals(BigFraction.ofLong(if (maximize) 13 else 7),
                assertIs<SourceValue.Rational>(publication.value).value)
        }
    }

    // A FlatZinc source whose float rows read its default slack, so finite execution carries its tolerance acceptance.
    private fun numericalSource() = parseFlatZinc("var 0.0..1.0: x; var 0.0..1.0: y; constraint float_le(x, y); " +
        "constraint float_lin_eq([1.0], [y], 0.5); solve satisfy;").sourceProgram.problem

    @Test
    fun `finite source satisfaction should complete a numerical source within its tolerance`() {
        val results = mapOf(
            "backtrack" to BacktrackSolver.source(numericalSource()).solve(BacktrackParams(randomSeed = 17L)),
            "local search" to LocalSearchSolver.source(numericalSource())
                .solve(LocalSearchParams(randomSeed = 17L, maxFlips = 1000L)),
        )

        assertEquals(results.mapValues { true }, results.mapValues { (_, result) -> result is OpenTheoryResult.Sat })
    }

    @Test
    fun `affine optimization should complete a numerical source within its tolerance`() {
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0))
        val budget = NodeBudget(100)
        val localSearch = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17, nodeBudget = budget))
        val executions = mapOf(
            "backtrack" to BacktrackSolver.source(numericalSource()).optimizeOpen(objective,
                sense = ObjectiveSense.MAXIMIZE),
            "local search" to LocalSearchSolver.source(numericalSource()).optimizeOpen(objective, localSearch,
                TheoryParams(randomSeed = 17, nodeBudget = budget), ObjectiveSense.MAXIMIZE),
        )

        val values = executions.mapValues { (_, execution) ->
            when (val result = assertIs<OpenTheoryExecution.Optimize>(execution).result) {
                is OpenTheoryOptimum.Optimal -> result.value
                is OpenTheoryOptimum.Bounded -> result.value
                else -> null
            }
        }

        assertEquals(executions.mapValues { BigFraction.of(bigIntOf(-1), bigIntOf(2)) }, values)
    }

    @Test
    fun `a numerical real maximum should reach its source optimum`() {
        val source = Problem.of(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(5, 5)),
            factors = listOf(ArrayMinMax.real(2, intArrayOf(0, 1), max = true)),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(1.0, 2.0, 3.0),
            semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = numericalSourceTolerance).resolve(),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, 1.0))

        val execution = BacktrackSolver.source(source).optimizeOpen(objective, sense = ObjectiveSense.MAXIMIZE)

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(BigFraction.ofLong(-2), optimum.value)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimum.assignment).sample
        assertEquals(listOf(5L), sample.ints.toList())
        assertEquals(maxOf(sample.reals[0], sample.reals[1]), sample.reals[2])
    }

    @Test
    fun `finite affine optimization should state the minimized bound that closed its gap`() {
        val source = Problem.of(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(0, 1) },
            factors = listOf(0 to 1, 1 to 2, 0 to 2).map { (first, second) ->
                Linear(intArrayOf(1, 1), intArrayOf(first, second), LinearOp.GE, 1)
            },
            semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = numericalSourceTolerance,
                optimalityTolerance = OptimalityTolerance(SemanticRational.ofLong(17))).resolve(),
        )
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(backtrack = BacktrackParams(
            randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
        )))

        val execution = BacktrackSolver.source(source).optimizeOpen(
            LinearObjective(intCoefficients = longArrayOf(-10, -12, -14, 0)), params, sense = ObjectiveSense.MAXIMIZE,
        )

        // The search starts at a cost of 36, and the least cost of 22 is within 17 of it. The free last column keeps
        // that least cost at an open node, where the gap prunes it.
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(listOf(36L, 22L).map(BigFraction::ofLong), listOf(optimum.value, optimum.gapBound))
    }

    @Test
    fun `finite affine optimization should report a timeout that trips while its root is propagated`() {
        val source = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1), IntDomain(0, 2))
        var expired = false
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                inertPropagation("The original source is checked at complete points.") { expired = true }
            },
        )

        val execution = BacktrackSolver.source(source).withProjectionProviders(providers).optimizeOpen(
            LinearObjective(intCoefficients = longArrayOf(1)),
            PolynomialTheoryParams(timeout = ExecutionControl { expired }),
        )

        val result = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(TerminationReason.Timeout, result.reason)
    }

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
                AllDifferent(intArrayOf(0, 1), 0, 3),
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
    fun `source solve should complete finitely with zero polynomial work allowance`() {
        val source = distinctProductSource(realLower = doubleArrayOf(1.0, 1.0))
        val params = heuristicParams(LocalSearchParams(maxFlips = 128, randomSeed = 17)).copy(maximumWork = 0)

        for (strategy in bothStrategies(source)) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(params)).assignment

            assertEquals("1", witness.intValue(0))
            assertTrue(witness.intValue(1).toLong() in listOf(0L, 2L))
        }
        assertTrue(source.intBounds.isOpenUpper(0))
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
    fun `compiled product should keep exact coordinates of both operands`() {
        val x = FloatHandle("x", 0.0, 2.0)
        val y = FloatHandle("y", 0.0, 2.0)
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(0.0, 2.0),
                "y" to FloatSpec(0.0, 2.0),
                "product" to NamedConstraint((x * y) eq 1.0),
            ),
        ).compile()
        val factor = compiled.problem.factors.filterIsInstance<Product>().single { it.isReal }
        for (strategy in listOf(BacktrackSolver.source(compiled), LocalSearchSolver.source(compiled))) {
            val witness = assertIs<OpenTheoryResult.Sat>(strategy.solve(seededEngines)).assignment
            val first = assertNotNull(witness.algebraicRealValue(factor.a))
            val second = assertNotNull(witness.algebraicRealValue(factor.b))
            val result = assertNotNull(witness.algebraicRealValue(factor.result))
            val arithmetic = AlgebraicArithmetic()

            assertEquals(0, arithmetic.compare(arithmetic.multiply(first, second), result))
            assertEquals(BigFraction.ONE, result.rational)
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
                assertTrue(result.stats.ls.moves.sum > 0)
            } else {
                assertIs<QuadraticOptimizationResult.Optimal>(result)
            }
            assertTrue(execution.nativeWork > 0)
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

            assertEquals(BigFraction.of(value, BIG_ONE), actual)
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
