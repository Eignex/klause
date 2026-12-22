package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.smtlib.SmtValue
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.localsearch.Move
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.io.StringCharSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourceSetupTest {
    @Test
    fun `one product source should isolate optional bounds and assumptions across preparations`() {
        val source = admitSmt(
            "(declare-const |x value| Int) (declare-const y Int) " +
                "(assert (<= 1 |x value| 2)) (assert (= y (+ |x value| 1))) (assert (<= (* |x value| y) 6))",
        )
        val x = source.intVarNames.getValue("|x value|")
        val y = source.intVarNames.getValue("y")
        val optional = PresolveBudget(1).orSpent(ExecutionControl.Never)
        val finite = SourceSetupRequest(source.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK)
        val open = SourceSetupRequest(source.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
            boundCancellation = optional)

        val first = SourceSetup.prepare(finite)
        val second = SourceSetup.prepare(open)
        val last = SourceSetup.prepare(finite)

        assertIs<SourceProblemRoute.NativeFormula>(second.route)
        assertSame(source.model, assertNotNull(second.preparedPlan).originalSource)
        val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(assumptions = Assumptions.None.withInt(x, 1L)),
        ))
        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(second, params)))
        val point = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals(listOf(SmtValue.Integer("1"), SmtValue.Integer("2")),
            source.reconstructModel(point).values.map { it.second })

        for (invocation in listOf(first, last)) {
            val route = assertIs<SourceProblemRoute.Finite>(invocation.route)
            assertSame(source.model, route.preparedPlan.originalSource)
            val pins = BacktrackParams(randomSeed = 0L, assumptions = Assumptions.None.withInt(x, 2L))
            val result = SourceSetup.execute(SourceExecutionRequest(invocation,
                finiteRequest = { FiniteSolveRequest(it, SourceFiniteControls.Backtrack(pins)) }))
            val completed = assertIs<FiniteSolveOutcome.Completed>(assertIs<SourceExecutionResult.Finite>(result)
                .result.outcome)
            assertEquals(listOf(SmtValue.Integer("2"), SmtValue.Integer("3")),
                source.reconstructModel(assertNotNull(completed.bestSample)).values.map { it.second })
        }
        assertTrue(source.model.intBounds.isOpenUpper(y))
    }

    @Test
    fun `optional bound exhaustion should leave an exact product with its original witness`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (= x 2)) (assert (= y (+ x 1))) (assert (= (* x y) 6)) " +
                "(assert (= (div y 2) 1)) (assert (= (mod y 2) 1))",
        )
        val budget = PresolveBudget(1)
        val optional = budget.orSpent(ExecutionControl.Never)
        val invocation = SourceSetup.prepare(SourceSetupRequest(source.source, ExecutionOperation.SATISFY,
            FiniteEngine.BACKTRACK, boundCancellation = optional))

        assertTrue(optional())
        assertIs<SourceProblemRoute.NativeFormula>(invocation.route)
        assertSame(source.model, assertNotNull(invocation.preparedPlan).originalSource)
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))
        val execution = assertIs<SourceExecutionResult.Polynomial>(result)
        val point = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals("2", point.intValue(source.intVarNames.getValue("x")))
        assertEquals("3", point.intValue(source.intVarNames.getValue("y")))
    }

    @Test
    fun `a containing stop during product bounding should prevent required admission`() {
        val source = admitSmt(
            "(declare-const n Int) (declare-const m Int) (declare-const x Real) " +
                "(assert (and (>= m 0) (<= m 1) (= n (+ m 1)))) " +
                "(assert (= (* (to_real n) x) 4))",
        )
        var stopped = false
        val optional = object : ExecutionControl() {
            override val accounting = WorkMeter { stopped = true }
        }
        val invocation = SourceSetup.prepare(SourceSetupRequest(source.source, ExecutionOperation.SATISFY,
            FiniteEngine.BACKTRACK, cancellation = ExecutionControl { stopped }, boundCancellation = optional))

        assertTrue(stopped)
        val plan = assertNotNull(invocation.preparedPlan)
        assertEquals(PreparedPlanDecline.RESOURCE, plan.decline)
        assertSame(source.model, plan.originalSource)
    }

    @Test
    fun `a transient containing stop during optional closure should remain visible to required setup`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (<= 1 x 3)) (assert (= y (+ x 1))) (maximize (* y y))",
        )
        var charged = false
        var interrupted = false
        val control = object : ExecutionControl() {
            override val accounting = WorkMeter { charged = true }
            override fun isCancelled(): Boolean {
                if (!charged || interrupted) return false
                interrupted = true
                return true
            }
        }

        val invocation = SourceSetup.prepare(SourceSetupRequest(source.source, FiniteEngine.BACKTRACK,
            assertNotNull(source.quadraticObjective), source.sense, cancellation = control))

        assertTrue(interrupted)
        val result = assertIs<SourceExecutionResult.Declined>(SourceSetup.execute(SourceExecutionRequest(invocation)))
        assertEquals(TerminationReason.Cancelled, result.reason)
    }

    @Test
    fun `guarded unit penalties preserve exact costs through source reconstruction`() {
        val document = Dimacs.parseWcnf("h 1 2 0\n2 0\n5 1 0\n7 -2 0\n3 -1 0\n")
        val guarded = Sample(booleanArrayOf(true, true, false, true, true), longArrayOf())

        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(document), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
        ))
        val shape = invocation.finiteShape()
        val objective = assertNotNull(shape.linearObjective)
        val mapping = assertNotNull(shape.preparedPlan.finiteSourceMapping)
        val witness = mapping.reconstructFrom(shape.problem, guarded)
        val exactCost = assertNotNull(invocation.exactObjectiveValue)

        assertEquals(document.numOriginalBoolVars, witness.numBoolVars)
        assertEquals(exactCost(witness), objective.evaluateExact(guarded))
    }

    @Test
    fun `unit costs above double integer precision retain the weighted objective`() {
        val document = Dimacs.parseWcnf("h 1 2 0\n9007199254740992 0\n1 1 0\n1 -2 0\n")

        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(document), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
        ))

        val weighted = assertNotNull(invocation.finiteShape().preparedPlan.weightedClauses)
        assertEquals(document.numOriginalBoolVars, weighted.numOriginalBoolVars)
        assertEquals(document.fixedCost, weighted.fixedCost)
    }

    @Test
    fun `a caller score should survive deferred source preparation`() {
        val document = Dimacs.parse("p cnf 2 1\n1 2 0")
        val score = Objective { sample -> sample.bools.count { it }.toDouble() }

        val invocation = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(document), FiniteEngine.BACKTRACK, score),
        )
        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))

        val finite = assertIs<SourceExecutionResult.Finite>(result).result
        val outcome = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertEquals(1, assertNotNull(outcome.bestSample).bools.count { it })
    }

    @Test
    fun `a caller score should not replace an objective its source states`() {
        val document = Dimacs.parseWcnf("h 1 2 0\n5 1 0\n")

        assertFailsWith<IllegalArgumentException> {
            SourceSetup.prepare(SourceSetupRequest(
                SourceAttachment(document), FiniteEngine.BACKTRACK, Objective { 0.0 },
            ))
        }
    }

    @Test
    fun `caller quadratic objective should survive deferred source preparation`() {
        val document = Dimacs.parse("p cnf 2 1\n1 2 0")
        val quadratic = com.eignex.klause.ir.QuadraticObjectiveSpec(
            listOf(
                com.eignex.klause.ir.QuadraticObjectiveTerm(
                    com.eignex.klause.ir.QuadraticCoefficient.ONE,
                    com.eignex.klause.ir.QuadraticVariable.Bool(com.eignex.klause.ir.SourceBoolId(0)),
                ),
            ),
        )

        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(document),
                FiniteEngine.BACKTRACK,
                quadratic,
                com.eignex.klause.ir.ObjectiveSense.MINIMIZE,
            ),
        )

        assertEquals(quadratic, invocation.sourceQuadraticObjective)
    }

    @Test
    fun `captured integer orientations should survive caller mutation until heuristic construction`() {
        val source = Problem(0, 2, arrayOf(IntDomain(0, 1), IntDomain(10, 20)),
            arrayOf(Element(0, 1, longArrayOf(10, 20), arrIsVars = false, indexOffset = 0)))
        val outputs = intArrayOf(1)
        val attachment = SourceAttachment(source, outputs, emptyList())
        outputs[0] = 0
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            attachment, ExecutionOperation.SATISFY, FiniteEngine.LOCAL_SEARCH,
        ))
        val shape = invocation.finiteShape()
        val preparation = FinitePipeline.prepare(FinitePipelineRequest(
            shape.problem, FiniteEngine.LOCAL_SEARCH, null, PresolveConfig.NONE, preparedPlan = shape.preparedPlan,
        ))
        val assignment = Assignment(0, 2)
        assignment.setInt(0, 1)
        assignment.setInt(1, 10)

        val view = assertNotNull(invocation.heuristicHints(
            preparation.problem, null, preparation.sourceMapping, ExecutionControl.Never,
            setOf(ExecutionStrategy.LOCAL_SEARCH), assertNotNull(preparation.executionPlan).capabilities,
        ))
        assertNotNull(view.sweep).sweep(assignment, source.finiteIntDomains(), source.factors)

        assertEquals(20L, assignment.intValue(1))
        assertNull(shape.definitionalSweep)
    }

    @Test
    fun `an unpriced fold should remain searched while its objective gradient follows captured inputs`() {
        val source = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(0, false), Lit.make(1, false))),
        ))
        val inputs = intArrayOf(Lit.make(0, true), Lit.make(1, true))
        val folds = mutableListOf(BoolFoldDefinition(2, inputs, true))
        val attachment = SourceAttachment(source, intArrayOf(), folds)
        inputs[0] = Lit.make(0, false)
        folds.clear()
        val canonical = LinearObjective(boolWeights = longArrayOf(0, 0, 1))
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            attachment, ExecutionOperation.OPTIMIZE, FiniteEngine.LOCAL_SEARCH, canonical,
        ))
        val shape = invocation.finiteShape()
        val preparation = FinitePipeline.prepare(FinitePipelineRequest(
            shape.problem, FiniteEngine.LOCAL_SEARCH, shape.linearObjective, PresolveConfig.NONE,
            preparedPlan = shape.preparedPlan,
        ))
        val assignment = Assignment(3, 0)
        assignment.setBool(1, true)

        val view = assertNotNull(invocation.heuristicHints(
            preparation.problem, preparation.objective, preparation.sourceMapping, ExecutionControl.Never,
            setOf(ExecutionStrategy.LOCAL_SEARCH), assertNotNull(preparation.executionPlan).capabilities,
        ))

        assertNull(view.sweep)
        assertEquals(1.0, assertNotNull(view.objective).deltaIfApplied(assignment, Move.BoolFlip(0)))
    }

    @Test
    fun `complete only construction should not spend work inferring captured definitions`() {
        val source = Problem(0, 2, arrayOf(IntDomain(0, 1), IntDomain(10, 20)),
            arrayOf(Element(0, 1, longArrayOf(10, 20), arrIsVars = false, indexOffset = 0)))
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, intArrayOf(1), emptyList()), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        val shape = invocation.finiteShape()
        val preparation = FinitePipeline.prepare(FinitePipelineRequest(
            shape.problem, FiniteEngine.BACKTRACK, null, PresolveConfig.NONE, preparedPlan = shape.preparedPlan,
        ))
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val view = invocation.heuristicHints(
            preparation.problem, null, preparation.sourceMapping, stop,
            setOf(ExecutionStrategy.COMPLETE), assertNotNull(preparation.executionPlan).capabilities,
        )

        assertNull(view)
        assertEquals(0L, charged)
    }

    @Test
    fun `setup should retain baked source providers unless explicitly replaced`() {
        val selections = mutableMapOf<EncodingTarget, Int>()
        val providers = FactorProjectionProviders(
            encoder = EncoderProvider { factor, target ->
                selections[target] = (selections[target] ?: 0) + 1
                BuiltInEncoderProvider.select(factor, target)
            },
        )
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2)),
        ).bake(providers)

        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )

        assertSame(providers, assertNotNull(invocation.preparedPlan).factorProjections?.providers)
        assertEquals(3, selections.size)
        assertTrue(selections.values.all { it == 1 })
        val replacements = mutableMapOf<EncodingTarget, Int>()
        val replacement = FactorProjectionProviders(
            encoder = EncoderProvider { factor, target ->
                replacements[target] = (replacements[target] ?: 0) + 1
                BuiltInEncoderProvider.select(factor, target)
            },
        )

        val overridden = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
                providers = replacement,
            ),
        )

        assertSame(replacement, assertNotNull(overridden.preparedPlan).factorProjections?.providers)
        assertEquals(3, replacements.size)
        assertTrue(replacements.values.all { it == 1 })
        assertTrue(selections.values.all { it == 1 })
    }

    @Test
    fun `a FlatZinc source with real columns should take the lane its tolerance and rows admit`() {
        val rows = "var 0.0..2.0: y; constraint float_lin_le([3.0], [y], 6.0); solve satisfy;"
        val strict = "var 0.0..2.0: x; var 0.0..2.0: y; constraint float_lt(x, y); solve satisfy;"
        val mixedStrict = "var 0..2: k; var 0.0..2.0: x; var 0.0..2.0: y; " +
            "constraint float_lin_le([1.0], [y], 1.5); constraint float_lt(x, y); " +
            "constraint int_le(k, 1); solve satisfy;"
        val numerical = SemanticOverrides()
        val sources = mapOf(
            "numerical rows" to Triple(rows, numerical, ExecutionOperation.SATISFY),
            "exact rows" to Triple(rows, SemanticOverrides(feasibilityTolerance = SourceTolerance()),
                ExecutionOperation.SATISFY),
            "all solutions" to Triple(rows, numerical, ExecutionOperation.ENUMERATE),
            "numerical strict row" to Triple(strict, numerical, ExecutionOperation.SATISFY),
            "exact strict row" to Triple(strict, SemanticOverrides(feasibilityTolerance = SourceTolerance()),
                ExecutionOperation.SATISFY),
            "numerical strict row with integers" to Triple(mixedStrict, numerical, ExecutionOperation.SATISFY),
            "exact strict row with integers" to Triple(mixedStrict,
                SemanticOverrides(feasibilityTolerance = SourceTolerance()), ExecutionOperation.SATISFY),
            "numerical disequality" to Triple("var 0.0..1.0: y; constraint float_ne(y, 1.0); solve satisfy;",
                numerical, ExecutionOperation.SATISFY),
            "numerical reified row" to Triple("var bool: p; var 0.0..2.0: y; " +
                "constraint float_lin_le_reif([1.0], [y], 1.0, p); solve satisfy;", numerical,
                ExecutionOperation.SATISFY),
        )

        val routes = sources.mapValues { (_, source) ->
            val program = parseFlatZinc(source.first, semanticOverrides = source.second)
            SourceSetup.prepare(SourceSetupRequest(program.sourceAttachment(), source.third,
                FiniteEngine.FIXED)).route::class.simpleName
        }

        assertEquals(mapOf("numerical rows" to "Finite", "exact rows" to "OpenTheory", "all solutions" to "OpenTheory",
            "numerical strict row" to "Finite", "exact strict row" to "OpenTheory",
            "numerical strict row with integers" to "Finite", "exact strict row with integers" to "OpenTheory",
            "numerical disequality" to "OpenTheory",
            "numerical reified row" to "OpenTheory"), routes)
    }

    @Test
    fun `a FlatZinc real extremum should take the finite lane only under a positive tolerance`() {
        val sources = mapOf(
            "real" to "var 0.0..1.0: a; var 0.0..2.0: b; var 0.0..3.0: m; constraint float_max(a, b, m); " +
                "solve satisfy;",
            "with integers" to "var 1..2: k; var 0.0..1.0: a; var 0.0..2.0: b; var 0.0..3.0: m; " +
                "constraint float_min(a, b, m); solve satisfy;",
        )
        val modes = mapOf("numerical" to SemanticOverrides(),
            "exact" to SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        val routes = sources.flatMap { (name, source) ->
            modes.map { (mode, overrides) ->
                val program = parseFlatZinc(source, semanticOverrides = overrides)
                "$mode $name" to SourceSetup.prepare(SourceSetupRequest(program.sourceAttachment(),
                    ExecutionOperation.SATISFY, FiniteEngine.FIXED)).route::class.simpleName
            }
        }.toMap()

        assertEquals(mapOf("numerical real" to "Finite", "exact real" to "OpenTheory",
            "numerical with integers" to "Finite", "exact with integers" to "OpenTheory"), routes)
    }

    @Test
    fun `maximization should retain source units while finite execution minimizes its negation`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(3), constant = 7)
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK)) {
            val invocation = SourceSetup.prepare(
                SourceSetupRequest(
                    SourceAttachment(source),
                    ExecutionOperation.OPTIMIZE,
                    engine,
                    objective,
                    maximize = true,
                )
            )
            val shape = invocation.finiteShape()
            val publications = ArrayList<Sample>()

            val result = FinitePipeline.solve(
                FiniteSolveRequest(
                    shape, engine, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                    presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                    randomSeed = 3, defaultArms = 1, lpConfig = LpConfig.OFF,
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                    solveBudgetMillis = null, allSolutions = false, solutionCap = null, deadlineExceeded = { false },
                    onEvent = null, onPortfolioEvent = null,
                ),
                FiniteSolveCallbacks(publications::add, { publications += it.sample })
            )

            assertSame(objective, assertNotNull(invocation.preparedPlan).objective)
            assertEquals(
                -13L,
                assertNotNull(shape.linearObjective).evaluateLong(
                    Sample(BooleanArray(0), longArrayOf(2)),
                )
            )
            val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
            assertEquals(13L, objective.evaluateLong(assertNotNull(outcome.bestSample)))
            assertEquals(13L, objective.evaluateLong(publications.last()))
        }
    }

    @Test
    fun `maximization should select exact execution for unrepresentable word normalization`() {
        val source = Problem(1, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        for (objective in listOf(
            LinearObjective(boolWeights = longArrayOf(Long.MIN_VALUE)),
            LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE)),
            LinearObjective(constant = Long.MIN_VALUE),
        )) {
            val request = SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
                objective,
                maximize = true,
            )

            val invocation = SourceSetup.prepare(request)

            assertIs<SourceProblemRoute.NativeFormula>(invocation.route)
            assertSame(objective, invocation.sourceObjective)
            assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
        }
    }

    @Test
    fun `an enumeration cap of one should retain its captured operation`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.ENUMERATE,
                FiniteEngine.FIXED,
            ),
        )
        val shape = invocation.finiteShape()
        val publications = ArrayList<Sample>()
        val request = FiniteSolveRequest(
            shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
            presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
            randomSeed = 3, defaultArms = 1, lpConfig = LpConfig.OFF,
            zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
            solveBudgetMillis = null, allSolutions = false, solutionCap = 1, deadlineExceeded = { false },
            onEvent = null, onPortfolioEvent = null,
        )

        FinitePipeline.solve(request, FiniteSolveCallbacks(publications::add, {}))

        assertEquals(ExecutionOperation.ENUMERATE, request.operation)
        assertEquals(1, publications.size)
        assertFailsWith<IllegalArgumentException> {
            invocation.requireFiniteExecution(shape, FiniteEngine.FIXED, ExecutionOperation.SATISFY)
        }
    }

    @Test
    fun `a captured invocation should reject another source or engine binding`() {
        val first = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )
        val second = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )

        assertFailsWith<IllegalArgumentException> {
            first.requireFiniteExecution(second.finiteShape(), FiniteEngine.FIXED, ExecutionOperation.SATISFY)
        }
        assertFailsWith<IllegalArgumentException> {
            first.requireFiniteExecution(first.finiteShape(), FiniteEngine.LOCAL_SEARCH, ExecutionOperation.SATISFY)
        }
    }

    @Test
    fun `a stopped setup should not be restarted with an unlimited execution token`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        var stopped = false
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
                cancellation = ExecutionControl { stopped },
            ),
        )
        stopped = true
        var publications = 0

        val request = FiniteSolveRequest(
            invocation.finiteShape(), FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
            presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
            randomSeed = 3, defaultArms = 1, lpConfig = LpConfig.OFF,
            zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
            solveBudgetMillis = null, allSolutions = false, solutionCap = null, deadlineExceeded = { false },
            onEvent = null, onPortfolioEvent = null,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ publications++ }, {}))
        stopped = false
        val retry = FinitePipeline.solve(request, FiniteSolveCallbacks({ publications++ }, {}))

        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(retry.outcome).verdict)
        assertSame(source, result.preparation.problem)
        assertEquals(0, publications)
    }

    @Test
    fun `an admitted heuristic view should follow original definition hints`() {
        val program = parseFlatZinc(
            "var -3..3: x; var 0..3: a; " +
                "constraint int_abs(x,a) :: defines_var(a); solve minimize a;",
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(program.problem, program.definitionHints),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.LOCAL_SEARCH,
                assertNotNull(program.linearObjective()),
            ),
        )
        val shape = invocation.finiteShape()
        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                shape.problem,
                FiniteEngine.LOCAL_SEARCH,
                shape.linearObjective,
                PresolveConfig.NONE,
                preparedPlan = shape.preparedPlan,
            ),
        )

        val view = assertNotNull(
            invocation.heuristicHints(
                preparation.problem,
                preparation.objective,
                preparation.sourceMapping,
                ExecutionControl.Never,
                setOf(ExecutionStrategy.LOCAL_SEARCH),
                assertNotNull(preparation.executionPlan).capabilities,
            ),
        )
        val objective = assertNotNull(view.objective)
        val assignment = Assignment(program.problem.numBoolVars, program.problem.numIntVars)
        val x = program.intVarsByName.getValue("x")
        assignment.setInt(x, -3)

        assertEquals(-2.0, objective.deltaIfApplied(assignment, Move.IntSet(x, 1)))
        assertNull(shape.localSearchObjective)
        assertNull(shape.definitionalSweep)
    }

    @Test
    fun `source rewrites should retain only hints for direct execution coordinates`() {
        val program = parseFlatZinc(
            "var -3..3: x; var 0..3: a; var -2..4: t; " +
                "constraint int_abs(x,a) :: defines_var(a); " +
                "constraint int_lin_eq([1,-1],[x,t],-1) :: defines_var(t); solve minimize a;",
        )
        val x = program.intVarsByName.getValue("x")
        val t = program.intVarsByName.getValue("t")
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(
                    program.problem,
                    program.definitionHints,
                    SearchHints(listOf(SearchGroup(intArrayOf(), intArrayOf(t, x)))),
                ),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.LOCAL_SEARCH,
                assertNotNull(program.linearObjective()),
            ),
        )
        val shape = invocation.finiteShape()

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                shape.problem,
                FiniteEngine.LOCAL_SEARCH,
                shape.linearObjective,
                PresolveConfig.parse("affine"),
                explicitPresolveConfig = true,
                preparedPlan = shape.preparedPlan,
            ),
        )
        val coordinates = assertNotNull(assertNotNull(preparation.sourceMapping).retainedCoordinates())
        val search = assertNotNull(assertNotNull(shape.searchHints).remapped(coordinates, ExecutionControl.Never))
        val view = assertNotNull(
            invocation.heuristicHints(
                preparation.problem,
                preparation.objective,
                preparation.sourceMapping,
                ExecutionControl.Never,
                setOf(ExecutionStrategy.LOCAL_SEARCH),
                assertNotNull(preparation.executionPlan).capabilities,
            ),
        )

        assertEquals(-1, coordinates.int(t))
        assertEquals(listOf(x), search.tiers.single().intVars.toList())
        assertSame(program.problem, assertNotNull(preparation.executionPlan).originalSource)
        assertSame(preparation.problem, assertNotNull(preparation.executionPlan).model)
        assertNotNull(view.objective)
    }
}
