package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.prepareSourceExecution
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.flatzinc.writeFlatZincSolution
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteExecutionRealTest {
    // Binary64 `0.01 * 200` exceeds the declared bound `2.0` by `3/72057594037927936`.
    private fun roundedBound(declarations: String, constraints: String) = """
        var 0.0..2.0: y;
        var 200..200: n;
        var 0.0..200.0: nf;
        $declarations
        constraint int2float(n, nf);
        constraint float_lin_eq([0.01, -1.0], [nf, y], 0.0);
        $constraints
        solve satisfy;
    """.trimIndent()

    private fun solveFlatZinc(
        overrides: SemanticOverrides,
        engine: FiniteEngine = FiniteEngine.FIXED,
        onSample: (Sample) -> Unit = {},
        declarations: String = "",
        constraints: String = "",
        source: String = roundedBound(declarations, constraints),
        floatPoints: Boolean = true,
        presolve: PresolveConfig = PresolveConfig.NONE,
        nodeBudget: NodeBudget? = null,
        onImprovement: (Sample) -> Unit = {},
        seed: Long? = null,
    ): FiniteSolveVerdict {
        val program = parseFlatZinc(source, semanticOverrides = overrides)
        val maximize = program.sourceProgram.solve is SolveDirective.Maximize
        val objective = program.sourceProgram.linearObjective()?.let { if (maximize) it.negated() else it }
        val invocation = program.prepareSourceExecution(SourceSetupRequest(program.sourceAttachment(),
            if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE, engine,
            objective = objective, maximize = maximize))
        if (invocation.route is SourceProblemRoute.Polynomial) return solvePolynomial(invocation, onSample)
        val request = SourceExecutionPolicy().finiteRequest(invocation.finiteShape(), engine,
            presolveConfig = presolve, cancellation = ExecutionControl.Never, randomSeed = seed,
            toleranceCheck = if (floatPoints) null else exactPointsOnly(program.sourceProgram.problem),
            nodeBudget = nodeBudget)

        return request.complete({ onImprovement(it.sample) }, onSample).verdict
    }

    private fun solvePolynomial(invocation: PreparedSourceInvocation, onSample: (Sample) -> Unit): FiniteSolveVerdict {
        val execution = SourceSetup.execute(
            SourceExecutionRequest(invocation, polynomial = PolynomialTheoryParams()),
        )
        val (verdict, assignment) = if (execution.work is RouteWork.Polynomial) {
            when (val result = assertPolynomial(execution)) {
                is OpenTheoryResult.Sat -> FiniteSolveVerdict.SAT to result.assignment
                is OpenTheoryResult.Unsat -> FiniteSolveVerdict.UNSAT to null
                is OpenTheoryResult.Unknown -> FiniteSolveVerdict.UNKNOWN to null
            }
        } else {
            val linear = assertLinear(execution)
            when (val result = assertIs<OpenTheoryExecution.Optimize>(linear).result) {
                is OpenTheoryOptimum.Optimal -> FiniteSolveVerdict.OPTIMAL to result.assignment
                is OpenTheoryOptimum.Infeasible -> FiniteSolveVerdict.UNSAT to null
                else -> FiniteSolveVerdict.UNKNOWN to null
            }
        }
        assignment?.let { onSample(assertIs<OpenTheoryAssignment.Sampled>(it).sample) }
        return verdict
    }

    @Test
    fun `a FlatZinc real completion should be accepted within the declared tolerance`() {
        val samples = ArrayList<Sample>()

        val verdict = solveFlatZinc(SemanticOverrides(), onSample = samples::add)

        assertEquals(FiniteSolveVerdict.SAT, verdict)
        assertNull(samples.single().exactReals)
    }

    @Test
    fun `fixed search should accept single variable float rows that conflict only within the slack`() {
        val source = "var 0.0..1.0: z; constraint float_eq(z,0.3); " +
            "constraint float_le(z,0.29999995); solve satisfy;"

        val verdict = solveFlatZinc(SemanticOverrides(), source = source)

        assertEquals(FiniteSolveVerdict.SAT, verdict)
    }

    // Float equalities a grid of step 1/1023 misses, with the value each source solution takes.
    private val floatEqualities = mapOf(
        "var 0.0..1.0: x; constraint float_eq(x, 0.5); solve satisfy;" to 0.5,
        "var 0.0..1.0: x; constraint float_lin_eq([3.0], [x], 1.0); solve satisfy;" to 1.0 / 3,
    )

    @Test
    fun `incomplete engines should satisfy a float equality the grid misses`() {
        val engines = listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)

        val values = engines.associateWith { engine ->
            floatEqualities.keys.map { source ->
                val samples = ArrayList<Sample>()
                solveFlatZinc(SemanticOverrides(), engine, samples::add, source = source,
                    nodeBudget = NodeBudget(64)) to
                    samples.last().approximateRealValue(0)
            }
        }

        assertEquals(engines.associateWith { floatEqualities.values.map { FiniteSolveVerdict.SAT to it } }, values)
    }

    @Test
    fun `incomplete engines should leave a bound only the slack admits undecided at zero tolerance`() {
        // The absolute value puts `y` in a component the grid would otherwise take.
        val engines = listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)

        val verdicts = engines.associateWith {
            solveFlatZinc(exact, it, declarations = "var 0.0..2.0: b;", constraints = "constraint float_abs(y, b);",
                nodeBudget = NodeBudget(64))
        }

        assertEquals(engines.associateWith { FiniteSolveVerdict.UNKNOWN }, verdicts)
    }

    private val unrelatedNonlinear = listOf(
        "constraint float_abs(a, b);",
        "constraint array_float_element(i, [0.25, 0.5], b);",
    )

    private fun solveWithUnrelated(relation: String, overrides: SemanticOverrides) = solveFlatZinc(overrides,
        declarations = "var -1.0..1.0: a; var 0.0..1.0: b; var 1..2: i;", constraints = relation)

    @Test
    fun `an unrelated nonlinear real relation should keep a FlatZinc completion within the declared tolerance`() {
        val verdicts = unrelatedNonlinear.associateWith { solveWithUnrelated(it, SemanticOverrides()) }

        assertEquals(unrelatedNonlinear.associateWith { FiniteSolveVerdict.SAT }, verdicts)
    }

    @Test
    fun `an unrelated nonlinear real relation should keep a zero FlatZinc tolerance exact`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        val verdicts = unrelatedNonlinear.associateWith { solveWithUnrelated(it, exact) }

        assertEquals(unrelatedNonlinear.associateWith { FiniteSolveVerdict.UNSAT }, verdicts)
    }

    private val slackRelations = listOf(
        "var 0.0..2.0: b;" to "constraint float_abs(y, b);",
        "var 1..2: i;" to "constraint array_float_element(i, [2.0, 1.0], y);",
        "var 1..3: k; var 1.0..3.0: kf; var 0.0..6.0: b;" to
            "constraint int2float(k, kf); constraint float_times(kf, y, b);",
    )

    private fun solveSlackRelations(overrides: SemanticOverrides) =
        slackRelations.associate { (declarations, relation) ->
            relation to solveFlatZinc(overrides, declarations = declarations, constraints = relation)
        }

    @Test
    fun `a real relation over a row that needs the slack should be judged within the declared tolerance`() {
        val verdicts = solveSlackRelations(SemanticOverrides())

        assertEquals(slackRelations.associate { it.second to FiniteSolveVerdict.SAT }, verdicts)
    }

    @Test
    fun `a real relation over a row that needs the slack should be refuted at zero tolerance`() {
        val verdicts = solveSlackRelations(SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        assertEquals(slackRelations.associate { it.second to FiniteSolveVerdict.UNSAT }, verdicts)
    }

    @Test
    fun `incomplete engines should complete a real relation over a row that needs the slack`() {
        val verdicts = listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS).associateWith { engine ->
            slackRelations.associate { (declarations, relation) ->
                relation to solveFlatZinc(SemanticOverrides(), engine, declarations = declarations,
                    constraints = relation, nodeBudget = NodeBudget(64))
            }
        }

        assertEquals(listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS).associateWith {
            slackRelations.associate { it.second to FiniteSolveVerdict.SAT }
        }, verdicts)
    }

    // Source acceptance that refuses every floating point.
    private fun exactPointsOnly(source: Problem) = capturedRealAcceptance(source, ExecutionControl.Never)?.let { base ->
        FiniteSourceAcceptance({ it.exactReals != null && base(it) }, permitsToleranceOptimum = true)
    }

    @Test
    fun `a leaf of linear rows should stay undecided when its float point is refused`() {
        val verdict = solveFlatZinc(SemanticOverrides(), floatPoints = false)

        assertEquals(FiniteSolveVerdict.UNKNOWN, verdict)
    }

    // An absolute value over an operand in [-2.0, 3.0] beside a row every k leaves slack: each leaf has the optimum.
    private fun absObjective(direction: String) = """
        var 1..2: k;
        var 1.0..2.0: kf;
        var -2.0..3.0: x;
        var 0.0..5.0: y;
        constraint int2float(k, kf);
        constraint float_lin_le([1.0, -1.0], [x, kf], 2.0);
        constraint float_abs(x, y);
        solve $direction;
    """.trimIndent()

    // Exact optima in the minimized frame the source objective reads: a maximum of 3.0 is -3.0.
    private val absOptima = mapOf("minimize y" to 0.0, "maximize y" to -3.0, "minimize x" to -2.0, "maximize x" to -3.0)

    // Outcomes by default. The leaf LP certifies the vertex of its envelope in three directions; maximizing `y` leaves
    // the envelope, so acceptance refuses its float point and the leaf stays undecided.
    private val absDefaultOutcomes = mapOf("minimize y" to (FiniteSolveVerdict.OPTIMAL to 0.0),
        "maximize y" to (FiniteSolveVerdict.UNKNOWN to null), "minimize x" to (FiniteSolveVerdict.OPTIMAL to -2.0),
        "maximize x" to (FiniteSolveVerdict.OPTIMAL to -3.0))

    @Test
    fun `a real product of indexed choices should reach its numerical optimum`() {
        val source = """
            var 1..3: a; var 1..3: b;
            var 0.0..2.0: p; var 0.0..2.0: q; var float: z;
            constraint array_float_element(a, [0.9, 1.1, 1.3], p);
            constraint array_float_element(b, [0.9, 1.1, 1.3], q);
            constraint int_ne(a, b);
            constraint float_times(p, q, z);
            solve maximize z;
        """.trimIndent()

        val reached = outcome(numerical, source)

        assertEquals(FiniteSolveVerdict.OPTIMAL, reached.first)
        assertEquals(-1.43, requireNotNull(reached.second), 1e-4)
    }

    @Test
    fun `a real product with its result as an operand should keep the selected affine equality`() {
        val source = """
            var 1..2: i; var 0.0..1.0: p; var -2.0..2.0: z;
            constraint array_float_element(i, [0.125, 0.25], p);
            constraint float_times(p, z, z);
            solve minimize z;
        """.trimIndent()

        val reached = outcome(numerical, source)

        assertEquals(FiniteSolveVerdict.OPTIMAL, reached.first)
        assertEquals(0.0, requireNotNull(reached.second), 1e-4)
    }

    @Test
    fun `overlapping float choices should keep a tolerated alternate member`() {
        val source = """
            var 1..2: i; var 0.0..2.0: p; var 90000.0..110000.0: q; var 100000.005..100000.005: z;
            constraint int_eq(i, 1);
            constraint array_float_element(i, [1.0, 1.00000005], p);
            constraint float_eq(q, 100000.0);
            constraint float_times(p, q, z);
            solve satisfy;
        """.trimIndent()

        assertEquals(FiniteSolveVerdict.SAT, outcome(numerical, source).first)
    }

    private val numerical = SemanticOverrides()
    private val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    // The verdict and the source objective at the last point [engine] publishes for [source]. Incomplete engines run a
    // short move budget, which completes candidates without exhausting the search.
    private fun outcome(
        overrides: SemanticOverrides,
        source: String,
        presolve: PresolveConfig = PresolveConfig.NONE,
        floatPoints: Boolean = true,
        engine: FiniteEngine = FiniteEngine.FIXED,
    ): Pair<FiniteSolveVerdict, Double?> {
        val samples = ArrayList<Sample>()
        val verdict = solveFlatZinc(overrides, engine, samples::add, source = source, floatPoints = floatPoints,
            presolve = presolve, nodeBudget = NodeBudget(64).takeIf { engine != FiniteEngine.FIXED },
            onImprovement = samples::add)
        val objective = parseFlatZinc(source).sourceProgram.linearObjective()
        return verdict to objective?.let { samples.lastOrNull()?.let(objective::evaluate) }
    }

    @Test
    fun `an absolute value objective should be proven only where the leaf LP settles it within tolerance`() {
        val reached = absDefaultOutcomes.keys.associateWith { outcome(numerical, absObjective(it)) }

        assertEquals(absDefaultOutcomes, reached)
    }

    @Test
    fun `backtracking should prove the optimum of a real objective over an absolute value exactly`() {
        val reached = absOptima.keys.associateWith { outcome(exact, absObjective(it)) }

        assertEquals(absOptima.mapValues { FiniteSolveVerdict.OPTIMAL to it.value }, reached)
    }

    // `m = max(a, b)` or `m = min(a, b)` with `a` in [0.0, 1.0] and `b` in [0.0, 2.0], beside an integer column.
    private fun extremum(relation: String, solve: String) = """
        var 1..2: k;
        var 0.0..1.0: a;
        var 0.0..2.0: b;
        var 0.0..3.0: m;
        constraint $relation(a, b, m);
        solve $solve;
    """.trimIndent()

    // Optima by default in the minimized frame of each extremum direction.
    private val extremumOutcomes = mapOf(
        ("float_max" to "minimize m") to (FiniteSolveVerdict.OPTIMAL to 0.0),
        ("float_max" to "maximize m") to (FiniteSolveVerdict.OPTIMAL to -2.0),
        ("float_min" to "minimize m") to (FiniteSolveVerdict.OPTIMAL to 0.0),
        ("float_min" to "maximize m") to (FiniteSolveVerdict.OPTIMAL to -1.0),
    )

    @Test
    fun `a real extremum objective should be proven optimal in every direction within tolerance`() {
        val reached = extremumOutcomes.keys.associateWith { (relation, solve) ->
            outcome(numerical, extremum(relation, solve))
        }

        assertEquals(extremumOutcomes, reached)
    }

    @Test
    fun `the default portfolio should optimize a real extremum without an arm fault`() {
        val faults = ArrayList<String>()
        val source = extremum("float_max", "minimize m")
        val program = parseFlatZinc(source, semanticOverrides = numerical)
        val objective = program.sourceProgram.linearObjective()
        val invocation = program.prepareSourceExecution(SourceSetupRequest(program.sourceAttachment(),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, objective = objective))
        val request = SourceExecutionPolicy().finiteRequest(invocation.finiteShape(), FiniteEngine.MIXED,
            presolveConfig = PresolveConfig.NONE, cancellation = ExecutionControl.Never,
            onPortfolioFault = { faults += it.toString() })

        val completed = request.complete()

        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        assertEquals(emptyList<String>(), faults)
    }

    @Test
    fun `a real extremum over a row that needs the slack should be judged within the declared tolerance`() {
        val source = roundedBound("var 0.0..1.0: z; var 0.0..2.0: m;", "constraint float_max(y, z, m);")

        assertEquals(FiniteSolveVerdict.SAT, outcome(numerical, source).first)
    }

    // The grid over the operand's [-2.0, 3.0] holds no zero, so only the original source reaches `y = 0`.
    @Test
    fun `local search should reach the minimum of an absolute value without an optimum claim`() {
        val reached = outcome(numerical, absObjective("minimize y"), engine = FiniteEngine.LOCAL_SEARCH)

        assertEquals(FiniteSolveVerdict.BEST_FOUND to 0.0, reached)
    }

    @Test
    fun `alns should reach the minimum of an absolute value without an optimum claim`() {
        val reached = outcome(numerical, absObjective("minimize y"), engine = FiniteEngine.ALNS)

        assertEquals(FiniteSolveVerdict.BEST_FOUND to 0.0, reached)
    }

    @Test
    fun `a real objective over an absolute value beyond the declared tolerance should be refuted`() {
        val source = """
            var 1..2: k;
            var -1.0..1.0: a;
            var 0.0..0.4: b;
            constraint float_abs(a, b);
            constraint float_eq(a, -0.5);
            solve minimize b;
        """.trimIndent()

        assertEquals(FiniteSolveVerdict.UNSAT, outcome(numerical, source).first)
    }

    @Test
    fun `a strict row and its opposing nonstrict row should be refuted under the default tolerance`() {
        val directions = listOf("satisfy", "maximize x", "minimize x")

        val verdicts = directions.associateWith { solve ->
            val source = "var 1..2: k; var 0.0..1.0: x; var 0.0..1.0: y; constraint float_lt(x, y); " +
                "constraint float_le(y, x); solve $solve;"
            outcome(numerical, source).first
        }

        assertEquals(directions.associateWith { FiniteSolveVerdict.UNSAT }, verdicts)
    }

    @Test
    fun `local search should publish every float disequality incumbent in decimals`() {
        val source = """
            var float: x;
            var float: y :: output_var;
            var 0..5: i;
            var 0..5: j;
            var 0..25: k;
            var 0.0..25.0: fk;
            constraint int_times(i, j, k);
            constraint int2float(k, fk);
            constraint float_lin_le([1.0, 1.0, 1.0], [x, y, fk], 10.0);
            constraint float_lin_ne([1.0, -1.0], [x, y], 0.0);
            constraint float_lin_le([-1.0, 1.0], [fk, y], 1.0);
            constraint int_le(3, k);
            solve maximize y;
        """.trimIndent()
        val program = parseFlatZinc(source)
        val samples = ArrayList<Sample>()

        solveFlatZinc(numerical, FiniteEngine.LOCAL_SEARCH, samples::add, source = source, presolve = PresolveConfig(),
            nodeBudget = NodeBudget(16), onImprovement = samples::add, seed = 17L)
        val rendered = samples.map { writeFlatZincSolution(program, it) }

        assertTrue(rendered.isNotEmpty())
    }

    @Test
    fun `a FlatZinc source without integer columns should be decided within the declared tolerance`() {
        val sources = mapOf(
            "within the slack" to "var 0.0..2.0: y; constraint float_lin_eq([3.0], [y], 6.0000000001); " +
                "solve satisfy;",
            "beyond the slack" to "var 0.0..2.0: y; constraint float_lin_eq([3.0], [y], 9.0); solve satisfy;",
            "optimum" to "var 0.0..2.0: y; var 0.0..5.0: z; constraint float_lin_eq([3.0], [y], 6.0000000001); " +
                "constraint float_lin_le([1.0, 1.0], [y, z], 4.5); solve maximize z;",
            "unbounded" to "var float: x; var float: y; constraint float_lin_le([1.0, -1.0], [x, y], 3.5); " +
                "solve maximize x;",
            "with Booleans" to "var bool: p; var bool: q; var 0.0..2.0: y; constraint bool_clause([p], [q]); " +
                "constraint float_lin_eq([3.0], [y], 6.0000000001); solve satisfy;",
        )

        val verdicts = sources.mapValues { (_, source) -> solveFlatZinc(SemanticOverrides(), source = source) }

        assertEquals(mapOf("within the slack" to FiniteSolveVerdict.SAT, "beyond the slack" to FiniteSolveVerdict.UNSAT,
            "optimum" to FiniteSolveVerdict.OPTIMAL, "unbounded" to FiniteSolveVerdict.UNBOUNDED,
            "with Booleans" to FiniteSolveVerdict.SAT), verdicts)
    }

    @Test
    fun `a mixed portfolio should solve a directly built model within its declared tolerance`() {
        // Exact arithmetic refutes `3 * y = 6.0000000001` over `y` in `[0, 2]`.
        val problem = tolerantReals(
            arrayOf(Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ,
                6.0000000001)),
            doubleArrayOf(0.0), doubleArrayOf(2.0),
        )

        val completed = plainRequest(
            problem, objective = null, FiniteEngine.MIXED, nodeBudget = NodeBudget(64), arms = 2,
        ).complete()

        assertEquals(FiniteSolveVerdict.SAT, completed.verdict)
    }

    // Each strict row keeps a 1e-6 margin, so their combined bound must admit a gap of at least 2e-6.
    private fun strictRows(bound: String, declarations: String = "", constraints: String = "") =
        "$declarations var 0.0..1.0: x; var 0.0..1.0: y; constraint float_lt(x, y); " +
            "constraint float_lin_lt([1.0, -1.0], [y, x], $bound); $constraints solve satisfy;"

    @Test
    fun `strict rows should refute gaps smaller than the fixed margin by default`() {
        val sources = mapOf(
            "sides held together" to strictRows("0.0000001"),
            "bound below twice the margin" to strictRows("0.0000015"),
            "with integers" to strictRows("0.00000015", "var 0..2: k;", "constraint int_le(k, 1);"),
        )

        val verdicts = sources.mapValues { (_, source) -> solveFlatZinc(SemanticOverrides(), source = source) }

        assertEquals(sources.mapValues { FiniteSolveVerdict.UNSAT }, verdicts)
    }

    @Test
    fun `satisfiable strict real inequalities should be decided in numerical mode`() {
        val cases = mapOf(
            "satisfy pinned" to ("var 0.0..10.0: x; var 0.0..10.0: y; constraint float_lt(x, y); " +
                "constraint float_eq(x, 1.0); solve satisfy;" to FiniteSolveVerdict.SAT),
            "minimize pinned" to ("var 0.0..10.0: x; var 0.0..10.0: y; constraint float_lt(x, y); " +
                "constraint float_eq(x, 1.0); solve minimize y;" to FiniteSolveVerdict.OPTIMAL),
            "minimize unpinned" to ("var 0.0..10.0: x; var 0.0..10.0: y; constraint float_lt(x, y); " +
                "solve minimize y;" to FiniteSolveVerdict.OPTIMAL),
            "satisfy unpinned" to ("var 0.0..10.0: x; var 0.0..10.0: y; constraint float_lt(x, y); " +
                "solve satisfy;" to FiniteSolveVerdict.SAT),
            "lin lt minimize" to ("var 0.0..10.0: x; var 0.0..10.0: y; " +
                "constraint float_lin_lt([1.0, -1.0], [x, y], 0.0); solve minimize y;" to FiniteSolveVerdict.OPTIMAL),
            "scaled lin lt minimize" to ("var 0.0..10.0: x; var 0.0..10.0: y; " +
                "constraint float_lin_lt([10.0, -10.0], [x, y], 0.0); solve minimize y;" to FiniteSolveVerdict.OPTIMAL),
        )

        for ((name, entry) in cases) {
            var witness: Sample? = null
            val verdict = solveFlatZinc(SemanticOverrides(), source = entry.first, onSample = { witness = it })
            assertEquals(entry.second, verdict, name)
            val sample = assertNotNull(witness, name)
            assertTrue(sample.approximateRealValue(0) < sample.approximateRealValue(1), "$name: $sample")
        }
    }

    @Test
    fun `conditional strict float comparison settled by presolve should refuse the boundary point`() {
        val source = """
            var 1..3: x :: output_var;
            var 1.0..3.0: f;
            constraint int2float(x, f);
            constraint float_le_reif(f, 1.0, false);
            solve satisfy;
        """.trimIndent()
        val configs = mapOf(
            "default" to PresolveConfig.DEFAULT,
            "without strengthen" to PresolveConfig.parse("default,-strengthen"),
        )

        for ((name, presolve) in configs) {
            var witness: Sample? = null
            val verdict = solveFlatZinc(
                SemanticOverrides(),
                source = source,
                presolve = presolve,
                onSample = { witness = it },
            )
            assertEquals(FiniteSolveVerdict.SAT, verdict, name)
            val sample = assertNotNull(witness, name)
            val x = sample.intValue(0)
            assertTrue(x == 2L || x == 3L, "$name: expected x in 2..3, got $x")
        }
    }

    @Test
    fun `float disequality at a range endpoint should refuse the boundary point`() {
        val cases = listOf(
            Triple(
                "lower endpoint",
                """
                    var 1..3: x :: output_var;
                    var 1.0..3.0: f;
                    constraint int2float(x, f);
                    constraint float_ne(f, 1.0);
                    solve satisfy;
                """.trimIndent(),
                setOf(2L, 3L),
            ),
            Triple(
                "upper endpoint",
                """
                    var 1..3: x :: output_var;
                    var 1.0..3.0: f;
                    constraint int2float(x, f);
                    constraint float_ne(f, 3.0);
                    solve satisfy;
                """.trimIndent(),
                setOf(1L, 2L),
            ),
        )
        val configs = mapOf(
            "default" to PresolveConfig.DEFAULT,
            "without strengthen" to PresolveConfig.parse("default,-strengthen"),
        )

        for ((label, source, allowed) in cases) {
            for ((name, presolve) in configs) {
                var witness: Sample? = null
                val verdict = solveFlatZinc(
                    SemanticOverrides(),
                    source = source,
                    presolve = presolve,
                    onSample = { witness = it },
                )
                assertEquals(FiniteSolveVerdict.SAT, verdict, "$label / $name")
                val sample = assertNotNull(witness, "$label / $name")
                val x = sample.intValue(0)
                assertTrue(x in allowed, "$label / $name: expected x in $allowed, got $x")
            }
        }
    }

    @Test
    fun `a real relation violated beyond the declared tolerance should be refuted`() {
        val verdict = solveFlatZinc(SemanticOverrides(), declarations = "var -1.0..1.0: a; var 0.0..0.4: b;",
            constraints = "constraint float_abs(a, b); constraint float_eq(a, -0.5);")

        assertEquals(FiniteSolveVerdict.UNSAT, verdict)
    }

    private val independentFloatBlockVars = """
        var -4.0..4.0: x :: output_var;
        var -4.0..4.0: y :: output_var;
        var 0..2: i :: output_var;
        var 0.0..2.0: fi;
        var bool: b1 :: output_var;
        var bool: b0 :: output_var;
    """.trimIndent()

    private val independentFloatBlockConstraints = """
        constraint int2float(i,fi);
        constraint float_lin_le([3.0,-0.5],[x,y],-2.5);
        constraint float_lin_lt([-3.0,3.0],[y,fi],-4.5);
        constraint float_lin_lt_reif([-3.0,-1.5],[x,y],-0.5,b1);
        constraint bool_clause([b1],[b0]);
    """.trimIndent()

    @Test
    fun `satisfiable float model with an independent clause should solve under source tolerance`() {
        val cases = listOf(
            "single active block" to "$independentFloatBlockVars\n$independentFloatBlockConstraints\nsolve satisfy;",
            "multiple active blocks" to """
                $independentFloatBlockVars
                var bool: c0 :: output_var;
                var bool: c1 :: output_var;
                $independentFloatBlockConstraints
                constraint bool_clause([c0, c1], []);
                constraint bool_clause([], [c0, c1]);
                solve satisfy;
            """.trimIndent(),
        )
        for ((label, source) in cases) {
            val program = parseFlatZinc(source)
            val policy = assertNotNull(program.problem.semantics.effective.feasibilityTolerance)
            for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
                var witness: Sample? = null
                val verdict = solveFlatZinc(
                    SemanticOverrides(), engine = engine, onSample = { witness = it }, source = source,
                    presolve = PresolveConfig.DEFAULT, seed = 0L,
                )

                assertEquals(FiniteSolveVerdict.SAT, verdict, "$label / $engine")
                val sample = assertNotNull(witness, "$label / $engine")
                assertIs<Verification.Accepted<*, *>>(
                    verifyCapturedRealTolerance(program.problem, sample, policy, ExecutionControl.Never, false),
                    "$label / $engine",
                )
                assertTrue(sample.intValue(program.intVarsByName.getValue("i")) in 0L..2L)
                assertTrue(
                    sample.boolValue(program.boolVarsByName.getValue("b1")) ||
                        !sample.boolValue(program.boolVarsByName.getValue("b0")),
                )
            }
        }
    }

    @Test
    fun `optimization float model with an independent clause should prove optimum under source tolerance`() {
        val source = "$independentFloatBlockVars\n$independentFloatBlockConstraints\nsolve minimize i;"
        val program = parseFlatZinc(source)
        val policy = assertNotNull(program.problem.semantics.effective.feasibilityTolerance)
        val objective = assertNotNull(program.sourceProgram.linearObjective())
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            val improvements = ArrayList<Sample>()
            val verdict = solveFlatZinc(
                SemanticOverrides(), engine = engine, onSample = improvements::add, source = source,
                presolve = PresolveConfig.DEFAULT, onImprovement = improvements::add, seed = 0L,
            )

            assertEquals(FiniteSolveVerdict.OPTIMAL, verdict, "$engine")
            val sample = assertNotNull(improvements.lastOrNull(), "$engine")
            assertIs<Verification.Accepted<*, *>>(
                verifyCapturedRealTolerance(program.problem, sample, policy, ExecutionControl.Never, false),
                "$engine",
            )
            assertEquals(0L, sample.intValue(program.intVarsByName.getValue("i")), "$engine")
            val scores = improvements.map(objective::evaluateExact)
            assertTrue(scores.zipWithNext().all { (a, b) -> b < a }, "$engine")
        }
    }

    @Test
    fun `independent blocks whose row scaling diverges from the whole model should preserve source acceptance`() {
        val source = """
            var 0..10: k1 :: output_var;
            var 0..10: k2 :: output_var;
            var 0..1: flag :: output_var;
            var 0.0..1.0: fflag;
            var 0.0..2.0: x :: output_var;
            constraint int_lin_le([100, 101], [k1, k2], 500);
            constraint int_lin_le([-1, -1], [k1, k2], -1);
            constraint int2float(flag, fflag);
            constraint float_lin_le([-0.5, -0.5], [x, fflag], -1.00000008);
            solve satisfy;
        """.trimIndent()
        val program = parseFlatZinc(source)
        val policy = assertNotNull(program.problem.semantics.effective.feasibilityTolerance)
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            var witness: Sample? = null
            val verdict = solveFlatZinc(
                SemanticOverrides(), engine = engine, onSample = { witness = it }, source = source,
                presolve = PresolveConfig.NONE, seed = 0L,
            )

            assertEquals(FiniteSolveVerdict.SAT, verdict, "$engine")
            val sample = assertNotNull(witness, "$engine")
            assertIs<Verification.Accepted<*, *>>(
                verifyCapturedRealTolerance(program.problem, sample, policy, ExecutionControl.Never, false),
                "$engine",
            )
            assertEquals(1L, sample.intValue(program.intVarsByName.getValue("flag")), "$engine")
            val k1 = sample.intValue(program.intVarsByName.getValue("k1"))
            val k2 = sample.intValue(program.intVarsByName.getValue("k2"))
            assertTrue(k1 + k2 >= 1L)
            assertTrue(100L * k1 + 101L * k2 <= 500L)
        }
    }
}
