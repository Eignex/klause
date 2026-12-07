package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.prepareSourceExecution
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.flatzinc.writeFlatZincSolution
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.acceptsPublished
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialToleranceTest {
    // Over the declared ranges the least product is 2 and the least square 1, so an upper bound just below either is
    // met only within the slack.
    private fun product(bound: String) = """
        var 1.0..1.5: x;
        var 2.0..3.0: w;
        var -10.0..$bound: z;
        constraint float_times(x, w, z);
        solve satisfy;
    """.trimIndent()

    private fun power(bound: String) = """
        var 1.0..2.0: x;
        var -10.0..$bound: y;
        constraint float_pow(x, 2.0, y);
        solve satisfy;
    """.trimIndent()

    private val withinTolerance = mapOf("product" to product("1.99999995"), "power" to power("0.99999995"))

    private val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    private fun execute(
        source: String,
        overrides: SemanticOverrides = SemanticOverrides(),
        params: PolynomialTheoryParams = PolynomialTheoryParams(),
    ): SourceExecutionResult {
        val program = parseFlatZinc(source, semanticOverrides = overrides)
        val original = program.sourceProgram
        val minimized = original.linearObjective()
        val maximize = original.solve is SolveDirective.Maximize
        val objective = if (maximize) minimized?.negated() else minimized
        val invocation = program.prepareSourceExecution(SourceSetupRequest(program.sourceAttachment(),
            if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK, objective = objective, maximize = maximize))
        return SourceSetup.execute(SourceExecutionRequest(invocation, polynomial = params))
    }

    private fun verdict(source: String, overrides: SemanticOverrides = SemanticOverrides()): String? =
        when (val result = execute(source, overrides)) {
            is SourceExecutionResult.Polynomial -> result.result.result::class.simpleName
            is SourceExecutionResult.Refuted -> "Unsat"
            else -> result::class.simpleName
        }

    @Test
    fun `an exactly feasible product should publish an exact point at zero tolerance`() {
        val source = product("2.5")

        val point = assertIs<OpenTheoryResult.Sat>(
            assertIs<SourceExecutionResult.Polynomial>(execute(source, exact)).result.result).assignment

        val (x, w, z) = List(3) { assertNotNull(assertNotNull(point.algebraicRealValue(it)).rational) }
        assertEquals(z, x * w)
    }

    @Test
    fun `relations satisfiable only within the tolerance should be satisfied by default`() {
        val verdicts = withinTolerance.mapValues { verdict(it.value) }

        assertEquals(withinTolerance.mapValues { "Sat" }, verdicts)
    }

    @Test
    fun `relations satisfiable only within the tolerance should be refuted at zero tolerance`() {
        val verdicts = withinTolerance.mapValues { verdict(it.value, exact) }

        assertEquals(withinTolerance.mapValues { "Unsat" }, verdicts)
    }

    @Test
    fun `a product violated beyond the tolerance should be refuted by default`() {
        assertEquals("Unsat", verdict(product("1.9999")))
    }

    @Test
    fun `a power violated beyond the tolerance should be refuted by default`() {
        assertEquals("Unsat", verdict(power("0.9999")))
    }

    @Test
    fun `a negative base satisfiable only within the tolerance should be satisfied by default`() {
        val cube = """
            var -2.0..-1.0: x;
            var -0.99999995..10.0: y;
            constraint float_pow(x, 3.0, y);
            solve satisfy;
        """.trimIndent()

        assertEquals("Sat", verdict(cube))
    }

    @Test
    fun `a false activator should keep the exact complement of its row`() {
        val reified = """
            var 0.0..2.0: x;
            var 0.0..4.0: y;
            var bool: b;
            constraint float_le_reif(x, 1.0, b);
            constraint bool_clause([], [b]);
            constraint float_lt(x, 1.0);
            constraint float_times(x, x, y);
            solve satisfy;
        """.trimIndent()

        assertEquals("Unsat", verdict(reified))
    }

    @Test
    fun `a point satisfiable only within the tolerance should print floats the source acceptance admits`() {
        val source = withinTolerance.getValue("product")

        val point = assertIs<OpenTheoryResult.Sat>(
            assertIs<SourceExecutionResult.Polynomial>(execute(source)).result.result).assignment

        assertPublishedPoint(source, SemanticOverrides(), point)
    }

    private fun assertPublishedPoint(source: String, overrides: SemanticOverrides, point: OpenTheoryAssignment) {
        val program = parseFlatZinc(source, semanticOverrides = overrides).sourceProgram
        val lines = writeFlatZincSolution(program, point).lines()
        val reals = DoubleArray(program.problem.numRealVars)
        for ((name, coordinate) in program.floatVarsByName) {
            reals[coordinate.varId] = lines.single { it.startsWith("$name = ") }
                .substringAfter(" = ").removeSuffix(";").toDouble()
        }
        val problem = program.problem
        val policy = assertNotNull(problem.semantics.effective.feasibilityTolerance)
        val bools = BooleanArray(problem.numBoolVars, point::boolValue)
        val ints = LongArray(problem.numIntVars) { point.intValue(it).toLong() }
        assertTrue(RealToleranceScope.of(problem).acceptsPublished(problem, Sample(bools, ints, reals),
            policy, ExecutionControl.Never), lines.joinToString("\n"))
    }

    @Test
    fun `a widened decision stopped at its limit should leave the source undecided`() {
        val params = PolynomialTheoryParams(maximumWork = WIDENING_LIMIT)

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(withinTolerance.getValue("product"),
            params = params))

        assertIs<OpenTheoryResult.Unknown>(result.result.result)
    }

    private val relative = SemanticOverrides(feasibilityTolerance = SourceTolerance(
        relative = SemanticRational.of(bigIntOf(1L), bigIntOf(8L))))

    private fun cancellingRow(x: String, solve: String = "satisfy") = """
        var $x: x;
        var -0.75..-0.75: y;
        var float: z;
        constraint float_lin_le([1.0, 1.0], [x, y], 0.0);
        constraint float_times(x, x, z);
        solve $solve;
    """.trimIndent()

    @Test
    fun `a zero bound row should admit slack from mixed sign activity`() {
        val source = """
            var 1.0..1.25: x;
            var -0.75..-0.75: y;
            constraint float_lin_le([1.0, 1.0], [x, y], 0.0);
            constraint float_times(x, x, x);
            solve satisfy;
        """.trimIndent()

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(source, relative))

        val point = assertIs<OpenTheoryResult.Sat>(result.result.result).assignment
        assertPublishedPoint(source, relative, point)
    }

    @Test
    fun `a zero bound row beyond the relative tolerance should be refuted`() {
        assertEquals("Unsat", verdict(cancellingRow("2.0..3.0"), relative))
    }

    @Test
    fun `a wider zero bound row should count each signed term magnitude`() {
        val source = """
            var 1.0..1.25: x;
            var -0.5..-0.5: y;
            var 0.25..0.25: w;
            constraint float_lin_le([1.0, 1.0, -1.0], [x, y, w], 0.0);
            constraint float_times(x, x, x);
            solve satisfy;
        """.trimIndent()

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(source, relative))

        assertPublishedPoint(source, relative, assertIs<OpenTheoryResult.Sat>(result.result.result).assignment)
    }

    @Test
    fun `a relative model should prove the refutation found by discrete presolve`() {
        val source = """
            var 0..10: i;
            var 0..10: j;
            var 1.0..2.0: x;
            var float: z;
            constraint int_lin_le([1, 1], [i, j], 1);
            constraint int_lin_le([-1, -1], [i, j], -2);
            constraint float_times(x, x, z);
            solve satisfy;
        """.trimIndent()

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(source, relative))

        assertTrue(assertNotNull(result.preparationStats).infeasible)
        assertIs<OpenTheoryResult.Unsat>(result.result.result)
    }

    @Test
    fun `opposite sign product and result should be refuted below unit relative tolerance`() {
        val source = """
            var 1.0..2.0: x;
            var -2.0..-1.0: z;
            constraint float_times(x, x, z);
            solve satisfy;
        """.trimIndent()

        assertEquals("Unsat", verdict(source, relative))
    }

    @Test
    fun `an aliased product result should use both roles in the relative residual`() {
        val source = """
            var 0.8..0.85: x;
            constraint float_times(x, x, x);
            solve satisfy;
        """.trimIndent()

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(source, relative))

        assertPublishedPoint(source, relative, assertIs<OpenTheoryResult.Sat>(result.result.result).assignment)
    }

    @Test
    fun `the exact presolve refutation should not prevent a relative optimum`() {
        val source = """
            var 1.0..2.0: x;
            var -1.0..-1.0: y;
            constraint float_lin_eq([1.0, 1.0], [x, y], 0.0);
            constraint float_lin_eq([1.0, 1.0], [x, y], 0.125);
            constraint float_times(x, x, x);
            solve minimize x;
        """.trimIndent()
        val refuted = assertIs<SourceExecutionResult.Refuted>(execute(source, exact))
        assertTrue(assertNotNull(refuted.preparationStats).infeasible)

        val result = assertIs<SourceExecutionResult.Quadratic>(execute(source, relative))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(BigFraction.of(bigIntOf(7L), bigIntOf(8L)), optimum.incumbent.value.rational)
    }

    @Test
    fun `a relative optimum should improve on the exact optimum`() {
        val source = cancellingRow("0.0..2.0", "maximize x")
        val thirds = SemanticOverrides(feasibilityTolerance = SourceTolerance(
            relative = SemanticRational.of(bigIntOf(1L), bigIntOf(3L))))

        val result = assertIs<SourceExecutionResult.Quadratic>(execute(source, thirds))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(BigFraction.ofLong(2), optimum.incumbent.value.rational)
    }

    @Test
    fun `relative lowering should respect an exhausted caller allowance`() {
        val result = assertIs<SourceExecutionResult.Polynomial>(
            execute(cancellingRow("2.0..3.0"), relative, PolynomialTheoryParams(maximumWork = 1)))

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result.result.result).reason)
        assertEquals(1L, result.result.stats.workSpent)
    }

    @Test
    fun `a relative band with an unprintable singleton should leave the source undecided`() {
        val source = """
            var 0.0..1.0: x;
            var float: y;
            constraint float_lin_le([3.0], [x], 0.875);
            constraint float_lin_le([-21.0], [x], -8.0);
            constraint float_times(x, y, y);
            solve satisfy;
        """.trimIndent()

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(source, relative))

        assertEquals(TerminationReason.RepresentationDeclined, assertIs<OpenTheoryResult.Unknown>(
            result.result.result).reason)
    }

    private val leastRoot = power("10.0").replace("solve satisfy;", "solve minimize x;")

    private val publicationTolerance = SemanticOverrides(feasibilityTolerance = SourceTolerance(
        absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(2L))))

    private val publicationSource = """
        var 0.0..1.0: x;
        var bool: third;
        var bool: printable;
        var float: y;
        constraint float_lin_le_reif([3.0], [x], 0.5, third);
        constraint float_lin_le_reif([-3.0], [x], -1.5, third);
        constraint float_le_reif(x, -0.125, printable);
        constraint float_le_reif(0.875, x, printable);
        constraint bool_not(printable, third);
        constraint float_times(x, y, y);
        solve satisfy;
    """.trimIndent()

    @Test
    fun `an empty shrunken band should still allow a printable full band witness`() {
        val program = parseFlatZinc(publicationSource, semanticOverrides = publicationTolerance).sourceProgram
        val source = program.problem
        val scale = BigFraction.of(bigIntOf(255L), bigIntOf(256L))
        val shrunken = source.preparePolynomialExecutionPlan(widening = PolynomialTolerance.of(source, scale))

        val restricted = OpenTheoryPipeline.execute(shrunken.polynomialRequest(), engine = FiniteEngine.BACKTRACK)
        val result = assertIs<SourceExecutionResult.Polynomial>(execute(publicationSource, publicationTolerance))

        assertIs<OpenTheoryResult.Unsat>(restricted.result)
        val point = assertIs<OpenTheoryResult.Sat>(result.result.result).assignment
        assertTrue("x = 0.375;" in writeFlatZincSolution(program, point).lines())
    }

    @Test
    fun `a printable incumbent should keep the full band objective bound`() {
        val result = assertIs<SourceExecutionResult.Quadratic>(
            execute(publicationSource.replace("solve satisfy;", "solve minimize x;"), publicationTolerance))

        val point = assertIs<QuadraticOptimizationResult.BestFound>(result.result.result)
        assertEquals(BigFraction.of(bigIntOf(1L), bigIntOf(3L)), point.bound?.value?.rational)
        assertEquals(BigFraction.of(bigIntOf(3L), bigIntOf(8L)), point.incumbent.value.rational)
    }

    private val unrepresentableSource = """
        var 0.0..1.0: x;
        var float: y;
        constraint float_lin_le([3.0], [x], 0.5);
        constraint float_lin_le([-3.0], [x], -1.5);
        constraint float_times(x, y, y);
        solve satisfy;
    """.trimIndent()

    @Test
    fun `a full band with only unrepresentable points should leave publication undecided`() {
        val result = assertIs<SourceExecutionResult.Polynomial>(execute(unrepresentableSource, publicationTolerance))

        assertEquals(TerminationReason.RepresentationDeclined, assertIs<OpenTheoryResult.Unknown>(
            result.result.result).reason)
    }

    private val decimalBand = """
        var 0.0..1.0: x;
        var float: y;
        constraint float_le(x, 0.3750000000000001);
        constraint float_le(0.6250000000000001, x);
        constraint float_times(x, y, y);
        solve satisfy;
    """.trimIndent()
    private val decimalBandSlack = SemanticRational.of(bigIntOf(1L), bigIntOf(8L))

    @Test
    fun `a binary witness whose decimal text violates the full band should stay undecided`() {
        val tolerance = SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute = decimalBandSlack))

        val result = assertIs<SourceExecutionResult.Polynomial>(execute(decimalBand, tolerance))

        assertIs<OpenTheoryResult.Unknown>(result.result.result)
    }

    @Test
    fun `unit relative tolerance should admit a zero objective with mixed slack`() {
        val source = decimalBand.replace("solve satisfy;", "solve minimize x;")
        val tolerance = SemanticOverrides(feasibilityTolerance = SourceTolerance(
            absolute = decimalBandSlack, relative = SemanticRational.of(bigIntOf(1L), bigIntOf(1L)),
        ))

        val result = assertIs<SourceExecutionResult.Quadratic>(execute(source, tolerance))

        assertEquals(BigFraction.ZERO, assertIs<QuadraticOptimizationResult.Optimal>(
            result.result.result).incumbent.value.rational)
    }

    // Equilibration scales `300x` by 2^-8 and `-3x` by 2^-2, so an absolute 1/8 admits 1/2 on the lower row and
    // 32 on the upper one. Rows of `300x` and `-300x` share 2^-8, where an absolute 1/32 admits 8 and the relative
    // part dominates.
    private val adjacentSource = unrepresentableSource.replace("[3.0], [x], 0.5", "[300.0], [x], 99.5")
    private fun adjacentTolerance(absoluteDenominator: Long) = SemanticOverrides(
        feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(absoluteDenominator)),
            relative = SemanticRational.of(bigIntOf(1L), bigIntOf(10L)),
        ),
    )

    @Test
    fun `an adjacent printable optimum should preserve its exact coordinate`() {
        val source = adjacentSource.replace("solve satisfy;", "solve minimize x;")
        val program = parseFlatZinc(source, semanticOverrides = adjacentTolerance(8L)).sourceProgram

        val result = assertIs<SourceExecutionResult.Quadratic>(execute(source, adjacentTolerance(8L)))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        val point = optimum.incumbent
        val output = writeFlatZincSolution(program, OpenTheoryAssignment.Sampled(point.sample)).lines()
        assertTrue("x = 0.33333333333333337;" in output)
        assertTrue("% klause-exact: x = 1/3;" in output)
        assertTrue("% klause-exact: _objective = 1/3;" in output)
        assertEquals(BigFraction.ofDouble(0.33333333333333337), point.value.rational)
        assertTrue(optimum.gapClosed)
        assertEquals(QuadraticClaim.Bound, optimum.certificate.claim)
    }

    @Test
    fun `a relative row should bound the maximized mixed tolerance objective`() {
        val source = adjacentSource.replace("[-3.0], [x], -1.5", "[-300.0], [x], -100.0")
            .replace("solve satisfy;", "solve maximize x;")

        val result = assertIs<SourceExecutionResult.Quadratic>(execute(source, adjacentTolerance(32L)))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(BigFraction.of(bigIntOf(199L), bigIntOf(540L)), optimum.bound.value.rational)
    }

    private fun recoverUnrepresentable(params: PolynomialTheoryParams): PolynomialTheoryExecution {
        val program = parseFlatZinc(unrepresentableSource, semanticOverrides = publicationTolerance)
        val source = program.sourceProgram.problem
        val tolerance = assertNotNull(PolynomialTolerance.of(source))
        val full = source.preparePolynomialExecutionPlan(widening = tolerance).polynomialRequest()
        val publication = PolynomialPublicationAttempt(tolerance, integerColumns = full.resolvedModel().integerColumns)
        executePolynomial(full, PolynomialTheoryParams(), FiniteEngine.BACKTRACK, 1, publication)
        return full.recoverPublication(assertNotNull(publication.exclusion), params, FiniteEngine.BACKTRACK, 1).attempt
    }

    @Test
    fun `publication recovery should leave the source undecided on native work exhaustion`() {
        val result = recoverUnrepresentable(PolynomialTheoryParams(maximumWork = 1))

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result.result).reason)
    }

    @Test
    fun `publication recovery should honor cancellation after charging preparation`() {
        var work = 0L
        val control = ExecutionControl(Cancellation { work > 0L }, WorkMeter { work += it })

        val result = recoverUnrepresentable(PolynomialTheoryParams(cancellation = control))

        assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(result.result).reason)
    }

    @Test
    fun `the exact square optimum should not close the widened objective`() {
        val source = """
            var -1.0..1.0: x;
            var float: y;
            var bool: positive;
            constraint float_times(x, x, y);
            constraint float_lt_reif(0.0, y, positive);
            constraint bool_clause([], [positive]);
            solve minimize x;
        """.trimIndent()

        val widened = optimum(source).value.rational

        assertTrue(assertNotNull(widened).toDouble() in -0.000317..-0.000315)
    }

    private fun optimum(source: String, overrides: SemanticOverrides = SemanticOverrides()): QuadraticIncumbent =
        assertIs<QuadraticOptimizationResult.WithIncumbent>(
            assertIs<SourceExecutionResult.Quadratic>(execute(source, overrides)).result.result).incumbent

    @Test
    fun `a minimization should report the exact optimum at zero tolerance`() {
        val result = assertIs<SourceExecutionResult.Quadratic>(execute(leastRoot, exact))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(BigFraction.ONE, optimum.incumbent.value.rational)
    }

    @Test
    fun `a minimization should report the optimum within the tolerance by default`() {
        val value = assertNotNull(optimum(leastRoot).value.rational)

        assertTrue(value < BigFraction.ONE && value >= BigFraction.ONE - SLACK)
    }

    @Test
    fun `a minimization satisfiable only within the tolerance should attain its optimum by default`() {
        val result = assertIs<SourceExecutionResult.Quadratic>(execute(
            power("0.99999995").replace("solve satisfy;", "solve minimize x;")))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertTrue(assertNotNull(optimum.incumbent.value.rational) >= BigFraction.ONE - SLACK)
    }

    @Test
    fun `a widened optimum should report the objective of the floats it prints`() {
        val incumbent = optimum(leastRoot)

        assertEquals(BigFraction.ofDouble(incumbent.sample.approximateRealValue(0)), incumbent.value.rational)
    }

    @Test
    fun `a zero tolerance should declare no widening`() {
        val source = withinTolerance.getValue("product")
        val problem = parseFlatZinc(source, semanticOverrides = exact).sourceProgram.problem

        assertNull(PolynomialTolerance.of(problem))
    }

    @Test
    fun `a declared tolerance should leave the routed formula exact`() {
        val program = parseFlatZinc(withinTolerance.getValue("product"))
        val invocation = program.prepareSourceExecution(SourceSetupRequest(program.sourceAttachment(),
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK))

        val route = assertIs<SourceProblemRoute.PolynomialTheory>(invocation.engineRoute)

        assertNull(route.request.resolvedModel().tolerance)
    }

    private companion object {
        // Less native work than the widened refutation of the product takes.
        const val WIDENING_LIMIT = 100L

        val SLACK: BigFraction = BigFraction.of(bigIntOf(1L), bigIntOf(10_000_000L))
    }
}
