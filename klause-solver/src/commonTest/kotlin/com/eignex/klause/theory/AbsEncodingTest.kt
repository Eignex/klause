package com.eignex.klause.theory
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solver.evidence.absSourceWitnessContext
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.pipeline.linear.OpenExactNeighborhood
import com.eignex.klause.solver.pipeline.linear.openWitnessVerifier
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class AbsEncodingTest {
    @Test
    fun `scalar absolute value source checks should preserve a wide exact output magnitude`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            declaredIntDomains = openIntDomains(2),
            factors = arrayOf(
                Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, bigIntOf(Long.MIN_VALUE)),
                Linear(intArrayOf(1), arrayOf(BIG_ONE), LinearOp.EQ, parseBigInt("9223372036854775808")),
                Abs(0, 1),
            ),
        )
        val relation = source.factors.filterIsInstance<Abs>().single()
        val invocation = EngineInvocation(source.prepareExecutionPlan(), ModelIdentity.of(source))

        val result = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source)
            .solve(BacktrackParams(randomSeed = 0L)))
        val sample = result.assignment.toSample(source)

        assertEquals("-9223372036854775808", result.assignment.intValue(relation.operand))
        assertEquals("9223372036854775808", result.assignment.intValue(relation.result))
        assertEquals(SourceEvidenceCheck.Checked, invocation.checkWitness(sample, ExecutionControl.Never))
        assertIs<Verification.Accepted<*, *>>(openWitnessVerifier(source, null).verify(Candidate(sample, null)))
    }

    @Test
    fun `polynomial participation should agree with exact native absolute value checks`() {
        val source = realProblem(
            Abs(0, 1),
            Product.mixed(0, 0, 1),
            intDomains = Array(2) { IntDomain(-2, 2) },
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(0.0, 0.0),
        )
        val model = assertNotNull(source.prepareExecutionPlan().polynomialModel)

        model.assertAbsoluteValueTruth()
    }

    @Test
    fun `absolute value should install a complete linear relation beyond its relaxation`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            declaredIntDomains = openIntDomains(2),
            factors = arrayOf(
                Abs(0, 1),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 2),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, -2),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 2),
            ),
        )
        val relation = source.factors.filterIsInstance<Abs>().single()

        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

        assertIs<LinearForm.Relaxation>(relation.linearForm)
        assertEquals(EncoderSupport.EQUIVALENT, BuiltInEncoderProvider.select(relation, EncodingTarget.LINEAR).support)
        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `refuted absolute value conditions should not contaminate their feasible sibling`() {
        val input = admitSmt(
            "(declare-const b Bool) (declare-const x Int) " +
                "(assert (= (abs x) 2)) (assert (or b (= x 0)))",
        )
        val source = input.model
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = source.prepareExecutionPlan())
        queries.use {
            assertIs<NeighborhoodResult.Refuted>(it.checkAt(mapOf(0 to false)))
            assertIs<NeighborhoodResult.Undecided>(it.checkAt(mapOf(0 to true), stop = ExecutionControl { true }))

            val sample = assertIs<NeighborhoodResult.Witness>(it.checkAt(mapOf(0 to true))).sample

            assertTrue(sample.boolValue(0))
            assertTrue(sample.exactIntValue(input.intVarNames.getValue("x")).toString() in setOf("-2", "2"))
        }
    }

    @Test
    fun `sign conditions should retract across exact absolute value queries`() {
        val input = admitSmt(
            "(declare-const b Bool) (declare-const x Int) " +
                "(assert (= (abs x) 2)) (assert (= b (>= x 0)))",
        )
        val source = input.model
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = source.prepareExecutionPlan())

        queries.use {
            for ((positive, expected) in listOf(true to "2", false to "-2", true to "2")) {
                val outcome = it.checkAt(mapOf(0 to positive))
                val sample = assertIs<NeighborhoodResult.Witness>(outcome).sample

                assertEquals(expected, sample.exactIntValue(input.intVarNames.getValue("x")).toString())
            }
        }
    }

    @Test
    fun `polynomial completion should preserve exact algebraic absolute values`() {
        val source = realProblem(
            Product.real(0, 0, 2),
            Abs.real(0, 1),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, -1.0),
            realLower = doubleArrayOf(-2.0, 0.0, 2.0),
            realUpper = doubleArrayOf(0.0, 2.0, 2.0),
        )

        val result = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source)
            .solve(BacktrackParams(randomSeed = 0L)))

        val arithmetic = AlgebraicArithmetic()
        val operand = assertNotNull(result.assignment.algebraicRealValue(0))
        val magnitude = assertNotNull(result.assignment.algebraicRealValue(1))
        assertEquals(0, arithmetic.compare(arithmetic.negate(operand), magnitude))
        assertTrue(arithmetic.compare(magnitude, arithmetic.rational(BigFraction.ONE)) > 0)
    }

    @Test
    fun `exact FlatZinc absolute value should retain the native relation at a rational point`() {
        val parsed = parseFlatZinc(
            """var -2.0..2.0: x; var 0.0..2.0: y;
                constraint float_abs(x,y); constraint float_lin_eq([3.0],[x],-1.0); solve satisfy;""",
            exactFloats = true,
        )
        val relation = parsed.problem.factors.filterIsInstance<Abs>().single { it.isReal }

        val result = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(parsed.problem)
            .solve(BacktrackParams(randomSeed = 0L)))

        assertEquals("-1/3", result.assignment.realValue(relation.operand))
        assertEquals("1/3", result.assignment.realValue(relation.result))
    }

    @Test
    fun `exact real absolute value should reject a point permitted by its relaxation`() {
        val parsed = parseFlatZinc(
            """var -2.0..2.0: x; var 0.0..2.0: y; constraint float_abs(x,y);
                constraint float_eq(x,0.0); constraint float_eq(y,1.0); solve satisfy;""",
            exactFloats = true,
        )
        assertIs<LinearForm.Relaxation>(parsed.problem.factors.filterIsInstance<Abs>().single { it.isReal }.linearForm)

        val result = BacktrackSolver.source(parsed.problem).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `real absolute value aliases should exclude negative source coordinates`() {
        val parsed = parseFlatZinc(
            """var -2.0..2.0: x; constraint float_abs(x,x);
                constraint float_lt(x,0.0); solve satisfy;""",
            exactFloats = true,
        )

        val result = BacktrackSolver.source(parsed.problem).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `real absolute value should retract a contradictory reified source condition`() {
        val parsed = parseFlatZinc(
            """var bool: zero; var -2.0..2.0: x; var 0.0..2.0: y;
                constraint float_abs(x,y); constraint float_eq(y,1.0);
                constraint float_eq_reif(x,0.0,zero); solve satisfy;""",
            exactFloats = true,
        )
        val source = parsed.problem
        val relation = source.factors.filterIsInstance<Abs>().single { it.isReal }
        val boolean = parsed.boolVarsByName.getValue("zero")
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = source.prepareExecutionPlan())
        queries.use {
            assertIs<NeighborhoodResult.Refuted>(it.checkAt(mapOf(boolean to true)))
            val stopped = it.checkAt(mapOf(boolean to false), stop = ExecutionControl { true })
            assertIs<NeighborhoodResult.Undecided>(stopped)

            val sample = assertIs<NeighborhoodResult.Witness>(it.checkAt(mapOf(boolean to false))).sample

            val values = assertNotNull(sample.exactReals)
            assertEquals(BigFraction.ONE, values[relation.result])
            assertTrue(values[relation.operand] in listOf(BigFraction.ONE, BigFraction.MINUS_ONE))
            assertEquals(source.numRealVars, values.size)
        }
    }

    @Test
    fun `wide absolute value should reject a joint conflict admitted by its implied inequalities`() {
        val scale = parseBigInt("9223372036854775808")
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            declaredIntDomains = openIntDomains(1),
            factors = arrayOf(
                Abs(WideAffineInt(mapOf(0 to scale), BIG_ZERO), WideAffineInt(emptyMap(), scale)),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, -1),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 1),
            ),
        )
        val relation = source.factors.filterIsInstance<Abs>().single { it.isAffine }

        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

        assertIs<LinearForm.Relaxation>(relation.linearForm)
        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `wide absolute value conditions should retract across refutation cancellation and feasible siblings`() {
        val scale = parseBigInt("9223372036854775808")
        val source = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            declaredIntDomains = openIntDomains(1),
            factors = arrayOf(
                Abs(WideAffineInt(mapOf(0 to scale), BIG_ZERO), WideAffineInt(emptyMap(), scale)),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
        )
        val prepared = source.prepareExecutionPlan()
        val binding = EngineInvocation(prepared, ModelIdentity.of(source))
        val context = assertNotNull(source.absSourceWitnessContext(LinearObjective(), ExecutionControl.Never))
        val sourceChecker = assertNotNull(context.semanticsChecker)
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = prepared, invocation = { binding })
        queries.use {
            assertIs<NeighborhoodResult.Refuted>(it.checkAt(mapOf(0 to false)))
            assertIs<NeighborhoodResult.Undecided>(it.checkAt(mapOf(0 to true), stop = ExecutionControl { true }))

            val sample = assertIs<NeighborhoodResult.Witness>(it.checkAt(mapOf(0 to true))).sample

            assertTrue(sample.boolValue(0))
            assertTrue(sample.exactIntValue(0).toString() in setOf("-1", "1"))
            assertTrue(source.factors.filterIsInstance<Abs>().single { it.isAffine }.isSatisfied(sample::exactIntValue))
            assertEquals(SourceEvidenceCheck.Checked, binding.checkWitness(sample, ExecutionControl.Never))
            val rejected = sample.copy(bools = sample.bools.also { values -> values[0] = false })
            assertEquals(
                SourceEvidenceCheck.Checked,
                sourceChecker.witness(sample, context.scope, ExecutionControl.Never),
            )
            assertIs<SourceEvidenceCheck.Rejected>(
                sourceChecker.witness(rejected, context.scope, ExecutionControl.Never),
            )
        }
    }

    @Test
    fun `wide absolute value polynomial participation should preserve the complete relation`() {
        val scale = parseBigInt("9223372036854775808")
        val source = realProblem(
            Abs(WideAffineInt(mapOf(0 to scale), BIG_ZERO), WideAffineInt(mapOf(1 to scale), BIG_ZERO)),
            Product.mixed(0, 0, 1),
            intDomains = Array(2) { IntDomain(-2, 2) },
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(0.0, 0.0),
        )
        val model = assertNotNull(source.prepareExecutionPlan().polynomialModel)
        assertEquals(0, model.encodingAttributions.first().sourceFactorIndex)

        model.assertAbsoluteValueTruth()
    }

    private fun SharedPolynomialModel.assertAbsoluteValueTruth() {
        for (input in -2L..2L) {
            for (output in -2L..2L) {
                val values = longArrayOf(input, output)
                val fixed = mutableMapOf(0 to 0L, 1 to 0L)
                for ((id, column) in integerColumns) fixed[column] = values[id]

                val truth = truthAt(service.formula, fixed)

                val expected = if (kotlin.math.abs(input) == output) PolynomialFormula.TRUE else PolynomialFormula.FALSE
                assertEquals(expected, truth)
            }
        }
    }

    private fun openIntDomains(count: Int): SourceIntDomains = SourceIntDomains.ofBounds(
        IntBounds.fromFiniteBounds(
            LongArray(count),
            LongArray(count),
            openLo = BooleanArray(count) { true },
            openHi = BooleanArray(count) { true },
            packedOpenLo = null,
            packedOpenHi = null,
        ),
    )
}
