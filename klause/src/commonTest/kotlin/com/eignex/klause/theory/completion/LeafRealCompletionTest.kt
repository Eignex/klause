package com.eignex.klause.theory.completion

import com.eignex.klause.backtrack.tolerantAcceptance
import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.relaxation.leafRealFeasibility
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LeafRealCompletionTest {

    // x + k = 2.5 and x ≤ 1 over a continuous x in [0, 10] and an integer k in [0, 5].
    private val problem = realProblem(
        Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 2.5),
        realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
        intDomains = arrayOf(IntDomain(0, 5)),
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(10.0),
    )

    private fun candidate(k: Long, x: Double) = Sample(BooleanArray(0), longArrayOf(k), doubleArrayOf(x))

    @Test
    fun `cancellation after exact point recovery should withhold the witness and charge the attempt`() {
        var stopped = false
        val completion = LeafRealCompletion(problem, objective = null)
        completion.observeLp = { _, _ -> stopped = true }

        val result = completion.complete(candidate(2, 0.4), ExecutionControl { stopped })

        assertTrue(assertIs<Completion.Undecided>(result).work > 0L)
    }

    @Test
    fun `a refutation should name the rows its proof combines`() {
        // k = 0 forces x = 2.5 through the first row, which the second row's x ≤ 1 forbids.
        val completion = LeafRealCompletion(problem, objective = null).complete(candidate(0, 1.0),
            ExecutionControl.Never)

        val refuted = assertIs<Completion.Refuted>(completion)
        assertEquals(setOf(0, 1), refuted.factors.toSet())
    }

    @Test
    fun `a refutation within tolerance should name the rows the LP proof combines`() {
        val tenth = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(10)))
        val tolerant = Problem(0, 1, arrayOf(IntDomain(0, 5)), problem.factors + Linear(intArrayOf(), doubleArrayOf(),
            intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 5.0), numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0), realUpper = doubleArrayOf(10.0, 10.0),
            semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
                feasibilityTolerance = tenth).resolve())
        val acceptance = FiniteSourceAcceptance(assertNotNull(capturedRealAcceptance(tolerant, ExecutionControl.Never)),
            permitsToleranceOptimum = true)

        val completion = LeafRealCompletion(tolerant, null, acceptance)
            .complete(Sample(BooleanArray(0), longArrayOf(0), doubleArrayOf(1.0, 0.0)), ExecutionControl.Never)

        assertEquals(setOf(0, 1), assertIs<Completion.Refuted>(completion).factors.toSet())
    }

    @Test
    fun `a candidate that violates a fractional row over integers should be refuted by that row`() {
        val rows = listOf(
            Linear(intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(), LinearOp.GE, 0.5, strict = true),
            Linear(intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(), LinearOp.GE, 0.75),
        )
        for (row in rows) {
            for (cost in listOf(0.0, 1.0)) {
                val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(Abs.real(0, 1), row), numRealVars = 2,
                    realLower = doubleArrayOf(0.0, 0.0), realUpper = doubleArrayOf(10.0, 10.0))
                val objective = LinearObjective(realCoefficients = doubleArrayOf(cost, 0.0))
                val completion = LeafRealCompletion(source, objective)

                val violating = completion.complete(candidate(1, 0.0), ExecutionControl.Never)
                val satisfying = completion.complete(candidate(2, 0.0), ExecutionControl.Never)

                assertEquals(listOf(1), assertIs<Completion.Refuted>(violating).factors.toList())
                assertIs<Completion.Witness>(satisfying)
            }
        }
    }

    @Test
    fun `repeated completion should validate each candidate's finite pins`() {
        val completion = LeafRealCompletion(problem, objective = null)

        val first = completion.complete(candidate(2, 0.4), ExecutionControl.Never)
        val rejected = completion.complete(candidate(0, 0.4), ExecutionControl.Never)
        val repeated = completion.complete(candidate(2, 0.4), ExecutionControl.Never)

        assertEquals(BigFraction.ofDouble(0.5), assertIs<Completion.Witness>(first).sample.exactReals?.single())
        assertIs<Completion.Refuted>(rejected)
        assertEquals(BigFraction.ofDouble(0.5), assertIs<Completion.Witness>(repeated).sample.exactReals?.single())
    }

    @Test
    fun `a cancelled preparation should leave a later completion available`() {
        val completion = LeafRealCompletion(problem, objective = null)

        val stopped = completion.complete(candidate(2, 0.4), ExecutionControl { true })
        val resumed = completion.complete(candidate(2, 0.4), ExecutionControl.Never)

        assertIs<Completion.Undecided>(stopped)
        assertEquals(BigFraction.ofDouble(0.5), assertIs<Completion.Witness>(resumed).sample.exactReals?.single())
    }

    @Test
    fun `conditioned completion should install the current integer operand`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 1)),
            arrayOf(Product.mixed(0, 0, 1)), numRealVars = 2,
            realLower = doubleArrayOf(1.0, 0.0), realUpper = doubleArrayOf(1.0, 1.0))
        val completion = LeafRealCompletion(source, objective = null)

        for (pin in listOf(0L, 1L, 0L)) {
            val sample = Sample(booleanArrayOf(), longArrayOf(pin), doubleArrayOf(1.0, 0.5))
            val result = completion.complete(sample, ExecutionControl.Never)

            assertEquals(BigFraction.ofLong(pin), assertIs<Completion.Witness>(result).sample.exactReals?.get(1))
        }
    }

    @Test
    fun `custom linear encoders should retain candidate-specific declines`() {
        val projections = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            val selected = BuiltInEncoderProvider.select(factor, target)
            if (target != EncodingTarget.LINEAR) selected else {
                Encoder(EncoderSupport.CONDITIONED, listOf(SourceIntId(0))) { view, encoding ->
                    if (encoding.fixedInteger(SourceIntId(0)) == bigIntOf(0)) EncoderDecline.UNSUPPORTED
                    else selected.install(view, encoding)
                }
            }
        }).prepare(problem)
        val encoding = LinearCompletionEncoding(projections)

        val accepted = encoding.modelFor(candidate(2, 0.5), ExecutionControl.Never)
        val declined = encoding.modelFor(candidate(0, 0.5), ExecutionControl.Never)

        assertNotNull(accepted)
        assertNull(declined)
    }

    @Test
    fun `numerical completion should retain CP source tolerance when exact certification is unavailable`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 1\n" +
                " M1 'MARKER' 'INTEND'\n X COST 0.1 R 3\nRHS\n RHS R 1\n" +
                "BOUNDS\n BV B I\n UP B X 1\nENDATA\n",
        )
        val source = parsed.toProblem()
        val linear = assertNotNull(parsed.toLinearSourceProblem())
        val objective = source.objective?.toLinearObjective()
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(0),
            DoubleArray(source.model.numRealVars) { 1.0 },
            List(source.model.numRealVars) { BigFraction.ONE },
        )
        val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })
        val values: (LongArray, DoubleArray) -> List<BigFraction> = { ints, reals ->
            source.columns.mapNotNull {
                if (it.real) BigFraction.ofDouble(reals[it.id]) else BigFraction.ofLong(ints[it.id])
            }
        }
        val check: (Sample) -> Boolean = { linear.checkMpsWitness(values(it.ints, it.reals)) != null }

        val cp = leafRealFeasibility(source.model, objective, sample, context = context, toleranceCheck = check)
        val completion = LeafRealCompletion(source.model, objective, check, context = context)
            .complete(sample, ExecutionControl.Never)

        assertEquals(LpVerdict.TOLERANCE_OPTIMUM, cp.verdict)
        val witness = assertIs<Completion.Witness>(completion)
        assertEquals(cp.reals.toList(), witness.sample.reals.toList())
        assertTrue(check(witness.sample))
        assertNull(witness.sample.exactReals)
        assertEquals(
            linear.checkMpsWitness(values(sample.ints, cp.reals))?.objective,
            linear.checkMpsWitness(values(witness.sample.ints, witness.sample.reals))?.objective,
        )
        assertTrue(witness.work > 0L)
        assertEquals(List(source.model.numRealVars) { BigFraction.ONE }, sample.exactReals)
    }

    @Test
    fun `unavailable exact certification should not be replaced by absent or rejected tolerance`() {
        val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val checks = listOf<((Sample) -> Boolean)?>(null, { false })

        for (check in checks) {
            val completion = LeafRealCompletion(problem, objective, check, context = context)
                .complete(candidate(2, 0.4), ExecutionControl.Never)

            assertTrue(assertIs<Completion.Undecided>(completion).work > 0L)
        }
    }

    @Test
    fun `a tolerance point rejected at completion admission should stay private`() {
        var calls = 0
        val completion = LeafRealCompletion(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            toleranceCheck = { ++calls == 1 },
        )
            .complete(candidate(2, 0.4), ExecutionControl.Never)

        assertIs<Completion.Undecided>(completion)
    }

    @Test
    fun `cancellation during tolerance validation should withhold the completed witness`() {
        var stopped = false
        val completion = LeafRealCompletion(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            toleranceCheck = {
                stopped = true
                true
            },
        )
            .complete(candidate(2, 0.4), ExecutionControl { stopped })

        assertTrue(assertIs<Completion.Undecided>(completion).work > 0L)
    }

    @Test
    fun `indicator pins should retain original objective direction under exact and tolerance completion`() {
        val text = "OBJSENSE\n MAX\nROWS\n N COST\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
            " I COST 0\n M1 'MARKER' 'INTEND'\n X COST 1 R 1\nRHS\n RHS R 0.2\n" +
            "BOUNDS\n BV B I\n UP B X 1\nINDICATORS\n IF R I 1\nENDATA\n"

        for (tolerance in listOf(false, true)) {
            val overrides = if (tolerance) SemanticOverrides()
            else SemanticOverrides(feasibilityTolerance = SourceTolerance())
            val parsed = Mps.parse(text, overrides)
            val source = parsed.toProblem()
            val linear = assertNotNull(parsed.toLinearSourceProblem())
            val objective = source.objective!!.toLinearObjective().negated()
            val check: (Sample) -> Boolean = { sample ->
                linear.checkMpsWitness(source.columns.map {
                    when {
                        it.real -> sample.exactReals?.get(it.id)
                            ?: checkNotNull(BigFraction.ofDouble(sample.approximateRealValue(it.id)))
                        it.bool -> if (sample.boolValue(it.id)) BigFraction.ONE else BigFraction.ZERO
                        else -> BigFraction.ofLong(sample.intValue(it.id))
                    }
                }) != null
            }
            for (pin in listOf(0L, 1L, 0L)) {
                val sample = Sample(booleanArrayOf(pin == 1L), longArrayOf(), doubleArrayOf(0.5))
                val completion = LeafRealCompletion(source.model, objective, check.takeIf { tolerance })
                    .complete(sample, ExecutionControl.Never)

                val witness = assertIs<Completion.Witness>(completion).sample
                assertEquals(pin == 1L, witness.bools.single())
                assertEquals(
                    if (pin == 0L) 1.0 else 0.2,
                    witness.approximateRealValue(source.columns.single { it.real }.id),
                )
                assertTrue(check(witness))
                if (tolerance) {
                    assertNull(witness.exactReals)
                } else {
                    val reals = assertNotNull(witness.exactReals)
                    val values = source.columns.map {
                        when {
                            it.real -> reals[it.id]
                            it.bool -> if (witness.bools[it.id]) BigFraction.ONE else BigFraction.ZERO
                            else -> BigFraction.ofLong(witness.ints[it.id])
                        }
                    }
                    assertEquals(
                        if (pin == 0L) BigFraction.ONE else BigFraction.of(bigIntOf(1), bigIntOf(5)),
                        assertNotNull(linear.checkMpsWitness(values)).objective,
                    )
                }
            }
        }
    }

    // `v >= 1` over `v` in `[0, bound]`, within a slack of 1/1024.
    private fun completeGap(bound: Double): Completion {
        val source = tolerantReals(
            arrayOf(realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0)),
            doubleArrayOf(0.0), doubleArrayOf(bound),
        )
        return LeafRealCompletion(source, null, tolerantAcceptance(source))
            .complete(Sample(BooleanArray(0), LongArray(0)), ExecutionControl.Never)
    }

    @Test
    fun `a candidate infeasible beyond the slack should be refuted`() {
        assertIs<Completion.Refuted>(completeGap(0.99))
    }

    @Test
    fun `mixed leaf completion should reuse retained LP solver state across candidates`() {
        val reusable = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 3.5),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 2.0),
            intDomains = arrayOf(IntDomain(0, 5)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val factory = RecordingLpEngineFactory()
        var queries = 0
        val context = LpSolveContext(engineFactory = factory, onQuery = { queries++ })
        LeafRealCompletion(reusable, objective = null, toleranceCheck = null, context = context).use { completion ->
            val first = assertIs<Completion.Witness>(completion.complete(candidate(2, 0.4), ExecutionControl.Never))
            val buildsAfterFirst = factory.calls.size
            val queriesAfterFirst = queries
            val second = assertIs<Completion.Witness>(completion.complete(candidate(3, 0.4), ExecutionControl.Never))
            assertEquals(BigFraction.ofDouble(1.5), first.sample.exactReals?.single())
            assertEquals(BigFraction.ofDouble(0.5), second.sample.exactReals?.single())
            assertTrue(buildsAfterFirst > 0)
            assertEquals(buildsAfterFirst, factory.calls.size)
            assertTrue(queries > queriesAfterFirst)
        }
    }

    @Test
    fun `openContinuous should provide a resumable cursor on mixed integer models`() {
        LeafRealCompletion(problem, objective = null).use { completion ->
            val cursor = assertNotNull(completion.openContinuous(candidate(2, 0.4), ExecutionControl.Never))
            val result = cursor.complete()

            assertEquals(BigFraction.ofDouble(0.5), assertIs<Completion.Witness>(result).sample.exactReals?.single())
        }
    }
}
