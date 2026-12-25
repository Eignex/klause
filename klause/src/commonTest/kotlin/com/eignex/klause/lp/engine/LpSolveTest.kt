package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactSimplexBound
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpSolveTest {
    @Test
    fun `standalone certification should honor direct basis allowances independently of refinement`() {
        val model = singleRealRowLp(doubleArrayOf(3.0), Relation.EQ, 1.0) { addRealVar(0.0, 2.0, cost = 1.0) }
        for (dimension in listOf(0, 1)) {
            val context = LpSolveContext(
                certificationPolicy = LpCertificationPolicy { certifier, success ->
                    success && certifier != LpCertifier.EXACT_POINT
                },
                refinementLimits = LpRefinementLimits(maxRounds = 0, maxAuxiliaries = 0),
                reconstructionLimits = ReconstructionLimits(maxWork = 0),
                basisLimits = ExactBasisLimits(RationalBasisLimits(dimension = dimension)),
                exactContinuationLimits = ExactContinuationLimits(maxCells = 0),
            )

            val result = solveAndCertify(model, context = context, componentSplit = false)

            if (dimension == 0) assertNull(result.witness)
            else {
                assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
                assertEquals(BigFraction.ofLong(3L).reciprocal(), assertNotNull(result.witness).objective)
            }
        }
    }

    @Test
    fun `numerical refutations should carry no exact proof package`() {
        val model = singleRealRowLp(doubleArrayOf(3.0), Relation.GE, 4.0) { addRealVar(0.0, 1.0) }
        val context = LpSolveContext(
            certificationPolicy = LpCertificationPolicy { _, _ -> error("exact certification was requested") },
            numericalDeductions = true,
        )

        for (claim in listOf(LpClaim.FEASIBLE_COMPLETION, LpClaim.ATTAINED_OPTIMUM)) {
            val result = solveAndCertify(model, context = context, floatAccept = { true }, claim = claim,
                acceptFloatInfeasibility = true)

            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            assertNotNull(result.floatInfeasibility)
            assertNull(result.farkasRay)
            assertNull(result.rationalConflict)
            assertNull(result.conflictSupport)
            assertNull(result.bound)
            assertNull(result.witness)
        }
    }

    @Test
    fun `a numerical projected float optimum the engine declares optimal should be accepted on the projected solve`() {
        val model = singleRealRowLp(doubleArrayOf(2.0), Relation.GE, 3.0) { addRealVar(0.0, 10.0, cost = 1.0) }
        val displaced = generalEngineFactory { _, production ->
            val engine = production()
            object : LpSolver by engine {
                override fun solve(warm: Basis?): FloatLpResult? = engine.solve(warm)?.let { solved ->
                    val primal = DoubleArray(solved.primal.size) { solved.primal[it] + 0.25 }
                    FloatLpResult(solved.basis, solved.objective, solved.duals, primal,
                        exactState = solved.exactState)
                }
            }
        }

        val context = LpSolveContext(engineFactory = displaced, numericalDeductions = true)
        val phases = ArrayList<LpSolvePhase>()
        val observer = object : SilentCertificationObserver() {
            override fun observePhase(metrics: LpPhaseMetrics) {
                phases += metrics.phase
            }
        }

        val result = solveAndCertify(model, observer = observer, context = context, floatAccept = { true })

        assertEquals(1.75, assertNotNull(result.floatOptimum).primal.single())
        assertEquals(listOf(LpSolvePhase.SOURCE_FLOAT_ACCEPTANCE), phases)
    }

    @Test
    fun `numerical refutations should require an infeasibility declared on the current model`() {
        val model = singleRealRowLp(doubleArrayOf(3.0), Relation.GE, 4.0) { addRealVar(0.0, 1.0) }
        val retained = model.authorityWorkingModel()
        val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false },
            numericalDeductions = true)
        for ((active, ray) in listOf(model to null, retained to doubleArrayOf(1.0))) {
            val solver = UnsolvedLp(ray)

            val result = LpCertificationSession(context, LpPricingOptions()).use {
                it.certify(active, solver, null, ExecutionControl.Never, null, null,
                    acceptFloatInfeasibility = true)
            }

            assertEquals(LpVerdict.INDETERMINATE, result.verdict)
            assertNull(result.floatInfeasibility)
        }
    }

    @Test
    fun `an infeasibility the engine declares should refute uncited when its ray fails the check`() {
        val model = singleRealRowLp(doubleArrayOf(3.0), Relation.GE, 4.0) { addRealVar(0.0, 1.0) }
        val solver = UnsolvedLp(doubleArrayOf(0.0))
        val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false },
            numericalDeductions = true)

        val result = LpCertificationSession(context, LpPricingOptions()).use {
            it.certify(model, solver, null, ExecutionControl.Never, null, null, acceptFloatInfeasibility = true)
        }

        assertEquals(LpVerdict.INFEASIBLE, result.verdict)
        assertEquals(0, assertNotNull(result.floatInfeasibility).size)
    }

    @Test
    fun `a numerical refutation cancelled during its check should decide nothing`() {
        val model = singleRealRowLp(doubleArrayOf(3.0), Relation.GE, 4.0) { addRealVar(0.0, 1.0) }
        var cancelled = false
        val solver = object : UnsolvedLp() {
            override val infeasibleRay: DoubleArray get() {
                cancelled = true
                return doubleArrayOf(1.0)
            }
        }

        val result = LpCertificationSession(LpSolveContext.finite(true), LpPricingOptions()).use {
            it.certify(model, solver, null, ExecutionControl { cancelled }, null, null,
                acceptFloatInfeasibility = true)
        }

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertNull(result.floatInfeasibility)
        assertNull(result.rationalConflict)
    }

    @Test
    fun `a numerical unbounded LP should stand on the engine ray with every block completed`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, null, cost = -1.0)
            val y = addRealVar(0.0, null, cost = -1.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, -1.0), Relation.LE, 1.0)
            val z = addRealVar(0.0, 10.0, cost = 1.0)
            addRealRow(intArrayOf(z), doubleArrayOf(1.0), Relation.GE, 2.0)
        }.build(Sense.MINIMIZE)
        val retained = model.authorityWorkingModel()
        val context = LpSolveContext(
            certificationPolicy = LpCertificationPolicy { _, _ -> error("exact certification was requested") },
            numericalDeductions = true,
        )

        for (source in listOf(model, retained)) {
            val result = solveAndCertify(source, context = context, floatAccept = { true },
                acceptFloatInfeasibility = true)

            assertEquals(LpVerdict.UNBOUNDED, result.verdict)
            assertNull(result.unboundedness)
            val recession = assertNotNull(result.floatUnboundedness)
            assertEquals(2.0, recession.point.primal[2])
            assertTrue(recession.direction[0] > 0.0 && recession.direction[1] > 0.0)
        }
    }

    @Test
    fun `a numerical stop the engine cannot decide should leave the LP undecided without exact work`() {
        val model = singleRealRowLp(doubleArrayOf(1.0), Relation.GE, 1.0) { addRealVar(0.0, null, cost = -1.0) }
        val retained = model.authorityWorkingModel()
        val iterate = FloatLpResult(Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER)), -1.0,
            doubleArrayOf(0.0), doubleArrayOf(1.0), optimal = false, exactState = retained.exactState)
        val context = LpSolveContext(
            certificationPolicy = LpCertificationPolicy { _, _ -> error("exact certification was requested") },
            numericalDeductions = true,
        )
        val leavingBox = FloatLpRecession(iterate, doubleArrayOf(-1.0))
        for ((termination, recession) in listOf(LpFloatTermination.NUMERICAL to null,
            LpFloatTermination.UNBOUNDED_CANDIDATE to leavingBox)) {
            val solver = object : UnsolvedLp() {
                override val lastTermination = termination
                override val floatRecession = recession
                override val solvedExactState = retained.exactState
            }

            val result = LpCertificationSession(context, LpPricingOptions()).use {
                it.certify(retained, solver, null, ExecutionControl.Never, null, null, floatAccept = { true },
                    acceptFloatInfeasibility = true)
            }

            assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        }
    }

    @Test
    fun `requested sparse recovery should certify independent denominators beyond the basis ceiling`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 1.0)
        val y = builder.addRealVar(0.0, 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(2_000_003.0), Relation.EQ, 1.0)
        builder.addRealRow(intArrayOf(y), doubleArrayOf(2_000_029.0), Relation.EQ, 1.0)
        repeat(256) {
            builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.LE, 1.0)
        }
        val model = builder.build(Sense.MINIMIZE)
        val limits = LpRefinementLimits(maxRounds = 0, maxAuxiliaries = 0, maxBasisDimension = 128)
        val ceiling = LpSolveContext(
            basisLimits = ExactBasisLimits(factor = RationalBasisLimits(dimension = 128)),
            exactContinuationLimits = ExactContinuationLimits(maxRows = 128),
        )

        val ordinary = solveAndCertify(model, componentSplit = false, refinementLimits = limits, context = ceiling)
        val recovered = solveAndCertify(model, componentSplit = false, refinementLimits = limits,
            context = ceiling.copy(sparsePointRecovery = true))

        assertNull(ordinary.witness)
        val point = assertNotNull(recovered.witness)
        assertEquals(listOf(BigFraction.of(BIG_ONE, bigIntOf(2_000_003)),
            BigFraction.of(BIG_ONE, bigIntOf(2_000_029))), point.primal)
        assertNotNull(checkedLpWitness(model, point.primal))
        assertTrue(assertNotNull(recovered.exactPoint).work > 0L)
    }

    @Test
    fun `default exact certification should verify models with more than 128 rows`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 1.0)
        val y = builder.addRealVar(0.0, 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(2_000_003.0), Relation.EQ, 1.0)
        builder.addRealRow(intArrayOf(y), doubleArrayOf(2_000_029.0), Relation.EQ, 1.0)
        repeat(130) {
            builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.LE, 1.0)
        }
        val model = builder.build(Sense.MINIMIZE)

        val certified = solveAndCertify(
            model,
            componentSplit = false,
            refinementLimits = LpRefinementLimits(maxRounds = 0, maxAuxiliaries = 0),
            context = LpSolveContext(exactContinuationLimits = ExactContinuationLimits(maxRows = 0)),
        )

        val point = assertNotNull(certified.witness)
        assertEquals(
            listOf(BigFraction.of(BIG_ONE, bigIntOf(2_000_003)), BigFraction.of(BIG_ONE, bigIntOf(2_000_029))),
            point.primal,
        )
        assertNotNull(checkedLpWitness(model, point.primal))
    }

    @Test
    fun `structurally declined certification retries should honor current policy and model authority`() {
        val model = singleRowLp(longArrayOf(1L), Relation.EQ, 1L) { addVar(0L, 3L) }
        val solver = object : UnsolvedLp() {
            override fun continuationBasis(model: LpModel) =
                Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.FIXED))
        }
        val cache = LpExactContinuationCache()
        val policy = LpCertificationPolicy { _, _ -> false }
        val declined = certifyLpResult(
            model,
            solver,
            null,
            continuationCache = cache,
            continuationLimits = ExactContinuationLimits(maxRows = 0),
        )
        val withheld = certifyLpResult(model, solver, null, continuationCache = cache, policy = policy)
        model.rhs[0] = 2L

        val admitted = certifyLpResult(model, solver, null, continuationCache = cache)

        assertEquals(LpVerdict.INDETERMINATE, declined.verdict)
        assertEquals(LpVerdict.INDETERMINATE, withheld.verdict)
        assertEquals(LpVerdict.FEASIBLE, admitted.verdict)
        assertEquals(listOf(BigFraction.ofLong(2L)), assertNotNull(admitted.witness).primal)
        assertNull(admitted.rationalConflict)
    }

    @Test
    fun `retained rational bounds should omit inactive row weight and recover ancestor support after pop`() {
        val source = assertNotNull(singleRealRowLp(doubleArrayOf(0.5), Relation.GE, 0.5) {
            addRealVar(0.0, 4.0, cost = 1.0)
        }.authoritativeModel())
        val trail = LpBoundTrail(source)
        assertTrue(trail.push())
        assertTrue(trail.suspend(setOf(0L)))
        assertTrue(
            trail.append(
                LpScopedRow(
                    1L,
                    listOf(0 to ExactLpNumber.of(assertNotNull(BigFraction.ofDouble(-0.5)))),
                    ExactLpNumber.of(-1L),
                    exactColumn(0L),
                ),
                true,
            ),
        )
        val child = assertNotNull(trail.state.toWorkingModel())

        val childBound = assertNotNull(certifyLpBound(child, doubleArrayOf(999.0, -2.0)))

        assertEquals(BigFraction.ofLong(2L), childBound.value)
        assertEquals(listOf(1), assertNotNull(childBound.support).rows.map { it.first })
        assertEquals(2.0, safeObjectiveLowerBound(child, doubleArrayOf(999.0, -2.0)))
        assertTrue(trail.pop(0))
        val parent = assertNotNull(trail.state.toWorkingModel())
        val parentBound = assertNotNull(certifyLpBound(parent, doubleArrayOf(-2.0, 999.0)))
        assertEquals(BigFraction.ONE, parentBound.value)
        assertEquals(listOf(0), assertNotNull(parentBound.support).rows.map { it.first })
    }

    @Test
    fun `native continuation should preserve constant objective bounds in minimized source units`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val constant = BigFraction.ofLong(7L) * BigFraction.ofLong(3L).reciprocal()
        val external = BigFraction.ofLong(5L) * BigFraction.ofLong(4L).reciprocal()
        for (sense in Sense.entries) {
            val source = exactModel(
                listOf(
                    ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(one)), origin = ExactLpNumber.of(7L)),
                ),
                objective = ExactLpObjective(
                    listOf(zero), ExactLpNumber.of(constant), ExactLpNumber.of(2L), ExactLpNumber.of(external), sense,
                ),
            )
            val state = LpExactState(source)
            val solver = object : UnsolvedLp() {
                override fun continuationBasis(model: LpModel) = Basis(intArrayOf(), arrayOf(VarStatus.AT_LOWER))
            }

            val result = certifyLpResult(assertNotNull(state.toWorkingModel()), solver, null)

            val expected = constant * BigFraction.ofLong(2L).reciprocal() + external
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            assertEquals(expected, result.lowerBound)
            assertEquals(expected, assertNotNull(result.witness).objective)
            assertSame(state, assertNotNull(result.bound?.support).state)
        }
    }

    @Test
    fun `native continuation should not invent bounds for nonconstant structural or logical costs`() {
        for (costColumn in listOf(0, 1)) {
            val zero = ExactLpNumber.of(0L)
            val one = ExactLpNumber.of(1L)
            val source = exactModel(
                List(2) { exactColumn(0L, 1L) },
                matrix = listOf(exactEntries(1L)),
                rhs = longArrayOf(1L),
                objective = ExactLpObjective(List(2) { if (it == costColumn) one else zero }),
            )
            val model = assertNotNull(LpExactState(source).toWorkingModel())
            val solver = object : UnsolvedLp() {
                override fun continuationBasis(model: LpModel) =
                    Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC))
            }

            val result = certifyLpResult(model, solver, null)

            assertEquals(LpVerdict.FEASIBLE, result.verdict)
            assertNotNull(result.witness)
            assertNull(result.bound)
        }
    }

    @Test
    fun `source conflict support should aggregate repeated rows before selecting strict sides`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val premise = ExactLpPremises(emptyList(), listOf(13))
        val source = ExactLpModel(
            listOf(exactEntries(1L), listOf(ExactLpEntry(1, one))),
            listOf(zero, zero),
            List(4) { column ->
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(zero, strict = column == 0, premises = premise)),
                    integral = false,
                )
            },
            List(2) { ExactLpRow() },
            ExactLpObjective(List(4) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        for (second in listOf(1L, -1L)) {
            val proof = BigRationalConflict(
                intArrayOf(0, 0, 1, 1),
                listOf(1L, 1L, 1L, second).map(BigFraction::ofLong),
                List(4) { ExactSimplexBound(it, false) },
            )
            assertTrue(checkedLpConflict(model, proof))

            val support = assertNotNull(model.exactConflictSupport(proof))

            assertEquals(if (second == 1L) listOf(0, 1) else listOf(0), support.rows.map { it.first })
            assertEquals(if (second == 1L) listOf(0, 1, 2, 3) else listOf(0, 2), support.sides.map { it.column })
            assertTrue(support.sides.first().side.strict)
            assertEquals(premise, support.sides.first().side.premises)
        }
    }

    @Test
    fun `crossed bound witnesses should honor proof acceptance policy`() {
        val zero = ExactLpNumber.of(0L)
        val source = exactModel(listOf(exactColumn(upper = 0L)))
        val trail = LpBoundTrail(source)
        assertTrue(trail.assertBound(0, false, ExactLpSide(zero, strict = true), 7L))
        val working = assertNotNull(trail.state.toWorkingModel())
        val decline = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })

        val accepted = solveAndCertify(working)
        val rejected = solveAndCertify(working, context = decline)

        assertEquals(LpVerdict.INFEASIBLE, accepted.verdict)
        assertEquals(7L, assertNotNull(accepted.boundConflict).lower.witness)
        assertEquals(-2L, accepted.boundConflict.upper.witness)
        assertEquals(trail.state, assertNotNull(accepted.conflictSupport).state)
        assertEquals(LpVerdict.INDETERMINATE, rejected.verdict)
        assertNull(rejected.boundConflict)
        assertNull(rejected.conflictSupport)
    }

    @Test
    fun `exact objective units and source origins should survive certification`() {
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val model = exactModel(
            listOf(
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(ExactLpNumber.of(third)), ExactLpSide(ExactLpNumber.of(2L))),
                    origin = ExactLpNumber.of(10L),
                    integral = false,
                    tag = 17,
                ),
            ),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(6L)),
                constant = ExactLpNumber.of(9L),
                scale = ExactLpNumber.of(3L),
                externalConstant = ExactLpNumber.of(4L),
                sense = Sense.MAXIMIZE,
            ),
        )

        val result = solveAndCertify(model)

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(BigFraction.ofLong(10L) + third, assertNotNull(result.exactPrimal).single())
        assertEquals(BigFraction.ofLong(7L) + third + third, result.lowerBound)
        assertNull(result.integerObjectiveLowerBound)
        assertNull(result.certificate)
        assertEquals(Sense.MAXIMIZE, assertNotNull(result.bound?.support).state.model.objective.sense)
    }

    @Test
    fun `binary and parsed equations should retain different acceptance authority`() {
        val tenth = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(10)))
        val zero = ExactLpNumber.of(0L)
        for (rhs in listOf(tenth, ExactLpNumber.ofIeee(0.1))) {
            val model = ExactLpModel(
                listOf(exactEntries(1L)),
                listOf(rhs),
                listOf(exactColumn(tenth, tenth), exactColumn(0L, 0L)),
                listOf(ExactLpRow()),
                ExactLpObjective(listOf(zero, zero)),
            )

            val result = solveAndCertify(model)

            if (rhs == tenth) {
                assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
                assertEquals(listOf(tenth.value), result.exactPrimal)
            } else {
                assertNull(result.witness)
                assertTrue(result.verdict != LpVerdict.ATTAINED_OPTIMUM)
            }
        }
    }

    @Test
    fun `a nonoptimal feasible point should retain its exact witness and a separate bound`() {
        val model = LpBuilder().apply { addVar(0L, 5L, cost = 1L) }.build(Sense.MINIMIZE)
        val hint = FloatLpResult(
            Basis(intArrayOf(), arrayOf(VarStatus.AT_UPPER)),
            0.0,
            doubleArrayOf(),
            doubleArrayOf(5.0),
        )

        val result = newLpSolver(model).use { certifyLpResult(model, it, hint) }

        assertEquals(LpVerdict.FEASIBLE, result.verdict)
        assertEquals(listOf(BigFraction.ofLong(5L)), result.exactPrimal)
        assertEquals(BigFraction.ofLong(5L), result.witness?.objective)
        assertEquals(BigFraction.ZERO, result.lowerBound)
    }

    @Test
    fun `a bound on an infeasible relaxation should prove neither a point nor attainment`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 1L, cost = 1L) }
        val hint = FloatLpResult(
            Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC)),
            2.0,
            doubleArrayOf(-1.0),
            doubleArrayOf(0.0),
        )

        val result = newLpSolver(model).use { certifyLpResult(model, it, hint) }

        assertEquals(LpVerdict.CERTIFIED_BOUND, result.verdict)
        assertEquals(BigFraction.ofLong(2L), result.lowerBound)
        assertNull(result.exactPrimal)
        assertEquals(LpVerdict.INFEASIBLE, solveAndCertify(model).verdict)
    }

    @Test
    fun `a strict infimum should retain an interior witness without claiming attainment`() {
        val model = singleRealRowLp(doubleArrayOf(1.0), Relation.GE, 0.0, strict = true) {
            addRealVar(0.0, 1.0, cost = 1.0)
        }

        val result = solveAndCertify(model)
        val point = assertNotNull(result.exactPrimal).single()

        assertTrue(point > BigFraction.ZERO && point <= BigFraction.ONE)
        assertEquals(point, result.witness?.objective)
        assertEquals(BigFraction.ZERO, result.lowerBound)
        assertEquals(LpVerdict.FEASIBLE, result.verdict)
    }

    @Test
    fun `an exact feasible counter should suppress a repeated infeasibility candidate`() {
        val model = LpBuilder().apply { addVar(0L, 1L) }.build(Sense.MINIMIZE)
        val cache = LpCounterResults()
        val first = solveAndCertify(model, counterResults = cache)
        val repeated = object : UnsolvedLp() {
            override val infeasibleRay: DoubleArray? get() = error("an exact point already refutes this claim")
        }

        val result = certifyLpResult(model, repeated, null, ExecutionControl { true }, counterResults = cache)

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(first.exactPrimal, result.exactPrimal)
        assertEquals(BigFraction.ZERO, result.witness?.objective)
    }

    @Test
    fun `objective replacement should release a retained bound for unboundedness`() {
        val model = LpBuilder().apply { addFreeVar(0L, null) }.build(Sense.MINIMIZE)
        val cache = LpCounterResults()
        val first = solveAndCertify(model, counterResults = cache)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, first.verdict)
        assertNotNull(cache.read(model, ProductionLpCertificationPolicy)?.bound)
        val next = model.withRowObjective(intArrayOf(0), longArrayOf(-1L))
        val solver = object : UnsolvedLp() {
            override val recessionDirection = doubleArrayOf(1.0)
            override fun continuationBasis(model: LpModel) = Basis(intArrayOf(), arrayOf(VarStatus.AT_LOWER))
        }

        val result = certifyLpResult(next, solver, null, counterResults = cache)

        assertEquals(LpVerdict.UNBOUNDED, result.verdict)
        val proof = assertNotNull(result.unboundedness)
        assertNotNull(checkedLpWitness(next, proof.witness.primal))
        assertTrue(proof.direction.single() > BigFraction.ZERO)
        assertNull(result.lowerBound)
    }

    @Test
    fun `sibling bounds should not reuse an exact point from another node`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 3L) }
        val cache = LpCounterResults()
        assertNotNull(solveAndCertify(model, counterResults = cache).witness)
        val sibling = model.rebind(longArrayOf(0L), longArrayOf(1L))

        assertNull(cache.read(sibling, ProductionLpCertificationPolicy))
        assertEquals(LpVerdict.INFEASIBLE, solveAndCertify(sibling, counterResults = cache).verdict)
    }

    @Test
    fun `a ray over guessed decimal rows should not refute the original source system`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, null)
            val y = addRealVar(0.0, null)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0000000001, -1.0), Relation.EQ, 1.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, -1.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE)
        val candidate = doubleArrayOf(1.0, -1.0)
        val solver = object : UnsolvedLp(candidate) {
            override fun continuationBasis(model: LpModel): Basis = Basis(
                intArrayOf(2, 3),
                arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.BASIC),
            )
        }

        assertNull(certifyLpFarkas(model, candidate))
        val result = certifyLpResult(model, solver, null)
        val point = assertNotNull(result.exactPrimal)

        assertEquals(LpVerdict.FEASIBLE, result.verdict)
        assertTrue(point.all { it >= BigFraction.ZERO })
        assertEquals(point[0], point[1])
        assertEquals(BigFraction.ONE, checkNotNull(BigFraction.ofDouble(1.0000000001)) * point[0] - point[1])
    }

    @Test
    fun `strict infeasibility should carry exact row multipliers and all blocking sides`() {
        val model = singleRealRowLp(doubleArrayOf(1.0), Relation.LE, 0.0, strict = true) { addRealVar(0.0, 1.0) }

        val result = solveAndCertify(model)
        val conflict = assertNotNull(result.rationalConflict)

        assertEquals(LpVerdict.INFEASIBLE, result.verdict)
        assertEquals(listOf(0), conflict.rows.toList())
        assertEquals(listOf(BigFraction.ONE), conflict.multipliers)
        assertTrue(conflict.bounds.any { it.column == 0 && !it.upper })
        assertTrue(conflict.bounds.any { it.column == 1 && !it.upper })
        assertTrue(checkedLpConflict(model, conflict))
    }

    @Test
    fun `policy rejection should withhold all reconstructed proof packages`() {
        val model = LpBuilder().apply { addVar(0L, 1L, cost = 1L) }.build(Sense.MINIMIZE)
        val reject = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })

        val result = solveAndCertify(model, context = reject)

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertNull(result.witness)
        assertNull(result.bound)
        assertTrue(assertNotNull(result.reconstruction).pointSuccesses > 0)
        assertTrue(result.reconstruction.dualSuccesses > 0)
    }

    @Test
    fun `completed exact reconstruction should survive cancellation after policy acceptance`() {
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        var cancelled = false
        val context = LpSolveContext(
            certificationPolicy = LpCertificationPolicy { route, success ->
                if (route == LpCertifier.RATIONAL && success) cancelled = true
                success
            },
        )

        val state = LpExactState(source)
        val candidate = FloatLpResult(
            Basis(intArrayOf(), arrayOf(VarStatus.AT_LOWER)),
            0.0,
            doubleArrayOf(),
            doubleArrayOf(0.0),
            exactState = state,
        )
        val solver = object : LpSolver {
            override val solvedExactState = state
            override val infeasibleRay: DoubleArray? = null
            override fun solve(warm: Basis?) = candidate
            override fun solvePrimal(warm: Basis?) = candidate
        }
        val result = certifyLpResult(
            assertNotNull(state.toWorkingModel()),
            solver,
            candidate,
            ExecutionControl { cancelled },
            policy = context.certificationPolicy,
        )

        assertTrue(cancelled)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(BigFraction.ZERO, result.lowerBound)
        assertEquals(listOf(BigFraction.ZERO), result.exactPrimal)
        assertNotNull(result.bound?.support)
    }

    @Test
    fun `a stale exact candidate should not enter reconstruction after a trail edit`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        val trail = LpBoundTrail(source)
        val old = trail.state
        val candidate = FloatLpResult(
            Basis(intArrayOf(), arrayOf(VarStatus.AT_LOWER)),
            0.0,
            doubleArrayOf(),
            doubleArrayOf(0.0),
            exactState = old,
        )
        val solver = object : LpSolver {
            override val solvedExactState = old
            override val infeasibleRay: DoubleArray? = null
            override fun solve(warm: Basis?) = candidate
            override fun solvePrimal(warm: Basis?) = candidate
        }
        assertTrue(trail.assertBound(0, false, ExactLpSide(one), 5L))

        val result = certifyLpResult(assertNotNull(trail.state.toWorkingModel()), solver, candidate)

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertNull(result.reconstruction)
        assertNull(result.witness)
    }

    @Test
    fun `a coefficient outside every scaling ladder should certify via the rational fallback`() {
        // 1/3 fits neither the dyadic nor the decimal ladder, so only the rational simplex can refute it.
        assertEquals(LpVerdict.INFEASIBLE, solveAndCertify(singleRealRowLp(doubleArrayOf(1.0 / 3.0), Relation.GE, 2.0) {
            addRealVar(0.0, 5.0, cost = 1.0)
        }).verdict)
    }

    @Test
    fun `refinement decline without basis check should fall back to verifyExactBasis`() {
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(3L)))),
            listOf(ExactLpNumber.of(1L)),
            listOf(exactColumn(0L, 1L, integral = false), exactColumn(0L, 0L, integral = false)),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(ExactLpNumber.of(1L), ExactLpNumber.of(0L))),
        )
        val state = LpExactState(source)
        val model = assertNotNull(state.toWorkingModel())
        val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.FIXED))
        // Inexact candidate so direct reconstruction misses, while basis LU solves 3x = 1 exactly.
        val candidate = FloatLpResult(basis, 0.3, doubleArrayOf(0.3), doubleArrayOf(0.3), exactState = state)
        val solver = object : LpSolver {
            override val solvedExactState = state
            override val infeasibleRay: DoubleArray? = null
            override fun solve(warm: Basis?) = candidate
            override fun solvePrimal(warm: Basis?) = candidate
        }
        LpScopedSolver(state).use { owner ->
            // Pre-exhaust refinement work limit so refinement declines with WORK before checking the basis.
            val tightRefinement = LpRefinementRequest(
                owner,
                owner.refinementCache,
                LpRefinementLimits(maxWork = 0L),
            )
            val certified = certifyLpResult(
                model,
                solver,
                candidate,
                refinement = tightRefinement,
                reconstructionLimits = ReconstructionLimits(maxAttempts = 0),
                continuationLimits = ExactContinuationLimits(maxRows = 0),
            )

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(LpRefinementDecline.WORK, certified.refinement?.decline)
            assertNotNull(certified.basisVerification)
            assertEquals(BigFraction.of(1L, 3L), assertNotNull(certified.witness).primal.single())
        }
    }

    @Test
    fun `reconstruction limits sized for a model should admit scalars wider than 4096 bits`() {
        val power = BIG_ONE shl 5000
        val wide = ExactLpNumber.of(BigFraction.of(power + BIG_ONE, power))
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(1L)))),
            listOf(wide),
            listOf(exactColumn(0L, integral = false), exactColumn(0L, 0L, integral = false)),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(ExactLpNumber.of(1L), ExactLpNumber.of(0L))),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val limits = ReconstructionLimits().sizedFor(model)

        val checked = verifyRationalCertificate(
            model,
            sourcePrimal = listOf(wide.value),
            duals = listOf(BigFraction.ONE),
            limits = limits,
        )

        assertEquals(wide.value, assertNotNull(checked.witness).objective)
        assertEquals(wide.value, assertNotNull(checked.bound).value)
    }
}
