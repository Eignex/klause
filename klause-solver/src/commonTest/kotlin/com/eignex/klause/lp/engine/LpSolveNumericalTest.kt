package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpSolveNumericalTest {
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

        val result = solveAndCertify(model, context = context, floatAccept = { true })

        assertEquals(1.75, assertNotNull(result.floatOptimum).primal.single())
    }

    @Test
    fun `a refused numerical optimum stays undecided on source and working models`() {
        val model = singleRealRowLp(doubleArrayOf(2.0), Relation.GE, 3.0) { addRealVar(0.0, 10.0, cost = 1.0) }
        val context = LpSolveContext.finite(numerical = true)

        for (source in listOf(model, model.authorityWorkingModel())) {
            val result = solveAndCertify(source, context = context, floatAccept = { false })

            assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        }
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
}
