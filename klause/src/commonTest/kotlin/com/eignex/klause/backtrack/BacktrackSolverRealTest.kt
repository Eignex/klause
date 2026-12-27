package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.leafRealFeasibility
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BacktrackSolverRealTest : RuntimeInitializedTest() {
    private fun problem(numInt: Int, intDoms: Array<IntDomain>, realLo: Double, realHi: Double, row: Linear) = Problem(
        numBoolVars = 0,
        numIntVars = numInt,
        intDomains = intDoms,
        factors = arrayOf<Factor>(row),
        numRealVars = 1,
        realLower = doubleArrayOf(realLo),
        realUpper = doubleArrayOf(realHi),
    )

    @Test
    fun `a feasible residual real LP should be certified SAT`() {
        val row = Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.LE, 5L)
        val p = problem(1, arrayOf(IntDomain(0, 3)), 0.0, 10.0, row)
        assertIs<SolveResult.Sat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a rational continuous vertex should be certified SAT`() {
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(2.0), intArrayOf(0), LinearOp.EQ, 3L)
        val p = problem(0, emptyArray(), 0.0, 10.0, row)
        assertIs<SolveResult.Sat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a rational leaf witness should be read back in real source coordinates`() {
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0 / 3.0), intArrayOf(0), LinearOp.EQ, 3L)
        val p = problem(0, emptyArray(), 7.0, 10.0, row)

        val result = leafRealFeasibility(p, objective = null, sample = Sample(booleanArrayOf(), longArrayOf()))

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(9.0, result.reals[0], absoluteTolerance = 1e-9)
    }

    @Test
    fun `an infeasible system over a lower-unbounded real column should be unsat`() {
        val geSix = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 6.0)
        val leFive = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 5.0)
        val p = realProblem(
            geSix,
            leFive,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a negative witness on a lower-unbounded real column should read back through the split`() {
        val leMinusSix = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, -6.0)
        val p = realProblem(
            leMinusSix,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val r = assertIs<SolveResult.Sat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
        assertEquals(true, r.assignment.reals[0] <= -6.0 + 1e-9)
    }

    @Test
    fun `a finite upper bound on a lower-unbounded real column should be enforced`() {
        val geSeven = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 7.0)
        val p = realProblem(
            geSeven,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(5.0),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a coefficient outside every scaling ladder should be decided by the rational fallback`() {
        // 1/3 fits neither the dyadic nor the decimal ladder, so only the rational fallback decides it.
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0 / 3.0), intArrayOf(0), LinearOp.GE, 1L)
        val p = problem(0, emptyArray(), 0.0, 2.0, row)
        assertIs<SolveResult.Unsat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a tripped deadline should degrade the leaf verdict to indeterminate`() {
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(2.0), intArrayOf(0), LinearOp.EQ, 3L)
        val p = problem(0, emptyArray(), 0.0, 10.0, row)
        val res = leafRealFeasibility(
            p,
            objective = null,
            sample = Sample(booleanArrayOf(), longArrayOf()),
            cancellation = ExecutionControl { true },
        )
        assertEquals(LpVerdict.INDETERMINATE, res.verdict)
    }

    @Test
    fun `a leaf no exact certifier may decide should report unknown rather than unsat`() {
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 5L)
        val vetoed = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })

        val result = BacktrackSolver(problem(0, emptyArray(), 0.0, 1.0, row).bake(), vetoed)
            .solve(BacktrackParams(randomSeed = 1L))

        assertIs<SolveResult.Unknown>(result)
    }

    @Test
    fun `the continuous leaf verdict should not depend on LP bounding`() {
        val feasible = Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.LE, 5L)
        val infeasible = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 5L)
        for (bounding in booleanArrayOf(false, true)) {
            val params = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = bounding))
            assertIs<SolveResult.Sat>(
                BacktrackSolver(problem(1, arrayOf(IntDomain(0, 3)), 0.0, 10.0, feasible).bake()).solve(params),
            )
            assertIs<SolveResult.Unsat>(
                BacktrackSolver(problem(0, emptyArray(), 0.0, 1.0, infeasible).bake()).solve(params),
            )
        }
    }

    // The integer exceeds one through a strict fractional row beside `extra` over two reals in [0, 10].
    private fun aboveOne(vararg extra: Factor) = realProblem(
        Linear(intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(), LinearOp.GE, 0.5, strict = true),
        *extra,
        intDomains = arrayOf(IntDomain(0, 3)),
        realLower = doubleArrayOf(0.0, 0.0),
        realUpper = doubleArrayOf(10.0, 10.0),
    )

    @Test
    fun `minimize should enforce a strict fractional row over integers beside reals`() {
        val sum = realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0)
        for (relation in listOf(sum, Abs.real(0, 1))) {
            for (bounding in listOf(false, true)) {
                for (realCost in listOf(0.0, 1.0)) {
                    val objective = LinearObjective(
                        intCoefficients = longArrayOf(1L), realCoefficients = doubleArrayOf(realCost, 0.0),
                    )
                    val params = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = bounding))

                    val result = BacktrackSolver(aboveOne(relation).bake()).minimize(objective, params)

                    assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
                }
            }
        }
    }

    @Test
    fun `solve should satisfy a strict fractional row over integers beside reals`() {
        val params = BacktrackParams(randomSeed = 0L, valueSelector = IndomainMin)

        val result = BacktrackSolver(aboveOne(Abs.real(0, 1)).bake()).solve(params)

        assertEquals(2L, assertIs<SolveResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `an objective no row bounds below should end the minimize unbounded with its ray`() {
        val row = Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.LE, 1L)
        val p = problem(1, arrayOf(IntDomain(0, 3)), 0.0, Double.POSITIVE_INFINITY, row)

        val result = BacktrackSolver(p.bake())
            .minimize(LinearObjective(realCoefficients = doubleArrayOf(-1.0)), BacktrackParams(randomSeed = 0L))

        val unbounded = assertIs<MinimizeResult.Unbounded>(result)
        assertTrue(unbounded.direction.single().signum() > 0)
        assertTrue(unbounded.sample.ints[0] - unbounded.sample.reals[0] <= 1.0)
    }

    @Test
    fun `a leaf only tolerance accepts should complete the minimize as optimal`() {
        // 3 r = 1 has the exact optimum 1/3, which the vetoing policy keeps every exact certifier from proving.
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.EQ, 1L)
        val p = problem(0, emptyArray(), 0.0, 2.0, row).bake()
        val vetoed = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val cases = listOf<Pair<((Sample) -> Boolean)?, Boolean>>(null to false, { _: Sample -> true } to true)
        for ((check, optimal) in cases) {
            val result = BacktrackSolver(p, vetoed).minimize(objective, BacktrackParams(
                randomSeed = 0L,
                toleranceCheck = check,
            ))

            assertEquals(optimal, result is MinimizeResult.Optimal, "tolerance check present: ${check != null}")
        }
    }

    @Test
    fun `fractional leaf improvements should retain exact ordering below floating precision`() {
        val row = Linear(longArrayOf(-1), intArrayOf(0), doubleArrayOf(3.0), intArrayOf(0), LinearOp.EQ, 0)
        val source = problem(1, arrayOf(IntDomain(0, 2)), 0.0, 1.0, row).bake()
        val objective = LinearObjective(constant = 1L shl 62, realCoefficients = doubleArrayOf(-1.0))

        val result = BacktrackSolver(source).minimize(
            objective,
            BacktrackParams(randomSeed = 17, valueSelector = IndomainMin),
        )

        val sample = assertIs<MinimizeResult.Optimal>(result).sample
        assertEquals(2L, sample.intValue(0))
        assertEquals("2/3", sample.exactReals?.single().toString())
    }

    // Reals: index 0 = operand, index 1 = result.
    private fun problem(intDoms: Array<IntDomain>, opLo: Double, opHi: Double, vararg factors: Factor) = realProblem(
        *factors,
        intDomains = intDoms,
        realLower = doubleArrayOf(opLo, 0.0),
        realUpper = doubleArrayOf(opHi, 100.0),
    )

    private fun resultEquals(value: Long): Linear =
        Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(1), LinearOp.EQ, value)

    @Test
    fun `a fixed integer operand should yield an exact product certified SAT`() {
        val p = problem(arrayOf(IntDomain(2, 2)), 0.0, 5.0, Product.mixed(0, 0, 1), resultEquals(6))
        assertIs<SolveResult.Sat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `an exact product with no feasible real completion should be UNSAT`() {
        val p = problem(arrayOf(IntDomain(2, 2)), 0.0, 5.0, Product.mixed(0, 0, 1), resultEquals(12))
        assertIs<SolveResult.Unsat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `an integer operand should be enumerated with every leaf product checked`() {
        val p = problem(arrayOf(IntDomain(1, 3)), 2.0, 2.0, Product.mixed(0, 0, 1), resultEquals(5))
        assertIs<SolveResult.Unsat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a feasible bilinear product across a branch should be SAT`() {
        val p = problem(arrayOf(IntDomain(1, 3)), 0.0, 5.0, Product.mixed(0, 0, 1), resultEquals(9))
        assertIs<SolveResult.Sat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `an empty real interval with no factors should be UNSAT`() {
        val fromJson = ProblemJson.default.decodeFromString("""{"reals":[{"lower":2,"upper":1}]}""")
        val fromBounds = realProblem(realLower = doubleArrayOf(2.0), realUpper = doubleArrayOf(1.0))

        assertIs<SolveResult.Unsat>(BacktrackSolver(fromJson.bake()).solve(BacktrackParams(randomSeed = 0L)))
        assertIs<SolveResult.Unsat>(BacktrackSolver(fromBounds.bake()).solve(BacktrackParams(randomSeed = 0L)))
        assertEquals(
            LpVerdict.INFEASIBLE,
            leafRealFeasibility(fromJson, objective = null, sample = Sample(booleanArrayOf(), longArrayOf())).verdict,
        )
    }
}
