package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NumericalLinearSearchTest {
    private val numericalSemantics = SourceSemantics(
        SourceFormat.FLATZINC,
        floats = FloatSemantics.Continuous,
        feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L)),
        ),
    ).resolve()

    private fun optimize(
        problem: Problem,
        objective: LinearObjective,
        maximize: Boolean = false,
        presolve: PresolveConfig = PresolveConfig.DEFAULT,
    ): OpenTheoryOptimum {
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem.withSourceSemantics(numericalSemantics)),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
                maximize = maximize,
            ),
        )
        assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)
        val execution = assertLinear(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    theory = TheoryParams(maxLeaves = 10_000L, openWorkLimit = 10_000_000L),
                    presolveConfig = presolve,
                ),
            ),
        )
        return assertIs<OpenTheoryExecution.Optimize>(execution).result
    }

    private fun satisfy(
        problem: Problem,
        presolve: PresolveConfig = PresolveConfig.DEFAULT,
    ): OpenTheoryResult {
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem.withSourceSemantics(numericalSemantics)),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )
        assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)
        val execution = assertLinear(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    theory = TheoryParams(maxLeaves = 10_000L, openWorkLimit = 10_000_000L),
                    presolveConfig = presolve,
                ),
            ),
        )
        return assertIs<OpenTheoryExecution.Satisfy>(execution).result
    }

    private fun realRow(
        reals: IntArray,
        coeffs: DoubleArray,
        op: LinearOp,
        bound: Double,
        strict: Boolean = false,
        reification: Linear.Reification = Linear.Reification.NONE,
        activatorLit: Int = Lit.NONE,
    ): Linear = Linear.real(
        intVars = intArrayOf(),
        intCoeffs = doubleArrayOf(),
        realVars = reals,
        realCoeffs = coeffs,
        op = op,
        bound = bound,
        strict = strict,
        reification = reification,
        activatorLit = activatorLit,
    )

    private fun boolAnd(a: Int, b: Int, r: Int): List<Factor> = listOf(
        Clause(intArrayOf(Lit.make(a, false), Lit.make(b, false), Lit.make(r, true))),
        Clause(intArrayOf(Lit.make(r, false), Lit.make(a, true))),
        Clause(intArrayOf(Lit.make(r, false), Lit.make(b, true))),
    )

    private fun boolIff(a: Int, b: Int, r: Int): List<Factor> = listOf(
        Clause(intArrayOf(Lit.make(a, false), Lit.make(b, false), Lit.make(r, true))),
        Clause(intArrayOf(Lit.make(a, true), Lit.make(b, true), Lit.make(r, true))),
        Clause(intArrayOf(Lit.make(a, false), Lit.make(b, true), Lit.make(r, false))),
        Clause(intArrayOf(Lit.make(a, true), Lit.make(b, false), Lit.make(r, false))),
    )

    @Test
    fun `option trading continuous boolean model should certify unboundedness`() {
        // Reals: 0=S, 1=E, 2=P (all open). Booleans: 0=b2, 1=b6, 2=b7, 3=b11, 4=b12, 5=b14, 6=b15.
        val factors = buildList<Factor> {
            add(realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)))
            add(realRow(intArrayOf(1), doubleArrayOf(-0.01), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(1, true)))
            addAll(boolAnd(0, 1, 2))
            add(realRow(intArrayOf(2), doubleArrayOf(1.0), LinearOp.EQ, -200.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(3, true)))
            addAll(boolIff(2, 3, 4))
            add(realRow(intArrayOf(0, 1), doubleArrayOf(-1.0, 0.01), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(5, true)))
            addAll(boolAnd(5, 4, 6))
            add(realRow(intArrayOf(2, 1, 0), doubleArrayOf(1.0, 1.0, -100.0), LinearOp.EQ, -200.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(6, true)))
        }
        val problem = Problem(
            numBoolVars = 7,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors.toTypedArray(),
            numRealVars = 3,
            realLower = DoubleArray(3) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(3) { Double.POSITIVE_INFINITY },
        )

        val result = optimize(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, 1.0)),
            maximize = true,
        )

        assertIs<OpenTheoryOptimum.Unbounded>(result)
    }

    @Test
    fun `unbounded continuous leaf with strict boundary vertex should confirm ray via interior`() {
        // Reals: 0=x, 1=y (open). Bool 0 forces x < 0 (false side of x >= 0) and y != 0 (false side of y == 0).
        // Closed LP vertex sits at (0, 0) on the strict boundary, while the strict interior is unbounded above in y.
        val factors = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, false))),
            realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)),
            realRow(intArrayOf(1), doubleArrayOf(1.0), LinearOp.EQ, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)),
        )
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 2,
            realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY },
        )

        val result = optimize(problem, LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0)), maximize = true)

        assertIs<OpenTheoryOptimum.Unbounded>(result)
    }

    @Test
    fun `strictly infeasible unbounded closure leaf should not block optimality of sibling branch`() {
        // Reals: 0=x, 1=y (open). Bool 0 chooses between:
        // b=true:  x >= 0, y <= 10 (max y = 10 -> minimized -10).
        // b=false: x < 0 AND x >= 0, y free (closed LP unbounded in y, strict polyhedron empty).
        val factors = arrayOf<Factor>(
            realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0),
            realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)),
            realRow(intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 10.0,
                reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true)),
        )
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 2,
            realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY },
        )

        val result = optimize(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0)),
            maximize = true,
            presolve = PresolveConfig.NONE,
        )

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals(BigFraction.ofLong(-10L), optimal.value)
    }

    @Test
    fun `strictly infeasible optimal closure leaf should not poison retired bound of sibling optimum`() {
        // Real 0=x in [0, +inf). Bool 0 chooses between:
        // b=true:  x >= 10 (optimum 10).
        // b=false: x < 0 (closed LP optimal at x=0, strict polyhedron empty).
        val factors = arrayOf<Factor>(
            realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, -10.0,
                reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true)),
            realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)),
        )
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )

        val result = optimize(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            presolve = PresolveConfig.NONE,
        )

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals(BigFraction.ofLong(10L), optimal.value)
    }

    @Test
    fun `all strictly infeasible leaves should certify infeasibility and unsat`() {
        // Real 0=x >= 0, bool 0 forced false giving x < 0.
        val factors = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, false))),
            realRow(intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)),
        )
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )

        assertIs<OpenTheoryOptimum.Infeasible>(
            optimize(problem, LinearObjective(realCoefficients = doubleArrayOf(1.0)), presolve = PresolveConfig.NONE),
        )
        assertIs<OpenTheoryResult.Unsat>(satisfy(problem, presolve = PresolveConfig.NONE))
    }

    @Test
    fun `attained continuous leaf with binary64 objective rounding should certify optimality`() {
        // min 1.0*x + 1e-16*y s.t. x >= 1, y >= 1: binary64 sum 1.0 + 1e-16 rounds down to 1.0,
        // while exact linearValue is 1 + 1e-16 > 1.0. Leaf must close as optimal under zero gap tolerance.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = emptyArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )

        val result = optimize(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0, 1e-16)),
            presolve = PresolveConfig.NONE,
        )

        assertIs<OpenTheoryOptimum.Optimal>(result)
    }

    @Test
    fun `unattained strict infimum under zero optimality tolerance should remain bounded`() {
        // min x s.t. x > 0 (reified false branch of x <= 0): infimum 0 is unattained, so no witness is optimal.
        val factors = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, false))),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true)),
        )
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )

        val result = optimize(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            presolve = PresolveConfig.NONE,
        )

        val bounded = assertIs<OpenTheoryOptimum.Bounded>(result)
        assertEquals(TerminationReason.RepresentationDeclined, bounded.reason)
    }
}
