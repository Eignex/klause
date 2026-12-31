package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertIs

internal fun rootNode(
    bound: Double = Double.NEGATIVE_INFINITY,
    id: Long = 1L,
    parentLpObjective: Double = bound,
) = BnbNode(
    id = id, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
    dualBound = bound, exactDualBound = null, warmBasis = null,
    branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
    parentLpObjective = parentLpObjective, estimate = bound,
)

internal fun relaxationOptimum(objective: Double, primal: DoubleArray, iterations: Int = 1) =
    BnbNodeLpResult.Optimal(
        objective = objective,
        certifiedBound = objective,
        exactBound = null,
        primal = primal,
        duals = DoubleArray(0),
        basis = null,
        iterations = iterations,
    )

// Fractional LP root: 2*x0 + 2*x1 + 2*x2 <= 3 has LP optimum (0.5, 0.5, 0.5) = -1.5, IP optimum -1.0,
// so KnapsackCover / Gomory / MIR cuts strictly tighten the root LP.
internal fun fractionalCutProblem() = intProblem(
    Array(5) { IntDomain(0, 1) },
    Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.LE, 3),
    Linear(intArrayOf(2, 2, 2), intArrayOf(2, 3, 4), LinearOp.LE, 3),
    Linear(intArrayOf(2, 2, 2), intArrayOf(0, 3, 4), LinearOp.LE, 3),
).bake()

internal fun fractionalCutObjective() = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1, -1))

internal fun numericalDriver(model: ExactLpModel) =
    BnbNodeLpDriver(LpScopedSolver(LpExactState(model), context = LpSolveContext.finite(true)))

internal fun finiteSearch(
    problem: BakedProblem,
    objective: LinearObjective,
    lpConfig: LpConfig = LpConfig(LpEmphasis.DEFAULT),
    params: BacktrackParams = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
    numerical: Boolean = true,
    externalBound: Double = Double.POSITIVE_INFINITY,
) = FiniteBnbSearch(
    problem = problem,
    objective = objective,
    params = params,
    lpConfig = lpConfig,
    solveContext = LpSolveContext.finite(numerical),
    readExternalBound = { externalBound },
)

internal fun FiniteBnbSearch.optimum(message: String? = null): MinimizeResult.Optimal =
    assertIs<MinimizeResult.Optimal>(runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}, message)

// min -4 x0 - 3 x1 - 3 x2 - 2 x3 s.t. 3 x0 + 2 x1 + 2 x2 + 2 x3 <= 5, x in {0, 1}^4.
// Optimal integer solution: x0=1, x1=1 (or x2=1) -> obj = -7.
internal fun binaryKnapsackModel(): ExactLpModel {
    val weights = longArrayOf(3L, 2L, 2L, 2L)
    val costs = longArrayOf(-4L, -3L, -3L, -2L)
    val matrix = List(4) { j -> listOf(ExactLpEntry(0, ExactLpNumber.of(weights[j]))) }
    val vars = List(4) {
        exactColumn(0L, 1L)
    } + exactColumn(0L, integral = false)
    val objCosts = List(4) { ExactLpNumber.of(costs[it]) } + ExactLpNumber.of(0L)
    return exactModel(vars, matrix = matrix, rhs = longArrayOf(5L), objective = ExactLpObjective(objCosts))
}

internal val firstFractional =
    BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false).withLpTolerances()

// A child branching on `column` at one half, preferred when it tightens the upper bound.
internal fun halfChild(column: Int, upper: Boolean) =
    BnbBranchChild(preferred = upper, branchColumn = column, branchUpper = upper, branchFraction = 0.5)

internal abstract class IntegerNodeAdapter(
    override val numColumns: Int,
    private val upper: Double,
) : BnbLpAdapter {
    override val integralObjective: Boolean = false
    override val numericalMode: Boolean = true
    override fun columnKind(column: Int) = BnbColumnKind.INTEGER
    override fun columnLower(column: Int) = 0.0
    override fun columnUpper(column: Int) = upper
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome =
        BnbPropagationOutcome.Consistent()

    abstract fun relaxation(node: BnbNode): BnbNodeLpResult
    abstract fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck
    abstract fun children(node: BnbNode): List<BnbBranchChild>

    override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl) = relaxation(node)
    override fun checkPrimalPoint(node: BnbNode, result: BnbNodeLpResult.Optimal, stop: ExecutionControl) =
        check(node, result)

    override fun createIntegerChildren(
        node: BnbNode,
        split: BranchSelection.Split,
        objective: Double,
    ): List<BnbBranchChild> = children(node)
}
