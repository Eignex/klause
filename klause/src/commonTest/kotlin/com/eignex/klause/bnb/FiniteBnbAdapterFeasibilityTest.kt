package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.PoolCutExchange
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.portfolio.SharedCutPool
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FiniteBnbAdapterFeasibilityTest {
    @Test
    fun `direct rounding alone declines rounding resistant fractional root mip`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            toleranceCheck = { s ->
                val y = s.reals[0]
                val sum = s.ints.sum().toDouble()
                y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                    10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
            },
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            primalTuning = LpPrimalTuning(divingMaxSteps = 0, pumpRounds = 0),
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbIncumbentCheck.NeedsBranching>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
        }
    }

    @Test
    fun `root feasibility pump recovers feasible witness when diving is disabled`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val feasibleCheck: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            val sum = s.ints.sum().toDouble()
            y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig), toleranceCheck = feasibleCheck,
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            primalTuning = LpPrimalTuning(divingMaxSteps = 0, pumpRounds = 8),
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val pumpCheck = assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val pumpSample = assertIs<Sample>(pumpCheck.witness)
            assertTrue(feasibleCheck(pumpSample))
            assertTrue(pumpSample.ints.sum() in 2L..3L)
        }
    }

    @Test
    fun `scoped root primal heuristics unwind cleanly for subsequent child node solves`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            toleranceCheck = { s ->
                val y = s.reals[0]
                val sum = s.ints.sum().toDouble()
                y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                    10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
            },
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            primalTuning = LpPrimalTuning(divingMaxSteps = 8, pumpRounds = 0),
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val child = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = false, com.eignex.klause.lp.engine.ExactLpNumber.of(1L)),
                ),
                localRows = emptyList(),
                dualBound = lp.certifiedBound,
                exactDualBound = null,
                warmBasis = lp.basis,
                branchColumn = 0,
                branchUpper = false,
                branchFraction = 0.25,
                parentLpObjective = lp.objective,
                estimate = lp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(child, ExecutionControl.Never))
            val childLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(child, lp.basis, ExecutionControl.Never))
            assertTrue(childLp.primal[0] >= 1.0 - 1e-6, "expected child solve to respect x0 >= 1")
            assertTrue(childLp.objective >= lp.objective - 1e-6, "expected child LP bound not below root")
        }
    }

    @Test
    fun `root RINS improves standing pooled incumbent on disagreeing neighborhood`() {
        // x0..x4 in [0, 1], y in [0, 1]:
        //   x0 + x1 >= 1, 10*x_i - 10*y <= 3 (i = 2..4), 10*(x2+x3+x4) - 10*y >= 10, 10*(x2+x3+x4) + 10*y <= 27.
        // Root LP has x0=1, x1=0 (agreeing with standing guide (1,0,1,1,0, y=0.7) of cost 125) and x2=x3=x4=0.35.
        // Nearest rounding and guided crossover both yield infeasible (1,0,0,0,0), while RINS fixes x0=1, x1=0
        // and dives on the disagreeing columns to find (1,0,0,1,1, y=0.7) with cost 35.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 3.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 3.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 3.0),
                Linear.real(
                    intArrayOf(2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 10.0,
                ),
                Linear.real(
                    intArrayOf(2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 27.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 50L, 100L, 10L, 10L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val checkFeasible: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            val subSum = (s.ints[2] + s.ints[3] + s.ints[4]).toDouble()
            y in -1e-6..1.0 + 1e-6 &&
                s.ints[0] + s.ints[1] >= 1L &&
                10.0 * s.ints[2] - 10.0 * y <= 3.0 + 1e-6 &&
                10.0 * s.ints[3] - 10.0 * y <= 3.0 + 1e-6 &&
                10.0 * s.ints[4] - 10.0 * y <= 3.0 + 1e-6 &&
                10.0 * subSum - 10.0 * y >= 10.0 - 1e-6 &&
                10.0 * subSum + 10.0 * y <= 27.0 + 1e-6
        }
        val pool = IncumbentExchange.minimizing<Sample>()
        val standing = Sample(BooleanArray(0), longArrayOf(1L, 0L, 1L, 1L, 0L), doubleArrayOf(0.7))
        assertTrue(checkFeasible(standing))
        pool.offer(standing, 125.0)

        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            pooledIncumbents = pool,
            toleranceCheck = checkFeasible,
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { 125.0 },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            primalTuning = LpPrimalTuning(divingMaxSteps = 4, pumpRounds = 0),
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val improved = assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val witness = assertIs<Sample>(improved.witness)
            assertTrue(checkFeasible(witness))
            assertTrue(
                improved.objective < 125.0 - 1e-5,
                "expected RINS to improve standing incumbent below 125.0, got ${improved.objective}",
            )
            assertEquals(listOf(1L, 0L, 0L, 1L, 1L), witness.ints.toList())
        }
    }

    @Test
    fun `feasibility only search finds verified witness on linear mip in exact and numerical modes`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = listOf(
                Linear.real(
                    intArrayOf(0, 1, 2), doubleArrayOf(2.0, 2.0, 2.0),
                    intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 3.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2), doubleArrayOf(1.0, 2.0, 3.0),
                    intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 6.0,
                ),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        ).bake()
        val checkFeasible: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            y in -1e-6..2.0 + 1e-6 &&
                2.0 * (s.ints[0] + s.ints[1] + s.ints[2]) - y >= 3.0 - 1e-6 &&
                s.ints[0] + 2.0 * s.ints[1] + 3.0 * s.ints[2] + y <= 6.0 + 1e-6 &&
                s.ints[0] - s.ints[1] >= 1L
        }

        for (numerical in listOf(false, true)) {
            val lpConfig = LpConfig(emphasis = LpEmphasis.DEFAULT)
            val search = FiniteBnbSearch(
                problem = problem,
                objective = null,
                params = BacktrackParams(
                    randomSeed = 0L,
                    relaxation = LpBacktrackConfig(lpConfig = lpConfig),
                    toleranceCheck = if (numerical) checkFeasible else null,
                ),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(numerical),
            )
            val result = BnbSolve(search).use { solve ->
                var polls = 0
                val clock = ExecutionControl { ++polls > 20_000 }
                var done: SolveResult? = null
                while (done == null && !clock()) {
                    done = solve.runSlice(clock, Long.MAX_VALUE, 2L)
                }
                done
            }
            val sat = assertIs<SolveResult.Sat>(result)
            assertTrue(checkFeasible(sat.assignment))
        }
    }

    @Test
    fun `feasibility only search proves infeasibility via root cuts and Farkas conflict learning`() {
        // 2*x0 + 2*x1 + 2*x2 == 3 over x_i in [0, 1] is LP-feasible (x = 0.5) and integer-infeasible.
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.EQ, 3),
        ).bake()

        for (numerical in listOf(false, true)) {
            for (cuts in listOf(true, false)) {
                val clausePool = SharedClausePool()
                val cutPool = SharedCutPool()
                val lpConfig = LpConfig(
                    emphasis = LpEmphasis.DEFAULT,
                    overrides = mapOf(LpTechnique.CUTS to cuts),
                )
                val params = BacktrackParams(
                    randomSeed = 0L,
                    clauseExchange = PoolClauseExchange(clausePool, origin = 0),
                    relaxation = LpBacktrackConfig(
                        lpConfig = lpConfig,
                        cutExchange = PoolCutExchange(cutPool, origin = 0),
                    ),
                )
                val search = FiniteBnbSearch(
                    problem = problem,
                    objective = null,
                    params = params,
                    lpConfig = lpConfig,
                    solveContext = LpSolveContext.finite(numerical),
                )
                val result = BnbSolve(search).use { solve ->
                    solve.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
                }
                assertIs<SolveResult.Unsat>(result)
                if (!cuts) {
                    assertTrue(
                        clausePool.drainSince(0).clauses.isNotEmpty(),
                        "expected Farkas conflict learning in numerical=$numerical",
                    )
                }
            }
        }
    }

    @Test
    fun `feasibility only search publishes Farkas clauses after importing peer clauses`() {
        // Bool b0 with b0 in {false, true} (peer pins b0 = true) and integer x0..x2 in [0, 1] with
        // 2*x0 + 2*x1 + 2*x2 == 3. Without an objective, peer clauses are unconditional so Farkas
        // clauses derived after importing b0 stay global and publish to SharedClausePool.
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.EQ, 3),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))),
            ),
        ).bake()
        val clausePool = SharedClausePool()
        clausePool.publish(listOf(SharedClause(intArrayOf(Lit.make(0, true)), LongArray(0), 1)), origin = 1)
        val initialCount = clausePool.drainSince(0).clauses.size
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            clauseExchange = PoolClauseExchange(clausePool, origin = 0),
        )
        val search = FiniteBnbSearch(
            problem = problem,
            objective = null,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
        )
        val result = BnbSolve(search).use { solve ->
            var polls = 0
            val clock = ExecutionControl { ++polls > 20_000 }
            var done: SolveResult? = null
            while (done == null && !clock()) {
                done = solve.runSlice(clock, Long.MAX_VALUE, 1L)
            }
            done
        }
        assertIs<SolveResult.Unsat>(result)
        assertTrue(
            clausePool.drainSince(0).clauses.size > initialCount,
            "expected unconditional Farkas clause publication in CSP mode",
        )
    }

    @Test
    fun `feasibility only search isolates assumption scoped infeasibility from shared pools`() {
        // x0 + x1 >= 1 with x0, x1 in [0, 1], y in [0, 10], y <= 1, and b0 -> (2*x0 + 2*x1 - y <= 0):
        // feasible with b0 = false, infeasible under assumption x0 = 1, b0 = true.
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(
                    intArrayOf(0, 1), doubleArrayOf(2.0, 2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 0.0,
                    reification = Linear.Reification.IMPLIED,
                    activatorLit = Lit.make(0, true),
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val clausePool = SharedClausePool()
        val cutPool = SharedCutPool()
        val lpConfig = LpConfig(emphasis = LpEmphasis.DEFAULT)
        val params = BacktrackParams(
            randomSeed = 0L,
            assumptions = Assumptions(bools = mapOf(0 to true)),
            clauseExchange = PoolClauseExchange(clausePool, origin = 0),
            relaxation = LpBacktrackConfig(
                lpConfig = lpConfig,
                cutExchange = PoolCutExchange(cutPool, origin = 0),
            ),
        )
        val search = FiniteBnbSearch(
            problem = problem,
            objective = null,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(false),
        )
        val result = BnbSolve(search).use { solve ->
            solve.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
        }
        assertIs<SolveResult.Unsat>(result)
        assertTrue(clausePool.drainSince(0).clauses.isEmpty())
        assertTrue(cutPool.drainSince(0).cuts.isEmpty())
    }
}
