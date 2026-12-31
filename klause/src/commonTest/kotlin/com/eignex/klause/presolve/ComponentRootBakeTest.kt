package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FinitePipelineRequest
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class ComponentRootBakeTest {

    @Test
    fun `multi component clausal root bake should elide quiescent components and propagate active units`() {
        val quiescentComponents = 60
        val varsPerComp = 3
        val baseActive = quiescentComponents * varsPerComp
        val clauses = buildList {
            for (c in 0 until quiescentComponents) {
                val v = c * varsPerComp
                add(Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, true))))
                add(Clause(intArrayOf(Lit.make(v + 1, false), Lit.make(v + 2, true))))
            }
            add(Clause(intArrayOf(Lit.make(baseActive, true))))
            add(Clause(intArrayOf(Lit.make(baseActive, false), Lit.make(baseActive + 1, true))))
            add(Clause(intArrayOf(Lit.make(baseActive + 1, false), Lit.make(baseActive + 2, false))))
        }
        val problem = boolProblem(baseActive + 3, *clauses.toTypedArray())
        val budget = PresolveBudget(500_000L)

        val outcome = PresolvePipeline.run(
            problem,
            linearObjective = null,
            config = PresolveConfig.NONE,
            solutionSetSensitive = false,
            presolveBudget = budget,
        )

        val bake = checkNotNull(outcome.reusableBake)
        val implied = assertIs<PropagationResult.Implied>(bake.rootDeductions)
        assertEquals(true, implied.boolValueOrNull(baseActive))
        assertEquals(true, implied.boolValueOrNull(baseActive + 1))
        assertEquals(false, implied.boolValueOrNull(baseActive + 2))
        assertEquals(0L, budget.rootConstructionEntries)
        assertEquals(
            PresolveInvocationOutcome.COMPLETE,
            budget.preparationStages.single { it.stage == PresolvePreparationStage.ROOT_BAKE }.outcome,
        )
    }

    @Test
    fun `multi component clausal root bake should detect root refutation in an active component`() {
        val clauses = buildList {
            for (c in 0 until 20) {
                val v = c * 2
                add(Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, true))))
            }
            val a = 40
            add(Clause(intArrayOf(Lit.make(a, true))))
            add(Clause(intArrayOf(Lit.make(a, false), Lit.make(a + 1, true))))
            add(Clause(intArrayOf(Lit.make(a + 1, false))))
        }
        val problem = boolProblem(42, *clauses.toTypedArray())
        val budget = PresolveBudget(500_000L)

        val outcome = PresolvePipeline.run(
            problem,
            linearObjective = null,
            config = PresolveConfig.NONE,
            solutionSetSensitive = false,
            presolveBudget = budget,
        )

        assertTrue(outcome.stats.infeasible)
    }

    @Test
    fun `finite materialization should skip re baking clean components when only one component changes`() {
        val cleanComponents = 16
        val cleanVars = cleanComponents * 2
        val factors = buildList {
            for (c in 0 until cleanComponents) {
                val v = c * 2
                add(Linear(longArrayOf(1L, 1L), intArrayOf(v, v + 1), LinearOp.LE, 5L))
                add(Linear(longArrayOf(1L, -1L), intArrayOf(v, v + 1), LinearOp.LE, 2L))
            }
            // Dirty component: binary integer equality triggers affine elimination in finite presolve.
            add(Linear(longArrayOf(1L, -1L), intArrayOf(cleanVars, cleanVars + 1), LinearOp.EQ, 1L))
            add(Linear(longArrayOf(1L, 1L), intArrayOf(cleanVars, cleanVars + 2), LinearOp.LE, 4L))
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = cleanVars + 3,
            intDomains = Array(cleanVars + 3) { IntDomain(0L, 5L) },
            factors = factors,
        ).bake()

        val dirtyBudget = PresolveBudget(Long.MAX_VALUE)
        val presolved = Presolver.runInternal(
            problem,
            PresolveConfig.parse("off,+affine"),
            PresolveContext(presolveBudget = dirtyBudget),
            dirtyBudget.orSpent(ExecutionControl.Never),
        )

        val fullBakeBudget = PresolveBudget(Long.MAX_VALUE)
        presolved.problem.factors.let { fs ->
            Problem(0, presolved.problem.numIntVars, presolved.problem.rootIntDomains(), fs.asList())
                .bake(fullBakeBudget.orSpent(ExecutionControl.Never))
        }

        assertFalse(presolved.infeasible)
        assertTrue(dirtyBudget.rootConstructionEntries < fullBakeBudget.rootConstructionEntries / 4L)
        val solved = BacktrackSolver(presolved.problem).solve(BacktrackParams(randomSeed = 0L))
        assertIs<SolveResult.Sat>(solved)
        val lifted = presolved.reconstruct(solved.assignment)
        assertEquals(lifted.ints[cleanVars] - lifted.ints[cleanVars + 1], 1L)
        assertTrue(lifted.ints[cleanVars] + lifted.ints[cleanVars + 2] <= 4L)
    }

    @Test
    fun `finite materialization should skip root baking when presolve only drops redundant clauses`() {
        val clauses = buildList {
            for (c in 0 until 20) {
                val v = c * 2
                add(Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, true))))
            }
            add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(40, true))))
        }
        val problem = boolProblem(41, *clauses.toTypedArray()).bake()
        val budget = PresolveBudget(Long.MAX_VALUE)

        val presolved = Presolver.runInternal(
            problem,
            PresolveConfig.parse("off,+clause-subsume"),
            PresolveContext(presolveBudget = budget),
            budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(presolved.infeasible)
        assertEquals(20, presolved.problem.numFactors)
        assertEquals(0L, budget.rootConstructionEntries)
        assertEquals(0L, budget.rootPropagationWork)
        assertTrue(presolved.problem.rootBakeComplete)
    }

    @Test
    fun `bounded integer probing should skip fixed components and preserve probed deductions`() {
        val fixedComponents = 16
        val fixedVars = fixedComponents * 2
        val domains = Array(fixedVars + 3) { v ->
            if (v < fixedVars) IntDomain(1L, 1L) else IntDomain(0L, 1L)
        }
        val factors = buildList {
            for (c in 0 until fixedComponents) {
                val v = c * 2
                add(Linear(longArrayOf(1L, 1L), intArrayOf(v, v + 1), LinearOp.EQ, 2L))
            }
            // Unfixed component: three 0..1 variables that must be pairwise distinct -> UNSAT via probing/AC.
            add(AllDifferent(intArrayOf(fixedVars, fixedVars + 1)))
            add(AllDifferent(intArrayOf(fixedVars + 1, fixedVars + 2)))
            add(AllDifferent(intArrayOf(fixedVars, fixedVars + 2)))
        }
        val problem = intProblem(domains, *factors.toTypedArray()).bake()
        val probeBudget = PresolveBudget(1_000_000L)

        val probed = RootBaker.reseedBounded(
            problem,
            BakeConfig(probeBudgetPerVar = 16, probeTotalBudget = 64),
            probeBudget.orSpent(ExecutionControl.Never),
        )

        assertIs<PropagationResult.Unsat>(probed.baked)
        val fullBudget = PresolveBudget(1_000_000L)
        Problem(0, problem.numIntVars, domains, factors).bake(fullBudget.orSpent(ExecutionControl.Never))
        assertTrue(probeBudget.rootConstructionEntries < fullBudget.rootConstructionEntries / 4L)
    }

    @Test
    fun `multi component clausal root bake should remain eligible for explicit failed literal probing`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )

        val outcome = PresolvePipeline.run(
            problem,
            linearObjective = null,
            config = PresolveConfig.parse("off,+probe-failed-literals"),
            solutionSetSensitive = false,
        )

        assertTrue(outcome.stats.infeasible)
    }

    @Test
    fun `clausal root bake should meter replacement literal scans and honor tight budgets`() {
        val n = 600
        val clauses = buildList {
            // Long clause whose first n-2 literals are falsified by a unit implication chain.
            add(Clause(IntArray(n) { Lit.make(it, true) }))
            add(Clause(intArrayOf(Lit.make(0, false))))
            for (i in 0 until n - 3) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make(i + 1, false))))
            }
        }.toTypedArray<Factor>()
        val fullBudget = PresolveBudget(Long.MAX_VALUE)
        val full = ComponentRootBake.clausalRootBake(
            clauses, n, null, fullBudget.orSpent(ExecutionControl.Never),
        )
        assertTrue(full.complete)
        assertTrue(fullBudget.spent() > n.toLong() * CLAUSAL_ROOT_BCP_WORK_WEIGHT)

        val tightLimit = fullBudget.spent() / 4L
        val tightBudget = PresolveBudget(tightLimit)
        val partial = ComponentRootBake.clausalRootBake(
            clauses, n, null, tightBudget.orSpent(ExecutionControl.Never),
        )
        assertFalse(partial.complete)
        assertTrue(tightBudget.spent() <= tightLimit + 256L * CLAUSAL_ROOT_BCP_WORK_WEIGHT)
    }

    @Test
    fun `finite materialization should complete dirty component bake after presolve phase ceiling expires`() {
        val cleanComponents = 12
        val cleanVars = cleanComponents * 2
        val factors = buildList {
            for (c in 0 until cleanComponents) {
                val v = c * 2
                add(Linear(longArrayOf(1L, 1L), intArrayOf(v, v + 1), LinearOp.LE, 5L))
                add(Linear(longArrayOf(1L, -1L), intArrayOf(v, v + 1), LinearOp.LE, 2L))
            }
            add(Linear(longArrayOf(1L, -1L), intArrayOf(cleanVars, cleanVars + 1), LinearOp.EQ, 1L))
            add(Linear(longArrayOf(1L, 1L), intArrayOf(cleanVars, cleanVars + 2), LinearOp.LE, 4L))
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = cleanVars + 3,
            intDomains = Array(cleanVars + 3) { IntDomain(0L, 5L) },
            factors = factors,
        ).bake()
        val config = PresolveConfig.parse("off,+affine")

        fun prepareWith(expireAfterFirstPass: Boolean): String? {
            val clock = TestTimeSource()
            val ceiling = ExecutionControl.phaseUntil(clock.markNow() + 1.seconds)
            val budget = PresolveBudget(Long.MAX_VALUE)
            var expired = false
            val presolveStop = budget.orSpent(
                ExecutionControl {
                    if (expireAfterFirstPass && !expired &&
                        budget.invocations.any { it.lane == PresolveLane.FINITE }
                    ) {
                        expired = true
                        clock += 2.seconds
                    }
                    ceiling()
                },
            )
            val prepared = FinitePipeline.prepare(
                FinitePipelineRequest(
                    problem,
                    FiniteEngine.BACKTRACK,
                    presolveConfig = config,
                    cancellation = presolveStop,
                    solveCancellation = ExecutionControl.Never,
                    presolveBudget = budget,
                ),
            )
            if (expireAfterFirstPass) assertTrue(expired)
            assertTrue(prepared.executableProblem().rootBakeComplete)
            return assertNotNull(prepared.presolve).modelSignature
        }

        val unexpiredSig = prepareWith(expireAfterFirstPass = false)
        val expiredSig = prepareWith(expireAfterFirstPass = true)

        assertEquals(unexpiredSig, expiredSig)
    }

    @Test
    fun `matrix materializeBaked matches full root baking across dirty components`() {
        val cleanComponents = 6
        val baseVar = cleanComponents * 2
        val factors = buildList {
            for (c in 0 until cleanComponents) {
                val v = c * 2
                add(Linear(longArrayOf(1L, 1L), intArrayOf(v, v + 1), LinearOp.LE, 4L))
            }
            add(Linear(longArrayOf(1L, 1L), intArrayOf(baseVar, baseVar + 1), LinearOp.EQ, 4L))
        }
        val base = Problem(
            numBoolVars = 0,
            numIntVars = baseVar + 2,
            intDomains = Array(baseVar + 2) { IntDomain(0L, 4L) },
            factors = factors,
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(base, foldSingleVar = false))
        matrix.tightenIntLower(baseVar, 3L)

        val baked = matrix.materializeBaked(base)
        val full = checkNotNull(PresolveMatrixCodec.materialize(matrix)).bake()

        assertTrue(baked.rootBakeComplete)
        assertEquals(full.rootIntDomain(baseVar), baked.rootIntDomain(baseVar))
        assertEquals(full.rootIntDomain(baseVar + 1), baked.rootIntDomain(baseVar + 1))
    }

    @Test
    fun `matrix materializeBaked preserves terminal root refutation`() {
        val base = intProblem(
            Array(2) { IntDomain(0L, 4L) },
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.EQ, 4L),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(base, foldSingleVar = false))
        matrix.markInfeasible()

        val refuted = matrix.materializeBaked(base)

        assertIs<PropagationResult.Unsat>(refuted.baked)
        assertTrue(refuted.rootBakeComplete)
    }
}
