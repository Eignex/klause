package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.portfolio.problemClassOf
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.ProblemClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PresolverTest {
    @Test
    fun `parity should consume pins resolved by a later clause pass in either lane`() {
        val problem = Problem(6, 0, emptyArray(), listOf(
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), 0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)), 0),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(5, false))),
        ))
        for (producer in listOf(PresolvePass.ELIMINATE_BOOL_VARS, PresolvePass.SUBSUME_CLAUSES)) {
            for (lane in PresolveLane.entries) {
                val budget = PresolveBudget(Long.MAX_VALUE)
                val config = PresolveConfig.parse("off,+xor-units,+${producer.id}")
                val context = PresolveContext(presolveBudget = budget)

                val passes = when (lane) {
                    PresolveLane.SOURCE -> Presolver.runSource(problem, config, context).also {
                        assertTrue(it.infeasible)
                    }.passesFired
                    PresolveLane.FINITE -> Presolver.run(problem.bake(), config, context).also {
                        assertTrue(it.infeasible)
                    }.passesFired
                }

                assertEquals(listOf(producer, PresolvePass.DERIVE_XOR_UNITS), passes)
                assertEquals(
                    listOf(PresolveInvocationOutcome.COMPLETE_MISS, PresolveInvocationOutcome.REFUTED),
                    budget.invocations.filter { it.pass == "xor-units" }.map { it.outcome },
                )
            }
        }
    }

    @Test
    fun `source parity should stay parked after BVE produces unrelated pins`() {
        val problem = Problem(6, 0, emptyArray(), listOf(
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), 0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)), 0),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false))),
        ))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val prepared = Presolver.runSource(
            problem, PresolveConfig.parse("off,+xor-units,+bve"),
            PresolveContext(objectiveBoolCoeffs = mapOf(4 to 1L), presolveBudget = budget),
        )

        assertFalse(prepared.infeasible)
        assertEquals(listOf(PresolvePass.ELIMINATE_BOOL_VARS), prepared.passesFired)
        assertEquals(1, budget.passCalls["xor-units"])
        assertTrue(prepared.problem.factors.filterIsInstance<Clause>().any {
            it.literals.contentEquals(intArrayOf(Lit.make(4, true)))
        })
    }

    @Test
    fun `source parity should stay parked with unchanged premises`() {
        val problem = Problem(4, 0, emptyArray(), listOf(
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), 0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)), 0),
        ))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val prepared = Presolver.runSource(
            problem, PresolveConfig.parse("off,+xor-units"), PresolveContext(presolveBudget = budget),
        )

        assertSame(problem, prepared.problem)
        assertEquals(1, budget.passCalls["xor-units"])
    }

    @Test
    fun `strengthening should consume endpoints tightened by later Diophantine reduction`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 4), IntDomain(0, 2), IntDomain(0, 4)),
            Linear(intArrayOf(5, 3, 3), intArrayOf(0, 1, 2), LinearOp.LE, 22),
            Linear(intArrayOf(2, 3), intArrayOf(1, 3), LinearOp.EQ, 12),
        )
        for (schedule in listOf("source", "incremental", "rebuilt")) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val config = PresolveConfig.parse(
                "off,+strengthen,+diophantine" + if (schedule == "rebuilt") ",+bce" else "",
            )
            val context = PresolveContext(presolveBudget = budget)

            val reduced = if (schedule == "source") Presolver.runSource(problem, config, context).problem
            else Presolver.run(problem.bake(), config, context).problem

            val row = reduced.factors.filterIsInstance<Linear>().single { it.op == LinearOp.LE }
            assertEquals(listOf(1L, 1L, 1L), (0 until row.size).map { row.coeff(it) })
            assertEquals(6L, row.bound)
        }
    }

    @Test
    fun `sparsification should consume an equality exposed by later product reduction`() {
        val problem = intProblem(
            arrayOf(IntDomain(3, 3), IntDomain(0, 2), IntDomain(0, 6), IntDomain(0, 4)),
            Product(0, 1, 2),
            Linear(intArrayOf(3, -1, 1), intArrayOf(1, 2, 3), LinearOp.LE, 2),
        )
        for (schedule in listOf("source", "incremental", "rebuilt")) {
            val config = PresolveConfig.parse(
                "off,+sparsify,+structural" + if (schedule == "rebuilt") ",+bce" else "",
            )

            val reduced = if (schedule == "source") Presolver.runSource(problem, config).problem
            else Presolver.run(problem.bake(), config).problem

            assertTrue(reduced.factors.filterIsInstance<Linear>().any {
                it.vars.contentEquals(intArrayOf(3)) &&
                    it.op == LinearOp.LE && it.coeff(0) == 1L && it.bound == 2L
            })
        }
    }

    @Test
    fun `sparsification should consume late equalities after its measured cost backoff`() {
        val problem = intProblem(
            arrayOf(IntDomain(1, 1), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 4)),
            NValue(0, IntArray(32) { 1 + it % 2 }),
            Linear(intArrayOf(1, -1, 1), intArrayOf(1, 2, 3), LinearOp.LE, 2),
        )
        for (schedule in listOf("source", "incremental", "rebuilt")) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val config = PresolveConfig.parse(
                "off,+sparsify,+subsume,+structural" + if (schedule == "rebuilt") ",+bce" else "",
            )
            val context = PresolveContext(presolveBudget = budget)

            val reduced = if (schedule == "source") Presolver.runSource(problem, config, context).problem
            else Presolver.run(problem.bake(), config, context).problem

            assertTrue(
                reduced.intBounds.upper(3) == 2L ||
                    (reduced as? BakedProblem)?.rootIntDomain(3)?.max == 2L ||
                    reduced.factors.filterIsInstance<Linear>().any {
                        it.vars.contentEquals(intArrayOf(3)) &&
                            it.op == LinearOp.LE && it.coeff(0) == 1L && it.bound == 2L
                    },
            )
            assertEquals(
                listOf(PresolveInvocationOutcome.COMPLETE_MISS, PresolveInvocationOutcome.CHANGED),
                budget.invocations.filter { it.pass == "sparsify" }.map { it.outcome },
            )
        }
    }

    @Test
    fun `a finite run should skip clause-subsume and sparsify when source already completed on identical dimensions`() {
        val cases = listOf(
            "clause-subsume" to boolProblem(3, Clause(intArrayOf(0, 2)), Clause(intArrayOf(1, 2, 4))),
            "sparsify" to intProblem(
                Array(3) { IntDomain(-5, 5) },
                Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7),
                Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12),
            ),
        )
        for ((passId, problem) in cases) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val config = PresolveConfig.parse("off,+$passId")
            val context = PresolveContext(presolveBudget = budget)
            val source = Presolver.runSource(problem, config, context)
            Presolver.run(source.problem.bake(), config, context)

            val lanes = budget.invocations.filter { it.pass == passId }.map { it.lane to it.outcome }
            assertEquals(
                listOf(
                    PresolveLane.SOURCE to PresolveInvocationOutcome.CHANGED,
                    PresolveLane.FINITE to PresolveInvocationOutcome.ELIGIBILITY_SKIP,
                ),
                lanes,
                passId,
            )
        }
    }

    @Test
    fun `a finite run should analyse clause-subsume and sparsify when finite changes the model`() {
        val clauseBudget = PresolveBudget(Long.MAX_VALUE)
        val clauseConfig = PresolveConfig.parse("off,+clause-subsume")
        val clauseContext = PresolveContext(presolveBudget = clauseBudget)
        val clauseSource = Presolver.runSource(
            Problem(3, 0, emptyArray(), listOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(1, 2, 4)))),
            clauseConfig,
            clauseContext,
        )
        val extraClause = Clause(intArrayOf(0, 4))
        Presolver.run(
            Problem(clauseSource.problem.numBoolVars, 0, emptyArray(),
                clauseSource.problem.factors.toList() + extraClause)
                .bake(),
            clauseConfig,
            clauseContext,
        )
        assertEquals(
            PresolveInvocationOutcome.COMPLETE_MISS,
            clauseBudget.invocations.last { it.pass == "clause-subsume" }.outcome,
        )

        val sparsifyBudget = PresolveBudget(Long.MAX_VALUE)
        val sparsifyConfig = PresolveConfig.parse("off,+sparsify")
        val sparsifyContext = PresolveContext(presolveBudget = sparsifyBudget)
        val sparsifySource = Presolver.runSource(
            intProblem(
                Array(3) { IntDomain(-5, 5) },
                Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7),
                Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12),
            ),
            sparsifyConfig,
            sparsifyContext,
        )
        val extraRow = Linear(intArrayOf(4, 6, 9), intArrayOf(0, 1, 2), LinearOp.LE, 15)
        Presolver.run(
            Problem(0, 3, Array(3) { IntDomain(-5, 5) }, sparsifySource.problem.factors.toList() + extraRow).bake(),
            sparsifyConfig,
            sparsifyContext,
        )
        assertEquals(
            PresolveInvocationOutcome.CHANGED,
            sparsifyBudget.invocations.last { it.pass == "sparsify" }.outcome,
        )
    }

    @Test
    fun `a source symmetry run over finite columns should decline so the finite lane analyses them`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4),
        ))
        val budget = PresolveBudget(Long.MAX_VALUE)
        val config = PresolveConfig.parse("off,+symmetry")
        val context = PresolveContext(presolveBudget = budget)
        Presolver.run(Presolver.runSource(problem, config, context).problem.bake(), config, context)

        assertEquals(
            listOf(
                PresolveLane.SOURCE to PresolveInvocationOutcome.ELIGIBILITY_SKIP,
                PresolveLane.FINITE to PresolveInvocationOutcome.CHANGED,
            ),
            budget.invocations.filter { it.pass == "symmetry" }.map { it.lane to it.outcome },
        )
    }

    @Test
    fun `linear misses should stay parked across many unrelated Boolean eliminations`() {
        val problem = Problem(64, 2, Array(2) { IntDomain(0, 2) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
        ) + (0 until 32).flatMap { v ->
            listOf(
                Clause(intArrayOf(Lit.make(2 * v, true), Lit.make(2 * v + 1, true))),
                Clause(intArrayOf(Lit.make(2 * v, true), Lit.make(2 * v + 1, false))),
            )
        })
        for (lane in PresolveLane.entries) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val context = PresolveContext(
                objectiveBoolCoeffs = (0 until 32).associate { 2 * it to 1L }, presolveBudget = budget,
            )
            val config = PresolveConfig.parse("off,+strengthen,+sparsify,+bve")

            val fired = if (lane == PresolveLane.SOURCE) Presolver.runSource(problem, config, context).passesFired
            else Presolver.run(problem.bake(), config, context).passesFired

            assertEquals(listOf(PresolvePass.ELIMINATE_BOOL_VARS), fired)
            assertEquals(1, budget.passCalls["sparsify"])
            assertEquals(1, budget.passCalls["strengthen"])
        }
    }

    @Test
    fun `a SAC refutation during incremental materialization should be terminal`() {
        val source = intProblem(
            Array(4) { IntDomain(0, 1) },
            Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
            Table(intArrayOf(1, 2), longArrayOf(0, 1, 1, 0)),
            Table(intArrayOf(2, 0), longArrayOf(0, 1, 1, 0)),
            Linear(intArrayOf(2), intArrayOf(3), LinearOp.LE, 3),
        ).bake()
        assertIs<PropagationResult.Implied>(source.baked)

        val prepared = Presolver.run(
            source, PresolveConfig.parse("off,+strengthen"),
            PresolveContext.EMPTY.withBakeConfig(BakeConfig(probeIntBounds = true)),
        )

        assertTrue(prepared.infeasible)
        assertEquals(listOf(PresolvePass.STRENGTHEN_COEFFICIENTS), prepared.passesFired)
        assertIs<PropagationResult.Unsat>(prepared.problem.baked)
    }

    @Test
    fun `a completed root refutation should survive an empty finite schedule`() {
        val source = intProblem(
            Array(3) { IntDomain(0, 1) },
            Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
            Table(intArrayOf(1, 2), longArrayOf(0, 1, 1, 0)),
            Table(intArrayOf(2, 0), longArrayOf(0, 1, 1, 0)),
        ).bake()
        assertIs<PropagationResult.Implied>(source.baked)
        val root = RootBaker.reseed(source, BakeConfig(probeIntBounds = true))
        assertIs<PropagationResult.Unsat>(root.baked)

        for (config in listOf(PresolveConfig.NONE, PresolveConfig.parse("off,+strengthen"))) {
            val prepared = Presolver.run(root, config)

            assertTrue(prepared.infeasible)
            assertTrue(prepared.passesFired.isEmpty())
            assertSame(root, prepared.problem)
        }
    }

    @Test
    fun `explicit source strengthening under off should refute an indivisible equality`() {
        val problem = intProblem(Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1), IntDomain(0, 2))

        for (config in listOf(
            PresolveConfig.parse("off,+strengthen"),
            PresolveConfig(PresolveEmphasis.OFF, mapOf(PresolvePass.STRENGTHEN_COEFFICIENTS to true)),
        )) {
            val prepared = Presolver.runSource(problem, config)

            assertTrue(prepared.infeasible)
            assertEquals(listOf(PresolvePass.STRENGTHEN_COEFFICIENTS), prepared.passesFired)
        }
    }

    @Test
    fun `explicit finite strengthening under off should reduce coefficients`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 1) },
            listOf(Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3)),
        ).bake()

        val prepared = Presolver.run(problem, PresolveConfig.parse("off,+strengthen"))

        assertEquals(listOf(PresolvePass.STRENGTHEN_COEFFICIENTS), prepared.passesFired)
        val row = prepared.problem.factors.filterIsInstance<Linear>().single()
        assertEquals(1L, row.bound)
        assertEquals(listOf(1L, 1L), (0 until row.size).map { row.coeff(it) })
    }

    @Test
    fun `an explicit zero round cap should suppress enabled source and finite passes`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 1) },
            listOf(Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3)),
        )
        val baked = problem.bake()
        for (config in listOf(
            PresolveConfig.parse("off,+strengthen").withEffort(maxRounds = 0),
            PresolveConfig(
                PresolveEmphasis.OFF, mapOf(PresolvePass.STRENGTHEN_COEFFICIENTS to true), maxRounds = 0,
            ),
            PresolveConfig.parse("off"),
            PresolveConfig.parse("off,-strengthen"),
            PresolveConfig.parse("off,+strengthen,-strengthen"),
        )) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val context = PresolveContext(presolveBudget = budget)

            val source = Presolver.runSource(problem, config, context)
            val finite = Presolver.run(baked, config, context)

            assertSame(problem, source.problem)
            assertSame(baked, finite.problem)
            assertEquals(emptyList(), source.passesFired)
            assertEquals(emptyList(), finite.passesFired)
            assertEquals(emptyMap(), budget.passCalls)
        }
    }

    @Test
    fun `default clausal optimization should skip automatic variable elimination and preserve optimum`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(0, 1, 2, 3))

        val satReduced = Presolver.runSource(problem, PresolveConfig.DEFAULT, PresolveContext())
        val optReduced = Presolver.runSource(
            problem,
            PresolveConfig.DEFAULT,
            PresolveContext.of(objective, false),
        )
        val optimal = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(optReduced.problem.bake()).minimize(objective, BacktrackParams(randomSeed = 0L)),
        )

        assertTrue(satReduced.problem.factors.size < problem.factors.size)
        assertEquals(problem.factors.size, optReduced.problem.factors.size)
        assertEquals(2.0, optimal.objectiveValue)
    }

    @Test
    fun `default clausal optimization should retain native clause propagation`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )
        val context = PresolveContext.of(LinearObjective(boolWeights = longArrayOf(1, 2, 3)), true)

        val source = Presolver.runSource(problem, PresolveConfig.DEFAULT, context)
        val finite = Presolver.run(source.problem.bake(), PresolveConfig.DEFAULT, context)

        assertTrue(finite.problem.isClausal())
        assertEquals(3, finite.problem.factors.size)
    }

    @Test
    fun `parse should handle aliases and comma lists`() {
        val ctx = PresolveContext.EMPTY
        val autoProblem = PresolveConfig.parse("default").problemPasses(ctx)
        assertTrue(autoProblem.isNotEmpty())
        assertEquals(autoProblem, PresolveConfig.parse(null).problemPasses(ctx))
        assertEquals(autoProblem, PresolveConfig.parse("auto").problemPasses(ctx))
        assertEquals(emptyList(), PresolveConfig.parse("none").problemPasses(ctx))
        assertEquals(
            listOf(PresolvePass.STRENGTHEN_COEFFICIENTS, PresolvePass.ELIMINATE_AFFINE_SINGLETONS),
            PresolveConfig.parse("affine, strengthen").problemPasses(ctx),
        )
        assertFailsWith<IllegalStateException> { PresolveConfig.parse("bogus") }
    }

    @Test
    fun `parse should toggle a single pass with an emphasis plus delta`() {
        val ctx = PresolveContext.EMPTY
        val noSymmetry = PresolveConfig.parse("default,-symmetry")
        assertEquals(PresolveEmphasis.DEFAULT, noSymmetry.emphasis)
        assertEquals(false, noSymmetry.resolved(PresolvePass.BREAK_SYMMETRIES, ctx))
        assertTrue(noSymmetry.resolved(PresolvePass.STRENGTHEN_COEFFICIENTS, ctx))
        val justSymmetry = PresolveConfig.parse("off,+symmetry")
        assertEquals(PresolveEmphasis.OFF, justSymmetry.emphasis)
        assertEquals(true, justSymmetry.resolved(PresolvePass.BREAK_SYMMETRIES, ctx))
        assertEquals(false, justSymmetry.resolved(PresolvePass.STRENGTHEN_COEFFICIENTS, ctx))
        assertFailsWith<IllegalStateException> { PresolveConfig.parse("default,symmetry") }
        assertFailsWith<IllegalStateException> { PresolveConfig.parse("default,+bogus") }
    }

    @Test
    fun `the source lane should drop solution-set-altering passes for a sensitive query`() {
        val auto = PresolveConfig.AUTO
        val sensitive = PresolveContext(solutionSetSensitive = true)
        val sourcePasses = auto.problemPasses(sensitive, PresolvePass.Capability.SOURCE)

        assertTrue(PresolvePass.DUAL_FIX in auto.problemPasses(PresolveContext.EMPTY, PresolvePass.Capability.SOURCE))
        assertTrue(PresolvePass.DUAL_FIX !in sourcePasses)
        assertTrue(sourcePasses.all { it.preservesSolutionSet })
        assertTrue(PresolvePass.STRENGTHEN_COEFFICIENTS in sourcePasses)
    }

    @Test
    fun `auto resolution should be intent-aware and keep SAC opt-in`() {
        val auto = PresolveConfig.AUTO
        assertTrue(PresolvePass.BREAK_SYMMETRIES in auto.problemPasses(PresolveContext.EMPTY))
        assertTrue(
            PresolvePass.BREAK_SYMMETRIES !in
                auto.problemPasses(PresolveContext(solutionSetSensitive = true)),
        )
        assertEquals(false, auto.resolved(PresolvePass.PROBE_INT_BOUNDS, PresolveContext.EMPTY))
        assertEquals(true, PresolveConfig.parse("all").resolved(PresolvePass.PROBE_INT_HOLES, PresolveContext.EMPTY))
        val ls = PresolveConfig(PresolveConfig.AUTO.emphasis, mapOf(PresolvePass.ELIMINATE_BLOCKED_CLAUSES to true))
            .forLocalSearch()
        val lsPasses = ls.problemPasses(PresolveContext.EMPTY)
        assertTrue(PresolvePass.BREAK_SYMMETRIES !in lsPasses)
        assertTrue(PresolvePass.ELIMINATE_BLOCKED_CLAUSES !in lsPasses)
        assertTrue(PresolvePass.STRENGTHEN_COEFFICIENTS in lsPasses)
    }

    @Test
    fun `every pass should round-trip its id and apply cleanly`() {
        val ids = PresolvePass.entries.map { it.id }
        assertEquals(ids.size, ids.toSet().size)
        for (p in PresolvePass.entries) {
            assertSame(p, PresolvePass.fromId(p.id), "id `${p.id}` must round-trip through fromId")
        }
        val trivial = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2), IntDomain(0, 2))
        val baked = trivial.bake()
        for (p in PresolvePass.entries.filter { it.stage == PresolvePass.Stage.PROBLEM }) {
            val applied = Presolver.run(
                baked, PresolveConfig(PresolveEmphasis.OFF, overrides = mapOf(p to true), maxRounds = 1),
            ).problem
            assertEquals(trivial.numIntVars, applied.numIntVars, "${p.id} returned a malformed problem")
        }
    }

    @Test
    fun `affine elimination should be off for solution-set-sensitive queries`() {
        // The eliminated variable is left free, so an enumerator would yield each solution once per spurious value.
        val auto = PresolveConfig.AUTO
        assertTrue(PresolvePass.ELIMINATE_AFFINE_SINGLETONS in auto.problemPasses(PresolveContext.EMPTY))
        assertTrue(
            PresolvePass.ELIMINATE_AFFINE_SINGLETONS !in
                auto.problemPasses(PresolveContext(solutionSetSensitive = true)),
        )
        val lsPasses = auto.forLocalSearch().problemPasses(PresolveContext.EMPTY)
        assertTrue(PresolvePass.ELIMINATE_AFFINE_SINGLETONS in lsPasses)
    }

    @Test
    fun `a wide integer column should not abort productive multi-round reductions under default abort fraction`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1_000_000_000L), IntDomain(3, 3), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 10),
            Product(1, 2, 2),
            Product(2, 3, 3),
        )
        val config = PresolveConfig.parse("off,+strengthen,+structural")
        for (lane in PresolveLane.entries) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val context = PresolveContext(presolveBudget = budget)
            val reduced = when (lane) {
                PresolveLane.SOURCE -> Presolver.runSource(problem, config, context).problem
                PresolveLane.FINITE -> Presolver.run(problem.bake(), config, context).problem
            }

            assertTrue(budget.rounds >= 2, "$lane rounds=${budget.rounds}")
            assertTrue(reduced.factors.isEmpty(), "$lane")
            assertEquals(0L, reduced.intBounds.lower(2), "$lane")
            assertEquals(0L, reduced.intBounds.upper(2), "$lane")
            assertEquals(0L, reduced.intBounds.lower(3), "$lane")
            assertEquals(0L, reduced.intBounds.upper(3), "$lane")
        }
    }

    @Test
    fun `default presolve should run SAT reductions on clausal models while honoring overrides and counting`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
        )
        fun satisfyingAssignments(p: Problem): Set<List<Boolean>> = (0 until 8).mapNotNull { mask ->
            val values = BooleanArray(3) { mask and (1 shl it) != 0 }
            val ok = p.factors.filterIsInstance<Clause>().all { c ->
                c.literals.any { Lit.evaluate(it, values[Lit.variable(it)]) }
            }
            if (ok) values.toList() else null
        }.toSet()

        val expectedSolutions = setOf(listOf(true, true, false), listOf(false, false, true))
        val defaultRes = Presolver.runSource(problem, PresolveConfig.DEFAULT)
        assertTrue(defaultRes.problem.factors.isEmpty())

        val countingRes = Presolver.runSource(
            problem,
            PresolveConfig.DEFAULT,
            PresolveContext(solutionSetSensitive = true),
        )
        assertEquals(expectedSolutions, satisfyingAssignments(countingRes.problem))

        val noSatElimRes = Presolver.runSource(problem, PresolveConfig.parse("default,-bve,-bce,-impl-graph"))
        assertEquals(expectedSolutions, satisfyingAssignments(noSatElimRes.problem))
        assertTrue(noSatElimRes.problem.factors.isNotEmpty())
    }

    // Four disjoint size-4 AMO cliques paired with asymmetric permutation clauses so every variable
    // stays unforced, non-symmetric, and above BVE/BCE thresholds while leaving 4 cliques for AMO merge.
    private fun clausalAmoFactors(): List<Clause> = buildList {
        for (group in 0 until 4) {
            val base = group * 4
            for (i in 0 until 4) {
                for (j in i + 1 until 4) {
                    add(Clause(intArrayOf(Lit.make(base + i, false), Lit.make(base + j, false))))
                }
            }
        }
        val perms = listOf(
            intArrayOf(0, 1, 2, 3), intArrayOf(0, 2, 3, 1), intArrayOf(0, 3, 1, 2),
            intArrayOf(1, 0, 3, 2), intArrayOf(1, 2, 0, 3), intArrayOf(1, 3, 2, 0),
            intArrayOf(2, 0, 1, 3), intArrayOf(2, 1, 3, 0), intArrayOf(2, 3, 0, 1),
            intArrayOf(3, 0, 2, 1), intArrayOf(3, 1, 0, 2), intArrayOf(3, 2, 1, 0),
            intArrayOf(0, 1, 3, 2), intArrayOf(0, 2, 1, 3), intArrayOf(1, 0, 2, 3),
            intArrayOf(1, 3, 0, 2), intArrayOf(3, 1, 2, 0), intArrayOf(1, 2, 3, 0),
        )
        for (p in perms) {
            add(Clause(IntArray(4) { g -> Lit.make(g * 4 + p[g], true) }))
        }
    }

    @Test
    fun `default clausal satisfaction should retain Sat profile and native SAT eligibility`() {
        val problem = Problem(16, 0, emptyArray(), clausalAmoFactors())

        val outcome = PresolvePipeline.run(
            problem,
            linearObjective = null,
            config = PresolveConfig.DEFAULT,
            solutionSetSensitive = false,
        )

        assertTrue(outcome.problem.isClausal())
        assertEquals(ProblemClass.Sat, problemClassOf(outcome.problem))
        assertTrue(PropagationProblem(outcome.problem).isNativeSatEligible)
        assertTrue(outcome.problem.factors.filterIsInstance<Cardinality>().isEmpty())
    }

    @Test
    fun `explicit amo-clique or aggressive presolve should still merge clausal cliques`() {
        val problem = Problem(16, 0, emptyArray(), clausalAmoFactors())

        for (spec in listOf("default,+amo-clique", "aggressive")) {
            val reduced = Presolver.runSource(problem, PresolveConfig.parse(spec)).problem

            assertTrue(reduced.factors.filterIsInstance<Cardinality>().isNotEmpty(), spec)
        }
    }

    @Test
    fun `nonclausal problems should still merge at-most-one cliques under default presolve`() {
        val pb = Problem(
            16,
            0,
            emptyArray(),
            clausalAmoFactors() + PseudoBoolean(
                longArrayOf(2, 2, 1),
                intArrayOf(Lit.make(0, true), Lit.make(4, true), Lit.make(8, true)),
                PbOp.GE,
                3,
            ),
        )
        val cp = Problem(
            16,
            2,
            arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            clausalAmoFactors() + Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4),
        )

        for ((label, problem) in listOf("pseudo-Boolean" to pb, "finite-CP" to cp)) {
            val reduced = Presolver.runSource(problem, PresolveConfig.DEFAULT).problem

            assertTrue(reduced.factors.filterIsInstance<Cardinality>().isNotEmpty(), label)
        }
    }

    @Test
    fun `a model reduced to pure clauses during presolve should skip at-most-one clique merging`() {
        val redundantPb = PseudoBoolean(
            longArrayOf(2, 2),
            intArrayOf(Lit.make(0, true), Lit.make(1, true)),
            PbOp.LE,
            5,
        )
        val problem = Problem(16, 0, emptyArray(), clausalAmoFactors() + redundantPb)

        val reduced = Presolver.runSource(
            problem,
            PresolveConfig.DEFAULT,
            PresolveContext(solutionSetSensitive = true),
        ).problem

        assertTrue(reduced.isClausal())
        assertEquals(ProblemClass.Sat, problemClassOf(reduced))
        assertTrue(PropagationProblem(reduced).isNativeSatEligible)
    }
}
