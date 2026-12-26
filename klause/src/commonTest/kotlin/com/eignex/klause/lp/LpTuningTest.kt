package com.eignex.klause.lp

import com.eignex.klause.boolProblem
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.harvestRootCuts
import com.eignex.klause.lp.cut.AggregationMirSeparator
import com.eignex.klause.lp.cut.CliqueCutSeparator
import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.KnapsackCoverSeparator
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.separateRootCuts
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxationTuning
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.qflra.ExactLiraReduction
import com.eignex.klause.theory.qflra.ExactLiraReductionCache
import com.eignex.klause.theory.qflra.SearchNode
import com.eignex.klause.theory.qflra.legacyExactLiraSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpTuningTest {
    @Test
    fun `table hull projection should honor overridden max table tuples`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 3) },
            Table(
                intArrayOf(0, 1),
                longArrayOf(0L, 0L, 1L, 2L, 2L, 1L, 3L, 3L),
            ),
        ).bake()
        val session = PropagationSession(problem)

        val defaultRel = CpToLpRelaxation(problem, objective = null, tableHull = true).build(session)
        val cappedRel = CpToLpRelaxation(
            problem,
            objective = null,
            tableHull = true,
            lpTuning = LpTuning.DEFAULT.copy(relaxation = LpRelaxationTuning.DEFAULT.copy(hullCompactMaxColumns = 2)),
        ).build(session)

        assertTrue(defaultRel.model.m > 0)
        assertEquals(0, cappedRel.model.m)
    }

    @Test
    fun `open bound tightening should honor overridden max side solves`() {
        val declared = arrayOf(OpenIntBounds(0L, null), OpenIntBounds(0L, null))
        val rows = listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5))

        val defaultResult = tightenOpenIntBounds(
            declared,
            rows,
            cancellation = ExecutionControl.Never,
            tuning = LpTuning.DEFAULT.copy(fbbtMaxPasses = 0),
        )
        val cappedResult = tightenOpenIntBounds(
            declared,
            rows,
            cancellation = ExecutionControl.Never,
            tuning = LpTuning.DEFAULT.copy(
                fbbtMaxPasses = 0,
                bounding = LpBoundingTuning.DEFAULT.copy(obbtMaxVars = 0),
            ),
        )

        assertEquals(5L, defaultResult.bounds[0].hi)
        assertNull(cappedResult.bounds[0].hi)
    }

    @Test
    fun `exact bound refutation should honor overridden max rounds`() {
        val declared = arrayOf(OpenIntBounds(0L, null), OpenIntBounds(0L, null))
        val rows = listOf(
            Linear(intArrayOf(-1), intArrayOf(0), LinearOp.LE, -2),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
        )

        val defaultRefuted = exactBoundsInfeasible(declared, rows, ExecutionControl.Never)
        val cappedRefuted = exactBoundsInfeasible(
            declared,
            rows,
            ExecutionControl.Never,
            tuning = LpTuning.DEFAULT.copy(maxRefutationRounds = 0),
        )

        assertTrue(defaultRefuted)
        assertFalse(cappedRefuted)
    }

    @Test
    fun `lp params should preserve tuning across copies into lp engine root cut harvesting`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 5) },
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 5),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L))
        val session = PropagationSession(problem)
        val relaxer = CpToLpRelaxation(problem, objective)
        val defaultParams = LpParams(lpPlan = LpPlan(bounding = true))
            .withTuning(LpTuning.DEFAULT)
            .withComponentReuseWorkHorizon(50_000L)
            .copy(lpPlan = LpPlan(bounding = true, cuts = true))
        val zeroRoundParams = LpParams(lpPlan = LpPlan(bounding = true))
            .withTuning(LpTuning.DEFAULT.copy(cut = CutTuning.DEFAULT.copy(defaultRootCutRounds = 0)))
            .withComponentReuseWorkHorizon(50_000L)
            .copy(lpPlan = LpPlan(bounding = true, cuts = true))

        val defaultCuts = LpEngine(
            problem,
            objective,
            defaultParams,
            SolveStatsSink(backend = "test"),
        ).use { it.harvestRootCuts(relaxer, session, emptyList(), gomory = true, mir = true) }
        val zeroRoundCuts = LpEngine(
            problem,
            objective,
            zeroRoundParams,
            SolveStatsSink(backend = "test"),
        ).use { it.harvestRootCuts(relaxer, session, emptyList(), gomory = true, mir = true) }

        assertTrue(defaultCuts.isNotEmpty())
        assertTrue(zeroRoundCuts.isEmpty())
    }

    @Test
    fun `model cut separator should skip overflowing zero half pairs when max int rhs is large`() {
        val model = ExactLpModel(
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(1L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(-1L))),
            ),
            rhs = listOf(
                ExactLpNumber.of(5_000_000_000_000_000_000L),
                ExactLpNumber.of(5_000_000_000_000_000_001L),
            ),
            columns = listOf(
                ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = true),
                ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = true),
                ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
                ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
            ),
            rows = List(2) { ExactLpRow(global = true) },
            objective = ExactLpObjective(List(4) { ExactLpNumber.of(0L) }),
        )

        val cuts = ModelCutSeparator.separate(
            exactModel = model,
            lpModel = null,
            basis = null,
            primal = doubleArrayOf(0.5, 0.5),
            numericalMode = false,
            globalBoundsOnly = true,
            tuning = CutTuning.DEFAULT.copy(modelCutMaxIntRhs = Long.MAX_VALUE),
        )

        assertTrue(cuts.all { it.rhs >= 0.0 })
    }

    @Test
    fun `knapsack cover separator should keep bare cover when lift capacity exceeds int max`() {
        val lits = IntArray(3) { Lit.make(it, true) }
        val problem = boolProblem(
            3,
            PseudoBoolean(longArrayOf(2_000_000_000L, 2_000_000_000L, 100L), lits, PbOp.LE, 3_000_000_000L),
        )
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, objective = null).build(session)
        val primal = DoubleArray(relaxation.model.n)
        primal[relaxation.boolColOf[0]] = 1.0
        primal[relaxation.boolColOf[1]] = 0.8
        primal[relaxation.boolColOf[2]] = 0.0

        val cuts = KnapsackCoverSeparator().separate(
            CutContext(
                problem,
                relaxation,
                primal,
                session,
                tuning = CutTuning.DEFAULT.copy(maxCoverLiftCapacity = 3_500_000_000L),
            ),
        )

        assertEquals(1, cuts.size)
        assertEquals(1L, cuts.single().rhs)
        assertEquals(2, cuts.single().terms.size)
    }

    @Test
    fun `cut pool should honor overridden max consecutive inactive from tuning`() {
        val cut = Cut(SparseLongRow.takeSorted(intArrayOf(0), longArrayOf(1L)), Relation.LE, 2L, global = true)
        val defaultPool = CutPool()
        val eagerPool = CutPool(tuning = CutTuning.DEFAULT.copy(cutPoolMaxConsecutiveInactive = 1))
        defaultPool.add(cut)
        eagerPool.add(cut)

        defaultPool.observe(doubleArrayOf(0.0))
        eagerPool.observe(doubleArrayOf(0.0))

        assertEquals(1, defaultPool.size)
        assertEquals(0, eagerPool.size)
    }

    @Test
    fun `root cut rounds should skip separation when max root cuts per round is zero`() {
        val model = ExactLpModel(
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(2L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(2L))),
            ),
            rhs = listOf(ExactLpNumber.of(5L)),
            columns = listOf(
                ExactLpColumn(
                    ExactLpBounds(
                        lower = ExactLpSide(ExactLpNumber.of(0L)),
                        upper = ExactLpSide(ExactLpNumber.of(5L)),
                    ),
                    integral = true,
                ),
                ExactLpColumn(
                    ExactLpBounds(
                        lower = ExactLpSide(ExactLpNumber.of(0L)),
                        upper = ExactLpSide(ExactLpNumber.of(5L)),
                    ),
                    integral = true,
                ),
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
            ),
            rows = listOf(ExactLpRow(global = true)),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(1L), ExactLpNumber.of(1L), ExactLpNumber.of(0L)),
            ),
        )
        val initial = RootCutPoint("initial", 2.5, doubleArrayOf(2.5, 0.0, 0.0), basis = null)

        var defaultResolved = false
        var zeroResolved = false
        LpScopedSolver(LpExactState(model)).use { solver ->
            solver.separateRootCuts(
                initial = initial,
                maxRounds = 2,
                numericalMode = true,
                feasibilityTolerance = SIMPLEX_FEASIBILITY_TOLERANCE,
                stop = ExecutionControl.Never,
                nextRowId = { 1L },
                tuning = CutTuning.DEFAULT,
            ) { round, _ ->
                if (round.rows.isNotEmpty()) defaultResolved = true
                null
            }
            val result = solver.separateRootCuts(
                initial = initial,
                maxRounds = 2,
                numericalMode = true,
                feasibilityTolerance = SIMPLEX_FEASIBILITY_TOLERANCE,
                stop = ExecutionControl.Never,
                nextRowId = { 2L },
                tuning = CutTuning.DEFAULT.copy(maxRootCutsPerRound = 0),
            ) { _, _ ->
                zeroResolved = true
                null
            }
            assertEquals("initial", result)
        }

        assertTrue(defaultResolved)
        assertFalse(zeroResolved)
    }

    @Test
    fun `root cut rounds should cap each round to remaining total root cut allowance`() {
        val model = ExactLpModel(
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(2L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(2L))),
            ),
            rhs = listOf(ExactLpNumber.of(5L)),
            columns = listOf(
                ExactLpColumn(
                    ExactLpBounds(
                        lower = ExactLpSide(ExactLpNumber.of(0L)),
                        upper = ExactLpSide(ExactLpNumber.of(5L)),
                    ),
                    integral = true,
                ),
                ExactLpColumn(
                    ExactLpBounds(
                        lower = ExactLpSide(ExactLpNumber.of(0L)),
                        upper = ExactLpSide(ExactLpNumber.of(5L)),
                    ),
                    integral = true,
                ),
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
            ),
            rows = listOf(ExactLpRow(global = true)),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(1L), ExactLpNumber.of(1L), ExactLpNumber.of(0L)),
            ),
        )
        fun dummyRow(id: Long) = LpScopedRow(
            id = id,
            terms = ExactLpRowTerms.fromColumns(intArrayOf(0)) { ExactLpNumber.of(1L) },
            rhs = ExactLpNumber.of(5L),
            logical = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
            metadata = ExactLpRow(global = true),
        )
        val initial = RootCutPoint("initial", 2.5, doubleArrayOf(2.5, 0.0, 0.0), basis = null)
        val roundSizes = ArrayList<Int>()
        var nextId = 1L

        LpScopedSolver(LpExactState(model)).use { solver ->
            solver.separateRootCuts(
                initial = initial,
                maxRounds = 3,
                numericalMode = true,
                feasibilityTolerance = SIMPLEX_FEASIBILITY_TOLERANCE,
                stop = ExecutionControl.Never,
                nextRowId = { nextId++ },
                separateStructure = { round, _ ->
                    round.rows.add(dummyRow(nextId++))
                    round.rows.add(dummyRow(nextId++))
                },
                tuning = CutTuning.DEFAULT.copy(maxRootCuts = 3, maxRootCutsPerRound = 2),
            ) { round, point ->
                roundSizes.add(round.rows.size)
                RootCutPoint("next", point.objective + 1.0, point.primal, point.basis)
            }
        }

        assertEquals(listOf(2, 1), roundSizes)
    }

    @Test
    fun `exact lira reduction cache should honor overridden source lp work quantum`() {
        val model = intProblem(
            arrayOf(IntDomain(0, 5)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
        )
        val prepared = legacyExactLiraSource(model)

        val defaultResult = ExactLiraReductionCache(
            model,
            prepared.exactForms,
            emptyMap(),
            solveContext = { LpSolveContext.Production },
            lpTuning = LpTuning.DEFAULT,
        ) {}.use { it.reduce(IntArray(0), SearchNode(), ExecutionControl.Never) }
        val cappedResult = ExactLiraReductionCache(
            model,
            prepared.exactForms,
            emptyMap(),
            solveContext = { LpSolveContext.Production },
            lpTuning = LpTuning.DEFAULT.copy(sourceLpWorkQuantum = 1L),
        ) {}.use { it.reduce(IntArray(0), SearchNode(), ExecutionControl.Never) }

        assertIs<ExactLiraReduction.Bounded>(defaultResult)
        assertEquals(ExactLiraReduction.Interrupted, cappedResult)
    }

    @Test
    fun `aggregation mir separator should skip separation when max aggregation rows is zero`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 5) },
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3),
        ).bake()
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, objective = null).build(session)
        val primal = DoubleArray(relaxation.model.n)
        primal[relaxation.intColOf[0]] = 0.75
        primal[relaxation.intColOf[1]] = 0.75

        val defaultCuts = AggregationMirSeparator().separate(
            CutContext(problem, relaxation, primal, session, tuning = CutTuning.DEFAULT),
        )
        val zeroCuts = AggregationMirSeparator().separate(
            CutContext(problem, relaxation, primal, session, tuning = CutTuning.DEFAULT.copy(maxAggregationRows = 0)),
        )

        assertTrue(defaultCuts.isNotEmpty())
        assertTrue(zeroCuts.isEmpty())
    }

    @Test
    fun `cumulative relaxation should handle int max makespan vars without preallocation overflow`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 20)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 2), LinearOp.LE, -2),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.LE, -2),
            Cumulative(intArrayOf(0, 1), longArrayOf(2L, 2L), longArrayOf(1L, 1L), capacity = 1L),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L))
        val session = PropagationSession(problem)

        val relaxation = CpToLpRelaxation(
            problem,
            objective,
            cumulative = true,
            lpTuning = LpTuning.DEFAULT.copy(
                relaxation = LpRelaxationTuning.DEFAULT.copy(maxMakespanVars = Int.MAX_VALUE),
            ),
        ).build(session)

        assertTrue(relaxation.model.m >= 3)
    }

    @Test
    fun `source execution should apply model facing lp tuning overrides end to end`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 5) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))
        val options = ExecutionOptions(ExecutionOption.seed(0L)).withTuning(
            listOf(
                "lp.fbbt-max-passes=8",
                "lp.ladder-warmup=32",
                "lp.min-node-work-ops=5000",
                "lp.cut-pool-max-cuts=512",
                "lp.default-root-cut-rounds=4",
                "lp.hull-compact-max-columns=512",
                "lp.hull-expanded-max-columns=2048",
            ),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, options))

        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val rational = assertIs<SourceValue.Rational>(optimal.value)
        assertEquals(BigFraction.ofLong(3L), rational.value)
    }

    @Test
    fun `clique cut separator should emit cuts with budget and stop cleanly when work limit is zero`() {
        val problem = cliqueProblem()
        val objective = LinearObjective(boolWeights = longArrayOf(-1L, -1L, -1L, -1L))
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, objective).build(session)
        val primal = DoubleArray(relaxation.model.n) { 0.5 }
        val separator = CliqueCutSeparator()

        val cutsWithBudget = separator.separate(CutContext(problem, relaxation, primal, session))
        val cutsWithZeroBudget = separator.separate(CutContext(problem, relaxation, primal, session, workLimit = 0L))
        val cutsWithZeroRootTuning = separator.separate(
            CutContext(
                problem,
                relaxation,
                primal,
                session,
                tuning = CutTuning.DEFAULT.copy(rootCutWorkLimit = 0L),
            ),
        )

        assertTrue(cutsWithBudget.isNotEmpty())
        assertTrue(cutsWithZeroBudget.isEmpty())
        assertTrue(cutsWithZeroRootTuning.isEmpty())
    }

    @Test
    fun `root cut harvesting should honor root cut work budget shutoff through lp engine`() {
        val problem = cliqueProblem().bake()
        val objective = LinearObjective(boolWeights = longArrayOf(-1L, -1L, -1L, -1L))
        val session = PropagationSession(problem)
        val relaxer = CpToLpRelaxation(problem, objective)
        val defaultParams = LpParams(lpPlan = LpPlan(bounding = true, cuts = true))
        val zeroWorkParams = LpParams(lpPlan = LpPlan(bounding = true, cuts = true))
            .withTuning(LpTuning.DEFAULT.copy(cut = CutTuning.DEFAULT.copy(rootCutWorkLimit = 0L)))

        val defaultCuts = LpEngine(problem, objective, defaultParams, SolveStatsSink(backend = "test")).use {
            it.harvestRootCuts(relaxer, session, listOf(CliqueCutSeparator()), gomory = false, mir = false)
        }
        val zeroWorkCuts = LpEngine(problem, objective, zeroWorkParams, SolveStatsSink(backend = "test")).use {
            it.harvestRootCuts(relaxer, session, listOf(CliqueCutSeparator()), gomory = false, mir = false)
        }

        assertTrue(defaultCuts.isNotEmpty())
        assertTrue(zeroWorkCuts.isEmpty())
    }

    private fun cliqueProblem() = boolProblem(
        4,
        Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), min = 0, max = 1),
        Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
        Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
        Clause(intArrayOf(Lit.make(0, false), Lit.make(3, false))),
        Clause(intArrayOf(Lit.make(1, false), Lit.make(3, false))),
        Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
    )
}
