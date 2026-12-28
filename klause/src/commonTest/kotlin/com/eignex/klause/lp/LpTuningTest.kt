package com.eignex.klause.lp

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.harvestRootCuts
import com.eignex.klause.lp.cut.CliqueCutSeparator
import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.KnapsackCoverSeparator
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.separateRootCuts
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
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxationTuning
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.qflra.ExactLiraReduction
import com.eignex.klause.theory.qflra.ExactLiraReductionCache
import com.eignex.klause.theory.qflra.SearchNode
import com.eignex.klause.theory.qflra.legacyExactLiraSource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LpTuningTest {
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
