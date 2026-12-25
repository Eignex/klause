package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.movesource.MoveSourceCatalog
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.localsearch.movesource.ViolatedRepairs
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LocalSearchTuningTest {
    @Test
    fun `state should apply overridden implied factor initial weight`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 5)),
            factors = arrayOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
                Clause(intArrayOf(Lit.make(0, true))),
            ),
            impliedFactorMask = booleanArrayOf(true, false),
        ).bake()
        val state = LocalSearchState(
            problem,
            Random(0),
            LocalSearchTuning.DEFAULT.copy(impliedFactorInitialWeight = 0.4),
        )

        assertEquals(0.4, state.weights.baseFactorWeights[0], 1e-9)
        assertEquals(1.0, state.weights.baseFactorWeights[1], 1e-9)
    }

    @Test
    fun `solver withTuning should narrow wide cumulative domains to the tuned schedule window`() {
        val wide = IntDomain(0L, 1L shl 32)
        val problem = intProblem(
            arrayOf(wide, wide),
            Cumulative(
                starts = intArrayOf(0, 1),
                durations = longArrayOf(1L, 1L),
                resources = longArrayOf(1L, 1L),
                capacity = 1L,
            ),
        ).bake()
        val tuned = LocalSearchSolver(problem).withTuning(LocalSearchTuning.DEFAULT.copy(scheduleWindow = 100L))

        assertEquals(IntDomain(0L, 99L), tuned.engine.model.domains[0])
        assertEquals(IntDomain(0L, 99L), tuned.engine.model.domains[1])
    }

    @Test
    fun `schedule window should saturate when window exceeds remaining long range`() {
        val wide = IntDomain(10L, 1L shl 32)
        assertEquals(wide, scheduleWindow(wide, Long.MAX_VALUE))
    }

    @Test
    fun `catalog violated repairs should honor tuning default while explicit source keeps its sample count`() {
        val factors = Array<Factor>(10) { i ->
            Clause(intArrayOf(Lit.make(2 * i, true), Lit.make(2 * i + 1, true)))
        }
        val problem = Problem(
            numBoolVars = 20,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
        ).bake()
        val state = LocalSearchState(
            problem,
            Random(0),
            LocalSearchTuning.DEFAULT.copy(defaultViolatedSample = 1),
        )
        for (i in 0 until 20) state.assignment.setBool(i, false)
        state.initializeFactors()

        val catalogSink = MoveSink()
        MoveSourceCatalog.configured("violated").source.generate(state, catalogSink)
        val explicitSink = MoveSink()
        ViolatedRepairs(sampleCount = 4).generate(state, explicitSink)

        assertEquals(2, catalogSink.size)
        assertEquals(8, explicitSink.size)
    }

    @Test
    fun `objective seed should cap geometric steps at overridden objective seed max step`() {
        val problem = intProblem(arrayOf(IntDomain(0, 1000))).bake()
        val smallStep = LocalSearchState(
            problem,
            Random(0),
            LocalSearchTuning.DEFAULT.copy(objectiveSeedMaxStep = 2),
        )
        val largeStep = LocalSearchState(
            problem,
            Random(0),
            LocalSearchTuning.DEFAULT.copy(objectiveSeedMaxStep = 64),
        )
        val objective = FunctionalObjective(
            objectiveVar = 0,
            minimize = true,
            nodes = emptyList(),
            leafVars = intArrayOf(0),
        )
        for (state in listOf(smallStep, largeStep)) {
            state.assignment.setInt(0, 500L)
            state.initializeFactors()
            state.shaping.objective = objective
        }

        val smallSink = MoveSink()
        val largeSink = MoveSink()
        ObjectiveSeed().generate(smallStep, smallSink)
        ObjectiveSeed().generate(largeStep, largeSink)

        assertTrue(smallSink.size < largeSink.size)
    }

    @Test
    fun `objective seed should terminate without overflow at large max step`() {
        val wideProblem = intProblem(arrayOf(IntDomain(0L, 1L shl 32))).bake()
        val wideState = LocalSearchState(
            wideProblem,
            Random(0),
            LocalSearchTuning.DEFAULT.copy(objectiveSeedMaxStep = 1 shl 30),
        )
        wideState.assignment.setInt(0, 1L shl 31)
        wideState.initializeFactors()
        wideState.shaping.objective = FunctionalObjective(
            objectiveVar = 0,
            minimize = true,
            nodes = emptyList(),
            leafVars = intArrayOf(0),
        )
        val wideSink = MoveSink()
        ObjectiveSeed().generate(wideState, wideSink)
        assertTrue(wideSink.size > 0)
    }

    @Test
    fun `source execution should accept localsearch tuning overrides and solve satisfiable models`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 7),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.SATISFY,
                FiniteEngine.LOCAL_SEARCH,
            ),
        )
        val options = ExecutionOptions(ExecutionOption.seed(0L), ExecutionOption.nodeLimit(10_000L)).withTuning(
            listOf(
                "localsearch.implied-factor-initial-weight=0.2",
                "localsearch.default-violated-sample=2",
                "localsearch.default-pair-swap-cap=4",
                "localsearch.objective-seed-max-step=256",
            ),
        )
        val result = SourceSetup.execute(SourceExecutionRequest(invocation, options))
        assertIs<SourceAnswer.Satisfied>(result.answer)
    }
}
