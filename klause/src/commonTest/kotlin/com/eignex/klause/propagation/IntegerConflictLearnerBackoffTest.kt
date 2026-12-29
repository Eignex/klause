package com.eignex.klause.propagation

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IntegerConflictLearnerBackoffTest : RuntimeInitializedTest() {
    @Test
    fun `sustained zero admission conflicts should trigger backoff and reduce analysis work`() {
        val native = mixedConflictSession()
        assertIs<PropagationResult.Implied>(native.pinIntAtMost(2, 7))
        val state = native.explanationState

        repeat(INTEGER_LEARNING_BACKOFF_WARMUP) {
            val conflict = assertIs<PropagationResult.Unsat>(native.pinInt(3, 2))
            assertTrue(assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause).asserting)
            native.popToLevel(1)
        }
        val warmupWork = state.integerRowAnalysisWork
        assertEquals(0L, state.integerRowDeclines[IntegerLearningDecline.Backoff.ordinal])

        val postWarmupConflicts = INTEGER_LEARNING_BACKOFF_WARMUP * 4
        repeat(postWarmupConflicts) {
            val conflict = assertIs<PropagationResult.Unsat>(native.pinInt(3, 2))
            assertTrue(assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause).asserting)
            native.popToLevel(1)
        }

        val backoffSkips = state.integerRowDeclines[IntegerLearningDecline.Backoff.ordinal]
        val postWarmupWork = state.integerRowAnalysisWork - warmupWork
        assertTrue(backoffSkips > 0L)
        assertTrue(postWarmupWork < warmupWork)
    }

    @Test
    fun `a row admission during a probe should reset backoff immediately`() {
        val native = mixedConflictSession()
        assertIs<PropagationResult.Implied>(native.pinIntAtMost(2, 7))

        repeat(INTEGER_LEARNING_BACKOFF_WARMUP) {
            assertIs<PropagationResult.Unsat>(native.pinInt(3, 2))
            native.popToLevel(1)
        }

        // First post-warmup conflict is skipped by stride 2 even though its conflict is derivable.
        val skipped = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(0, 2))
        assertIs<ConflictAnalyzer.AnalysisResult.Learned>(skipped.learnedClause)
        native.popToLevel(1)

        // Failing the stride-2 probe widens the stride to 4 (3 skipped conflicts before the next probe).
        assertIs<PropagationResult.Unsat>(native.pinInt(3, 2))
        native.popToLevel(1)
        repeat(3) {
            val backedOff = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(0, 2))
            assertIs<ConflictAnalyzer.AnalysisResult.Learned>(backedOff.learnedClause)
            native.popToLevel(1)
        }

        // Next conflict is a probe: it derives a row, and admitting it resets the backoff stride to 1.
        val probed = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(0, 2))
        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedIntegerRow>(probed.learnedClause)
        native.admitLearnedRow(learned)
        assertEquals(1L, native.intDomain(0).max)

        // Immediately after admission, another derivable conflict runs without skipping.
        assertIs<PropagationResult.Implied>(native.pinIntAtMost(7, 7))
        val resumed = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(5, 2))
        assertIs<ConflictAnalyzer.AnalysisResult.LearnedIntegerRow>(resumed.learnedClause)
    }

    @Test
    fun `derived rows that are never admitted should also trigger backoff`() {
        val native = mixedConflictSession()
        assertIs<PropagationResult.Implied>(native.pinIntAtMost(2, 7))

        // Repeatedly derive rows without admitting them so admission stalls while derivation succeeds.
        repeat(INTEGER_LEARNING_BACKOFF_WARMUP) {
            val conflict = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(0, 2))
            assertIs<ConflictAnalyzer.AnalysisResult.LearnedIntegerRow>(conflict.learnedClause)
            native.popToLevel(1)
        }

        val skipped = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(0, 2))
        assertIs<ConflictAnalyzer.AnalysisResult.Learned>(skipped.learnedClause)
        native.popToLevel(1)

        // Periodic probe still fires and derives a row.
        val probed = assertIs<PropagationResult.Unsat>(native.pinIntAtLeast(0, 2))
        assertIs<ConflictAnalyzer.AnalysisResult.LearnedIntegerRow>(probed.learnedClause)
    }

    @Test
    fun `cancellation during derivation should not advance backoff`() {
        val width = 24
        val native = wideConflictWithStallPairSession(width)
        var armed = false
        var polls = 0
        val cp = CpSearchComponent(native)
        val shared = SearchSession(
            listOf(cp),
            atoms = SearchAtomRegistry(0),
            cancellation = ExecutionControl { armed && ++polls >= 20 },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(width + 1, 200)))

        repeat(INTEGER_LEARNING_BACKOFF_WARMUP - 1) {
            assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntEqual(width + 2, 2)))
            shared.popTo(1)
        }

        armed = true
        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntAtLeast(0, 5)))
        assertIs<ConflictAnalyzer.AnalysisResult.NotApplicable>(cp.lastConflict?.learnedClause)
        shared.popTo(1)

        armed = false
        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntAtLeast(0, 5)))
        assertIs<ConflictAnalyzer.AnalysisResult.LearnedIntegerRow>(cp.lastConflict?.learnedClause)
    }

    @Test
    fun `backtrack optimization with stalled arithmetic conflicts should be sound and deterministic`() {
        val problem = stalledOptimizationProblem().bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, 0L, 0L, 0L, 0L, 0L))
        val params = BacktrackParams(
            randomSeed = 7L,
            pbLearning = false,
            integerRowLearning = true,
            objectiveGuidedValues = false,
            maxDecisions = 5_000,
        )

        val first = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))
        val second = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))

        assertEquals(first.objective, second.objective)
        for (v in 0 until problem.numIntVars) {
            assertEquals(first.sample.intValue(v), second.sample.intValue(v))
        }
        val x = first.sample.intValue(0)
        val y = first.sample.intValue(1)
        val z = first.sample.intValue(2)
        assertTrue(2 * x <= y)
        assertTrue(2 * x + y <= z)
        assertEquals(3L, x)
    }

    // Combines two derivable doubling triples (0..2 and 5..7) with a non-derivable rounding conflict pair (3..4).
    private fun mixedConflictSession() = PropagationSession(Problem(0, 8, arrayOf(
        IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24),
        IntDomain(0, 3), IntDomain(0, 2),
        IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24),
    ), arrayOf(
        Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        Linear(intArrayOf(1, 2), intArrayOf(3, 4), LinearOp.LE, 3),
        Linear(intArrayOf(-1, -2), intArrayOf(3, 4), LinearOp.LE, -3),
        Linear(intArrayOf(2, -1), intArrayOf(5, 6), LinearOp.LE, 0),
        Linear(intArrayOf(2, 1, -1), intArrayOf(5, 6, 7), LinearOp.LE, 0),
    )), pbLearning = false).apply { enableIntegerRowLearning() }

    private fun wideConflictWithStallPairSession(width: Int): PropagationSession {
        val factors = Array<Factor>(width + 3) { index ->
            when {
                index < width -> Linear(intArrayOf(2, -1), intArrayOf(0, index + 1), LinearOp.LE, 0)
                index == width -> Linear(
                    IntArray(width + 1) { if (it == width) -1 else 1 },
                    IntArray(width + 1) { it + 1 },
                    LinearOp.LE,
                    0,
                )
                index == width + 1 -> Linear(intArrayOf(1, 2), intArrayOf(width + 2, width + 3), LinearOp.LE, 3)
                else -> Linear(intArrayOf(-1, -2), intArrayOf(width + 2, width + 3), LinearOp.LE, -3)
            }
        }
        val domains = Array(width + 4) {
            IntDomain(0, when (it) {
                0 -> 6
                width + 1 -> 288
                width + 2 -> 3
                width + 3 -> 2
                else -> 12
            })
        }
        return PropagationSession(Problem(0, width + 4, domains, factors), pbLearning = false)
            .apply { enableIntegerRowLearning() }
    }

    private fun stalledOptimizationProblem() = Problem(0, 6, arrayOf(
        IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 15),
        IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 5),
    ), arrayOf(
        Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        Linear(intArrayOf(1, 2, 2), intArrayOf(3, 4, 5), LinearOp.LE, 7),
        Linear(intArrayOf(-1, -2, -2), intArrayOf(3, 4, 5), LinearOp.LE, -7),
    ))
}
