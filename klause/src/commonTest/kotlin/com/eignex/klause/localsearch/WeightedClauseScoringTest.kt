package com.eignex.klause.localsearch

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class WeightedClauseScoringTest {
    @Test
    fun `a compound move should price overlapping clauses once with flip parity`() {
        val ready = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf("11 1 2 0\n7 -1 3 0\n3 -2 0\n5 4 0\n")
                .prepare(KlauseConfig.current.problemSettings()),
        )
        val source = assertNotNull(ready.attachment.weightedClauses)
        val occurrences = assertNotNull(WeightedClauseOccurrences.prepare(source, ExecutionControl.Never))
        val assignment = Assignment(4, 0)
        val scoring = WeightedClauseScoring(WeightedClauseObjective(source), occurrences, assignment)
        val move = Move.Compound(listOf(Move.BoolFlip(0), Move.BoolFlip(3), Move.BoolFlip(1), Move.BoolFlip(3)))

        assertEquals(-1.0, scoring.deltaIfApplied(assignment, move))
    }

    @Test
    fun `incremental satCount scoring should match exact evaluation across flips and compounds`() {
        val wcnf = """
            11 1 2 0
            7 -1 3 0
            3 -2 -3 0
            5 1 -3 4 0
            2 -4 0
        """.trimIndent() + "\n"
        val ready = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf(wcnf)
                .prepare(KlauseConfig.current.problemSettings()),
        )
        val source = assertNotNull(ready.attachment.weightedClauses)
        val objective = WeightedClauseObjective(source)
        val occurrences = assertNotNull(WeightedClauseOccurrences.prepare(source, ExecutionControl.Never))
        val assignment = Assignment(4, 0)
        val scoring = WeightedClauseScoring(objective, occurrences, assignment)
        scoring.prepareCost().forEach {}

        val compound = Move.Compound(listOf(Move.BoolFlip(0), Move.BoolFlip(2), Move.BoolFlip(3)))
        val flips = intArrayOf(0, 1, 2, 0, 3, 1, 2, 3)
        for (variable in flips) {
            assertEquals(objective.evaluate(assignment), scoring.evaluate(assignment))
            assertEquals(objective.evaluateExact(assignment.snapshot()), scoring.exactCost())
            for (probe in 0 until 4) {
                val predicted = scoring.deltaBoolFlip(assignment, probe) {}
                val before = objective.evaluate(assignment)
                assignment.flipBool(probe)
                val actual = objective.evaluate(assignment) - before
                assignment.flipBool(probe)
                assertEquals(actual, predicted)
            }
            val predictedCompound = scoring.deltaIfApplied(assignment, compound)
            val beforeCompound = objective.evaluate(assignment)
            assignment.flipBool(0)
            assignment.flipBool(2)
            assignment.flipBool(3)
            val actualCompound = objective.evaluate(assignment) - beforeCompound
            assignment.flipBool(3)
            assignment.flipBool(2)
            assignment.flipBool(0)
            assertEquals(actualCompound, predictedCompound)

            scoring.beforeFlip(variable)
            assignment.flipBool(variable)
        }
        assertEquals(objective.evaluate(assignment), scoring.evaluate(assignment))
    }
}
