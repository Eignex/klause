package com.eignex.klause.localsearch

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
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
}
