package com.eignex.klause.localsearch

import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.StringCharSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class WeightedClauseScoringTest {
    @Test
    fun `a compound move should price overlapping clauses once with flip parity`() {
        val source = Dimacs.parseWcnfSource(StringCharSource("11 1 2 0\n7 -1 3 0\n3 -2 0\n5 4 0\n"))
        val occurrences = assertNotNull(WeightedClauseOccurrences.prepare(source, ExecutionControl.Never))
        val assignment = Assignment(4, 0)
        val scoring = WeightedClauseScoring(WeightedClauseObjective(source), occurrences, assignment)
        val move = Move.Compound(listOf(Move.BoolFlip(0), Move.BoolFlip(3), Move.BoolFlip(1), Move.BoolFlip(3)))

        assertEquals(-1.0, scoring.deltaIfApplied(assignment, move))
    }
}
