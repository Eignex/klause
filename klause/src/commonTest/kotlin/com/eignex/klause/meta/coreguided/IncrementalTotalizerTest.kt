package com.eignex.klause.meta.coreguided

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IncrementalTotalizerTest {
    @Test
    fun `incremental totalizer accepts below bound and rejects at or above bound across lazy extensions`() {
        val inputs = IntArray(4) { Lit.make(it, true) }
        var nextBool = 4
        val clauses = ArrayList<Factor>()
        val totalizer = IncrementalTotalizer(
            inputs,
            allocateBool = { nextBool++ },
            addClause = { clauses.add(Clause(it)) },
        )
        val cases = listOf(
            2 to listOf(
                booleanArrayOf(true, false, false, false) to true,
                booleanArrayOf(true, false, true, false) to false,
                booleanArrayOf(true, true, true, false) to false,
            ),
            3 to listOf(
                booleanArrayOf(true, false, true, false) to true,
                booleanArrayOf(true, true, false, true) to false,
                booleanArrayOf(true, true, true, true) to false,
            ),
            4 to listOf(
                booleanArrayOf(true, true, true, false) to true,
                booleanArrayOf(true, true, true, true) to false,
            ),
        )
        var previousClauseCount = 0
        for ((bound, assignments) in cases) {
            var out = Lit.NONE
            val iter = sequence { out = with(totalizer) { extendTo(bound) } }.iterator()
            while (iter.hasNext()) iter.next()
            assertTrue(clauses.size > previousClauseCount)
            previousClauseCount = clauses.size
            assertTrue(clauses.all { it is Clause })

            val problem = Problem(nextBool, 0, emptyArray(), clauses.toTypedArray()).bake()
            val session = PropagationSession(problem, nativeSat = true)
            for ((values, expectedFeasible) in assignments) {
                val bools = HashMap<Int, Boolean>(5)
                for (i in values.indices) bools[i] = values[i]
                bools[Lit.variable(out)] = false
                val result = session.seed(Assumptions(bools = bools))
                if (expectedFeasible) {
                    assertIs<PropagationResult.Implied>(result, "bound=$bound values=${values.toList()}")
                } else {
                    assertIs<PropagationResult.Unsat>(result, "bound=$bound values=${values.toList()}")
                }
            }
            session.releaseRetainedState()
        }
        assertEquals(4, totalizer.size)
    }
}
