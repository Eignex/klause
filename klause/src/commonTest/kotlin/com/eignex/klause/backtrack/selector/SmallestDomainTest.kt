package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals

class SmallestDomainTest {

    @Test
    fun `domain selectors should compare widths beyond Int range`() {
        for (wide in listOf(IntDomain(0, 6_000_000_000L), IntDomain(Long.MIN_VALUE, Long.MAX_VALUE))) {
            val session = PropagationSession(intColumns(wide, IntDomain(0, 5_000_000_000L)))
            assertEquals(VarRef.IntVar(1), SmallestDomain.pick(session, Random(1)))
            assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
        }
    }

    @Test
    fun `smallest domain should pick the earliest open variable when every domain saturates valueCount`() {
        val problem = intColumns(
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
        )
        val session = PropagationSession(problem)

        assertEquals(VarRef.IntVar(0), SmallestDomain.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
    }

    @Test
    fun `smallest domain should branch on saturated domains instead of accepting an undecided leaf`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1)),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
        )

        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(randomSeed = 0L, variableSelector = SmallestDomain, valueSelector = IndomainMin),
        )

        val sat = assertIs<SolveResult.Sat>(result)
        assertNotEquals(sat.assignment.intValue(0), sat.assignment.intValue(1))
    }
}
