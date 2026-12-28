package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class ValueSelectorTest {

    private val rng = Random(0)

    @Test
    fun `indomain min should yield the first value of a wide integer domain without spanning`() {
        val problem = intColumns(IntDomain(0L, Int.MAX_VALUE.toLong()))

        val first = BacktrackSolver(problem.bake())
            .enumerate(BacktrackParams(valueSelector = IndomainMin, randomSeed = 0L))
            .first()

        assertEquals(0L, first.intValue(0))
    }

    @Test
    fun `indomain max should skip wide gaps between distant values`() {
        val domain = intDomainFromSurvivors(longArrayOf(0L, 1_000_000_000_000L))
        val session = PropagationSession(intColumns(domain))

        val values = IndomainMax.values(session, VarRef.IntVar(0), rng).toList()

        assertEquals(listOf(1_000_000_000_000L, 0L), values)
    }

    @Test
    fun `indomain best should start at the cheap end of a domain too wide to list`() {
        val session = PropagationSession(intColumns(IntDomain(0L, 1_000_000_000_000L)))

        val firsts = listOf(1L, -1L).map { cost ->
            IndomainBest(LinearObjective(intCoefficients = longArrayOf(cost)))
                .values(session, VarRef.IntVar(0), rng).first()
        }

        assertEquals(listOf(0L, 1_000_000_000_000L), firsts)
    }

    @Test
    fun `indomain middle should skip huge gaps between distant domain values`() {
        val wide = intDomainFromSurvivors(longArrayOf(0L, 1_000_000_000_000L))
        val wideSession = PropagationSession(intColumns(wide))
        val skewed = intDomainFromSurvivors(longArrayOf(0L, 2L, 7L, 10L))
        val extreme = intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, Long.MAX_VALUE))

        assertEquals(
            listOf(1_000_000_000_000L, 0L),
            IndomainMiddle.values(wideSession, VarRef.IntVar(0), rng).toList(),
        )
        assertEquals(listOf(7L, 2L, 10L, 0L), centeredDomainValues(skewed, 5L).toList())
        assertEquals(
            listOf(Long.MIN_VALUE, Long.MAX_VALUE),
            centeredDomainValues(extreme, boundsMidpoint(extreme)).toList(),
        )
    }
}
