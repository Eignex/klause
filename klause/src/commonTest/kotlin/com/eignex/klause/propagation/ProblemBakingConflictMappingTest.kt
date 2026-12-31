package com.eignex.klause.propagation

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.source.DeferredSourceOutcome
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class ProblemBakingConflictMappingTest {
    private val settings = KlauseConfig.current.problemSettings()

    private fun prepareDimacs(text: String): Problem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(Dimacs.parse(text).prepare(settings))
        return assertIs<Problem>(ready.attachment.originalSource)
    }

    private fun prepareWcnf(text: String): Problem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(Dimacs.parseWcnf(text).prepare(settings))
        return requireNotNull(ready.attachment.weightedClauses).problem
    }

    private fun prepareOpb(text: String): Problem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(Opb.parse(text).prepare(settings))
        return assertIs<Problem>(ready.attachment.originalSource)
    }

    @Test
    fun `conflicts should report source ids across unused Boolean variables`() {
        val problems = listOf(
            prepareDimacs("p cnf 4 1\n3 4 0") to mapOf(2 to false, 3 to false),
            prepareWcnf("p wcnf 4 2 10\n10 3 4 0\n1 -3 0") to mapOf(0 to true, 2 to false, 3 to false),
            prepareOpb("* #variable= 4 #constraint= 1\n+1 x3 +1 x4 >= 1 ;") to
                mapOf(1 to false, 2 to false, 3 to false),
        )

        for ((problem, pins) in problems) {
            val result = problem.propagate(Assumptions(bools = pins))
            val unsat = assertIs<PropagationResult.Unsat>(result)
            assertEquals(setOf(2, 3), unsat.conflictBools.toSet(), pins.toString())
        }
    }

    @Test
    fun `propagating a baked source with unused variables should remap seeded conflicts to source ids`() {
        val baked = prepareDimacs(
            """
            p cnf 4 1
            3 0
            """.trimIndent(),
        ).bake()

        val result = baked.propagate(Assumptions(bools = mapOf(2 to false)))

        val unsat = assertIs<PropagationResult.Unsat>(result)
        assertEquals(setOf(2), unsat.conflictBools.toSet())
    }
}
