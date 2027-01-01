package com.eignex.klause.presolve

import com.eignex.klause.ir.Problem
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertSame

class PresolvePreparationTest {
    private val problem = Problem(0, 0, emptyArray(), emptyList())

    // Observes encoding [problem] in the source lane under [containing].
    private fun <T> PresolveBudget.encodeSource(containing: ExecutionControl, action: (ExecutionControl) -> T): T =
        observePreparation(
            PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.SOURCE, problem, containing,
        ) { token, _ -> action(token) }

    @Test
    fun `a required operation token should restore its containing meter after preparation`() {
        val budget = PresolveBudget(0L)
        val meter = WorkMeter { }
        val containing = ExecutionControl(accounting = meter)

        val token = budget.encodeSource(containing) { it }

        assertSame(meter, token.accounting)
    }
}
