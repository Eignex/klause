package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.solver.incumbent.Verification

@InternalKlauseApi
fun interface PortfolioTerminalCheck {
    fun check(worker: PortfolioWorker, search: ResumableSearch?): PortfolioTerminalPublication?
}

@InternalKlauseApi
class PortfolioTerminalPublication(
    val verification: Verification<Unit, Unit>,
    val accepted: () -> Unit,
)
