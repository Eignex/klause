package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError
import com.eignex.klause.config.propertyKnob
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.util.process.processProperty

// CLI-only `klause.*` env/property knobs that set defaults a flag then overrides. Each key derives from its
// property name via `propertyKnob`; read it with `processProperty`.
internal object CliKnobs {
    val engine by propertyKnob()

    val portfolioArms by propertyKnob()

    val lp by propertyKnob()

    val debug by propertyKnob()

    // Applied as an elapsed ceiling and converted to work at PRESOLVE_WORK_PER_MS; zero or negative disables
    // both caps.
    val presolveBudgetMs by propertyKnob()

    // Overridden by an explicit presolveBudgetMs.
    val presolveBudgetFraction by propertyKnob()
}

// `KLAUSE_ENGINE` lets a packaged image ship a different default; `-e` and `-f` override it.
internal fun defaultEngine(): FiniteEngine = processProperty(CliKnobs.engine)
    ?.let { parseEngine(it) ?: usageError("unknown KLAUSE_ENGINE `$it`; expected ${engineIds()}") }
    ?: FiniteEngine.DEFAULT

internal fun parseEngine(token: String): FiniteEngine? = when (token.trim().lowercase()) {
    "fixed" -> FiniteEngine.FIXED
    "backtrack", "bt", "cp" -> FiniteEngine.BACKTRACK
    "localsearch", "ls", "local-search" -> FiniteEngine.LOCAL_SEARCH
    "mixed", "portfolio", "pf" -> FiniteEngine.MIXED
    "alns", "lns", "hybrid-lns" -> FiniteEngine.ALNS
    else -> null
}

internal fun engineIds(): String = FiniteEngine.entries.joinToString(" | ") { it.id }

// `KLAUSE_LP` lets a packaged image ship a different LP default; null keeps the per-engine default.
internal fun defaultLp(): String? = processProperty(CliKnobs.lp)

// The floor lets a short run still buy a pass worth entering; the ceiling keeps that floor from taking
// the whole run.
internal fun derivedPresolveBudgetMs(timeLimitMs: Long?, fraction: Double): Long {
    if (timeLimitMs == null) return DEFAULT_PRESOLVE_BUDGET_MS
    val share = (timeLimitMs * fraction).toLong()
    val ceiling = (timeLimitMs * MAX_PRESOLVE_BUDGET_SHARE).toLong()
    return minOf(share.coerceAtLeast(MIN_PRESOLVE_BUDGET_MS), ceiling)
}
