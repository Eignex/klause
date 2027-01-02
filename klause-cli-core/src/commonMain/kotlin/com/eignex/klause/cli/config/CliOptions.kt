package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SemanticOverrides

@InternalKlauseApi
data class MiniZincOptions(
    val oznPath: String? = null,
    val outputObjective: Boolean = false,
    val completeAssignment: Boolean = false,
) {
    val hasAny: Boolean get() = oznPath != null || outputObjective || completeAssignment
}

// Immutable CLI-level options parsed from command-line arguments.
// Per-run live state (deadlines, budgets, cancellation tokens, diagnostics) lives in `RunContext`.
@InternalKlauseApi
data class CliOptions(
    val inputPath: String? = null,
    val formatOverride: String? = null,
    val outputFormat: OutputFormat = OutputFormat.AUTO,
    val engine: String? = null,
    val freeSearch: Boolean = false,
    val timeLimitMs: Long? = null,
    val randomSeed: Long? = null,
    val parallel: Int? = null,
    val allSolutions: Boolean = false,
    val solutionCap: Long? = null,
    val nodeLimit: Long? = null,
    val exact: Boolean = false,
    val numerical: Boolean = false,
    val reproducible: Boolean = false,
    val verbose: Boolean = false,
    val statistics: Boolean = false,
    val debug: Boolean = false,
    val presolve: String? = null,
    val lp: String? = null,
    val engineParams: List<String> = emptyList(),
    val tuningOverrides: List<String> = emptyList(),
    val semanticOverrides: SemanticOverrides = SemanticOverrides(),
    val sourceOptions: SourceOptions = SourceOptions(),
    val miniZinc: MiniZincOptions = MiniZincOptions(),
) {
    val enumerate: Boolean get() = allSolutions || (solutionCap ?: 1L) > 1L
}
