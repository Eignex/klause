package com.eignex.klause.solver.source

// The uses an option declares, which can overlap. `keys` follows option declaration order in key lists and diagnostics.
internal enum class ExecutionOptionScope {
    PRESOLVE,
    SOURCE_BOUNDARY,
    SOURCE_LP,
    SOURCE_CUTS,

    // maxDecisions also reaches finite backtracking, so only these limits stop at the companion boundary.
    COMPANION_STRATEGY,
    OPEN_STRATEGY,
    OPEN_LINEAR,

    // Polynomial, nonlinear integer and function routes share these limits with family-specific defaults.
    POLYNOMIAL,
    NONLINEAR_INTEGER,
    BACKTRACK,
    BACKTRACK_SELECTORS,
    BACKTRACK_POOL,
    LOCAL_SEARCH,
    PORTFOLIO,
    ARM_COUNTS,
    PORTFOLIO_PROOF,
    ;

    // Computed on first use, because the options name their scopes while they initialize.
    val keys: Set<String> by lazy {
        ExecutionOption.entries.filter { this in it.scopes }.mapTo(linkedSetOf()) { it.id }
    }
}
