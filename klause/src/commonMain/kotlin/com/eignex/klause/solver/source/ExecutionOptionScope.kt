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

    // Settings of the application around a solve. A library route refuses them like an unregistered key.
    CALLER,
    ;

    // Computed per read: a set kept from a read while the options still initialize would miss the later ones.
    val keys: Set<String>
        get() = ExecutionOption.entries.filter { this in it.scopes }.mapTo(linkedSetOf()) { it.id }
}
