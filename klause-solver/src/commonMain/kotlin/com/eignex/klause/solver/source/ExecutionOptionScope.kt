package com.eignex.klause.solver.source

// The uses an option declares, which can overlap. `keys` follows option declaration order in key lists and diagnostics.
internal enum class ExecutionOptionScope {
    SOURCE_BOUNDARY,

    // maxDecisions also reaches finite backtracking. The other joint repair limits stop at the companion.
    COMPANION,
    BACKTRACK,
    PORTFOLIO,
    ARM_COUNTS,

    // Settings of the application around a solve. A library route refuses them like an unregistered key.
    CALLER,
    ;

    // Computed per read: a set kept from a read while the options still initialize would miss the later ones.
    val keys: Set<String>
        get() = ExecutionOption.entries.filter { this in it.scopes }.mapTo(linkedSetOf()) { it.id }
}
