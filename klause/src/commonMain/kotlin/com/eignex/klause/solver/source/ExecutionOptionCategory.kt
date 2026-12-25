package com.eignex.klause.solver.source

/** The group an [ExecutionOption] is listed under in help, in listing order. */
enum class ExecutionOptionCategory(
    /** Name a caller selects the group by. */
    val id: String,
    /** Title printed above the group. */
    val heading: String,
) {
    /** Seeds, shared allowances and run modes. */
    GENERAL("general", "General & allowances"),

    /** Source and finite presolve. */
    PRESOLVE("presolve", "Presolve"),

    /** Arm pools and their scheduling. */
    PORTFOLIO("portfolio", "Portfolio & parallelism"),

    /** Conflict-driven search. */
    BACKTRACK("backtrack", "Backtrack / CP-SAT"),

    /** Linear relaxations of finite and open sources. */
    LP("lp", "LP relaxation & source LP"),

    /** Local search and neighborhood search. */
    LOCAL_SEARCH("local-search", "Local search & ALNS"),

    /** Theories over open and nonlinear sources. */
    ARITHMETIC("arithmetic", "Open & nonlinear arithmetic"),
}
