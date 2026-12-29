package com.eignex.klause.solver.plan

/**
 * A finite-domain solve route selected by the orchestration layer.
 *
 * Frontends translate their input into one of these routes; they do not select concrete solver
 * implementations themselves.
 */
enum class FiniteEngine(
    /** Stable route id for configuration and frontend presentation. */
    val id: String,
    /** Stable short id, the engine label in benchmark records. */
    val shortId: String = id,
    aliases: List<String> = emptyList(),
    /** Whether solution-set-altering presolve passes should be omitted for this route. */
    val pureLocalSearch: Boolean = false,
) {
    /** A single backtrack solver following the model's search annotation. */
    FIXED("fixed"),

    /** A portfolio containing only complete backtrack solvers. */
    BACKTRACK("backtrack", shortId = "cp", aliases = listOf("bt")),

    /** A portfolio containing only local-search solvers. */
    LOCAL_SEARCH(
        "localsearch",
        shortId = "ls",
        aliases = listOf("local-search"),
        pureLocalSearch = true,
    ),

    /** A portfolio combining backtrack and local-search solvers. */
    MIXED("mixed", aliases = listOf("portfolio", "pf")),

    /**
     * A hybrid adaptive large-neighbourhood portfolio with CP repair (Ropke and Pisinger, Transportation
     * Science 40(4), 2006, https://doi.org/10.1287/trsc.1050.0135).
     */
    ALNS("alns", aliases = listOf("lns", "hybrid-lns")),
    ;

    /** Every name that selects this route, in lowercase: [id], [shortId] and its aliases. */
    val acceptedNames: Set<String> = setOf(id, shortId) + aliases

    // Whether the route searches for witnesses without a complete arm that could justify a refutation or bound.
    internal val isWitnessOnly: Boolean get() = this == LOCAL_SEARCH || this == ALNS

    // Whether the route runs a local-search or neighborhood arm, alone or beside a complete one.
    internal val usesLocalSearch: Boolean get() = isWitnessOnly || this == MIXED

    /** Defaults and name lookup shared by finite-engine route consumers. */
    companion object {
        /** The route used when a frontend provides no explicit choice. */
        val DEFAULT = MIXED

        /** The route that accepts [name] in any letter case, or null when none does. */
        fun of(name: String): FiniteEngine? {
            val key = name.lowercase()
            return entries.firstOrNull { key in it.acceptedNames }
        }
    }
}
