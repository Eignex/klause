package com.eignex.klause.solver.plan

import com.eignex.klause.InternalKlauseApi

/** Source operation whose installed execution surface is inspected. */
enum class ExecutionOperation {
    /** Find one source witness or decide infeasibility. */
    SATISFY,

    /** Improve a captured source objective, with separately checked terminal claims. */
    OPTIMIZE,

    /** Enumerate the source's discrete projection. */
    ENUMERATE,

    /** Count its discrete projection exactly. */
    EXACT_COUNT,

    /** Estimate its discrete projection through bounded cells. */
    APPROXIMATE_COUNT,

    /** Produce heuristic source samples. */
    SAMPLE,

    /** Sample the discrete projection through complete bounded cells. */
    UNIFORM_SAMPLE,
}

/** Requested strategy, independent of worker labels and backend names. */
enum class ExecutionStrategy {
    /** Source traversal with complete checks. */
    COMPLETE,

    /** Heuristic candidates with source completion. */
    LOCAL_SEARCH,

    /** Adaptive source neighborhoods with source completion. */
    ALNS,

    /** Compose the admitted complete and heuristic arms. */
    MIXED,
}

@InternalKlauseApi
val ExecutionStrategy.arm: Int
    get() = when (this) {
        ExecutionStrategy.COMPLETE -> 0
        ExecutionStrategy.LOCAL_SEARCH -> 1
        ExecutionStrategy.ALNS -> 2
        ExecutionStrategy.MIXED -> error("admission supplies participating arms")
    }
