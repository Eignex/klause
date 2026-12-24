package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Problem

/** The solver pipeline selected once from a source [Problem]. */
enum class ProblemPipeline {
    /** Finite search and optimization route. */
    FINITE_CP,

    /** Exact linear relations without integer columns, decided under Boolean search. */
    EXACT_LRA,

    /** Open integer or mixed integer/real linear arithmetic, decided by exact LP and integer branching. */
    EXACT_LIRA,

    /** An open integer side reaches a factor no available theory decides. */
    UNSUPPORTED_OPEN,
}

internal fun ProblemPipeline.backendName(): String = when (this) {
    ProblemPipeline.EXACT_LRA -> "exact-lra"
    ProblemPipeline.EXACT_LIRA -> "exact-lira"
    ProblemPipeline.FINITE_CP, ProblemPipeline.UNSUPPORTED_OPEN -> error("not an open theory route")
}
