package com.eignex.klause.stats

/** The accepted source progress a portfolio is pursuing or has closed. */
enum class PortfolioPhase {
    /** Search before the first accepted source witness. */
    FEASIBILITY,

    /** Search with an accepted source incumbent. */
    IMPROVEMENT,

    /** An accepted terminal source claim; native authority is not independent checking. */
    PROOF_CLOSURE,
}
