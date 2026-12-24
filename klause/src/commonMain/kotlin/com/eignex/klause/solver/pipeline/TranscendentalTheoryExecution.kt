package com.eignex.klause.solver.pipeline

/** Source-preserving verdict and native arithmetic resource accounting. */
data class TranscendentalTheoryExecution(
    /** Common exact SAT, justified UNSAT or incomplete UNKNOWN result. */
    val result: OpenTheoryResult,
    /** Cumulative native arithmetic steps, separate from strategy decisions and moves. */
    val workSpent: Long,
    /** A required arithmetic representation exceeded its configured capacity. */
    val representationDeclined: Boolean,
)
