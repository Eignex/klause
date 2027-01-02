package com.eignex.klause.solver.theory
import com.eignex.klause.solver.open.OpenTheoryResult

// Source-preserving verdict and native arithmetic resource accounting.
internal data class TranscendentalTheoryExecution(
    // Common exact SAT, justified UNSAT or incomplete UNKNOWN result.
    val result: OpenTheoryResult,
    // Cumulative native arithmetic steps, separate from strategy decisions and moves.
    val workSpent: Long,
    // A required arithmetic representation exceeded its configured capacity.
    val representationDeclined: Boolean,
)
