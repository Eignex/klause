package com.eignex.klause.solver.execution

import com.eignex.klause.result.SolveResult

// The result with the source witness that completed its sample, or unchanged when the sample is the witness itself.
internal fun SolveResult.withSourceWitness(): SolveResult {
    val witness = (this as? SolveResult.Sat)?.assignment?.completedSourceWitness ?: return this
    return copy(assignment = witness)
}
