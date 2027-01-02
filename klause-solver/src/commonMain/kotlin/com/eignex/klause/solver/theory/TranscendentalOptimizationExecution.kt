package com.eignex.klause.solver.theory
import com.eignex.klause.solver.open.OpenTheoryExecution

// Source optimization result and cumulative native arithmetic diagnostics for real function constraints.
internal data class TranscendentalOptimizationExecution(
    // Checked incumbent or source-wide proof, in the common open optimization format.
    val result: OpenTheoryExecution.Optimize,
    // Total native work across the feasibility query and all strict improvement queries.
    val workSpent: Long,
    // A required arithmetic representation exceeded its configured capacity.
    val representationDeclined: Boolean,
)
