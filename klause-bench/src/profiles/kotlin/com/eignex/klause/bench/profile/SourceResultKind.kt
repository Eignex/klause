package com.eignex.klause.bench.profile

import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution

// The kind of payload a source execution ended with, under the names that capture records store.
internal fun SourceExecutionResult.recordedKind(): String = when (val payload = evidence) {
    is NativeEvidence.Preparation -> "Prepared"
    is NativeEvidence.Finite -> "Finite"
    is NativeEvidence.Quadratic -> "Quadratic"
    is NativeEvidence.Open -> when (work) {
        null -> "Linear"
        is RouteWork.Polynomial -> "Polynomial"
        is RouteWork.Transcendental ->
            if (payload.execution is OpenTheoryExecution.Optimize) "TranscendentalOptimization" else "Transcendental"
    }
    // Without an engine, only a decline records a reason.
    null -> if (reason == null) "Refuted" else "Declined"
}
