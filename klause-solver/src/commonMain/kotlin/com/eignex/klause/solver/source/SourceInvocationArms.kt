package com.eignex.klause.solver.source
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceSolveArm

// The searches the source brings to this operation. One that looks for the best solution knows only the objective of
// its own source, so an optimization of any other objective goes without it.
internal val PreparedSourceInvocation.solveArms: List<SourceSolveArm>
    get() = when {
        operation != ExecutionOperation.OPTIMIZE -> source.solveArms
        linearSource != null || factorQuadratic != null || request.callerObjective != null -> emptyList()
        else -> source.solveArms.filter {
            it.asksFor(sourceObjective, sourceQuadraticObjective, maximizeSourceObjective)
        }
    }
