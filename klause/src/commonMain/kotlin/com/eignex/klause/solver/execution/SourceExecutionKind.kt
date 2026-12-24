package com.eignex.klause.solver.execution

import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.solver.source.NativeSourceExecution
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute

/** Installed execution family, after source routing and operation admission. */
enum class SourceExecutionKind {
    /** Finite execution with its retained source shape. */
    FINITE,

    /** Complete linear arithmetic with the requested complete or heuristic strategy. */
    LINEAR,

    /** Finite composition with polynomial completion. */
    POLYNOMIAL,

    /** Source-checked witness search without an available complete arithmetic route. */
    HEURISTIC,

    /** Source deductions already established infeasibility. */
    REFUTED,

    /** Exact integer polynomial search with original open coordinates. */
    NONLINEAR_INTEGER,

    /** Exact real functions with their native source and resource diagnostics. */
    FUNCTIONS,
}

/** Execution family of the selected route, read without allocating a worker or changing the source plan. */
val PreparedSourceInvocation.executionKind: SourceExecutionKind
    get() = when (val selected = engineRoute) {
        is SourceProblemRoute.NativeFormula -> when (selected.execution) {
            is NativeSourceExecution.IntegerPolynomial -> SourceExecutionKind.NONLINEAR_INTEGER

            is NativeSourceExecution.Functions -> SourceExecutionKind.FUNCTIONS

            is NativeSourceExecution.Polynomial -> SourceExecutionKind.POLYNOMIAL

            null -> when (source.formula) {
                is AttachedSourceFormula.Linear -> SourceExecutionKind.LINEAR
                is AttachedSourceFormula.IntegerPolynomial -> SourceExecutionKind.NONLINEAR_INTEGER
                is AttachedSourceFormula.Functions -> SourceExecutionKind.FUNCTIONS
                is AttachedSourceFormula.Polynomial, null -> SourceExecutionKind.POLYNOMIAL
            }
        }

        is SourceProblemRoute.Finite -> SourceExecutionKind.FINITE

        is SourceProblemRoute.PolynomialTheory -> SourceExecutionKind.POLYNOMIAL

        is SourceProblemRoute.OpenTheory -> if (arithmetic == SourceArithmetic.NUMERICAL ||
            selected.request.objective == null || selected.request.canMinimize
        ) {
            SourceExecutionKind.LINEAR
        } else {
            SourceExecutionKind.HEURISTIC
        }

        is SourceProblemRoute.UnsupportedOpen -> SourceExecutionKind.HEURISTIC

        SourceProblemRoute.Refuted -> SourceExecutionKind.REFUTED
    }
