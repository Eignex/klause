package com.eignex.klause.solver.source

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

    /** Native session search over the unlowered source. */
    SESSION,
}

/** Execution family of the selected route, read without allocating a worker or changing the source plan. */
val PreparedSourceInvocation.executionKind: SourceExecutionKind
    get() = when (val selected = route) {
        is SourceProblemRoute.Polynomial -> SourceExecutionKind.POLYNOMIAL

        is SourceProblemRoute.IntegerPolynomial -> SourceExecutionKind.NONLINEAR_INTEGER

        is SourceProblemRoute.Functions -> SourceExecutionKind.FUNCTIONS

        is SourceProblemRoute.NativeSession -> SourceExecutionKind.SESSION

        is SourceProblemRoute.Declined -> selected.kind

        is SourceProblemRoute.Finite -> SourceExecutionKind.FINITE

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
