package com.eignex.klause.cli.driver

// What each kind of run states differently from the others. A parameter defaults to what most kinds do, so an entry
// names only its own deviations.
internal enum class ResultKind(
    // Which termination reason stands beside the verdict.
    val cause: StatedCause = StatedCause.INCOMPLETE,

    // Whether a run that streamed points and ended undecided without its own last point reports unknown.
    val forgetsStreamedPoints: Boolean = false,

    // Whether an unbounded or unattained objective is reported when no point was printed for it.
    val claimsWithoutPoint: Boolean = false,

    // Whether the native optimum's proved bound and unattained limit are printed.
    val statesNativeOptimum: Boolean = true,

    // Whether source preparation is part of the solve time.
    val countsPreparationTime: Boolean = false,
) {
    OPEN_SATISFACTION,

    OPEN_OPTIMIZATION(forgetsStreamedPoints = true),

    // An open optimization that ended with a linear result.
    LINEAR_OPTIMIZATION(cause = StatedCause.PROOF, forgetsStreamedPoints = true, claimsWithoutPoint = true),

    TRANSCENDENTAL_OPTIMIZATION(forgetsStreamedPoints = true),

    // Polynomial or transcendental satisfaction.
    NATIVE_SATISFACTION,

    QUADRATIC_OPTIMIZATION,

    // Refuted while the source was prepared, before an engine ran.
    REFUTED(countsPreparationTime = true),

    // Declined while the source was prepared, before an engine ran.
    DECLINED,

    LINEAR_SOURCE(statesNativeOptimum = false),

    // A linear source solved over its finite lowering.
    FINITE_LINEAR_SOURCE(cause = StatedCause.TIMEOUT),

    // A linear source declined before it was bound to an execution.
    UNBOUND_LINEAR_SOURCE,

    FINITE(cause = StatedCause.RECORDED),
}

internal enum class StatedCause {
    // Why the answer is incomplete, a timeout included.
    INCOMPLETE,

    // The reason a linear result ended with, also for a completed proof.
    PROOF,

    // A timeout, and no other recorded reason.
    TIMEOUT,

    // The recorded reason alone. A timeout without one is named as an exhausted budget.
    RECORDED,
}
