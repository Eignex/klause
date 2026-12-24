package com.eignex.klause.cli.driver

// What each kind of run states differently from the others. A parameter defaults to what most kinds do, so an entry
// names only its own deviations.
internal enum class ResultKind(
    // When an undecided run without a recorded cause names its exhausted budget.
    val budget: BudgetFlag = BudgetFlag.DEADLINE,

    // Whether the last point is rendered before the budget is read, so a deadline that interrupts it is named.
    val readsBudgetAfterLastPoint: Boolean = false,

    // Which termination reason stands beside the verdict.
    val cause: StatedCause = StatedCause.INCOMPLETE,

    // Whether an undecided run can name a pool without a complete arm as its cause.
    val statesCompletePool: Boolean = true,

    // Whether the run sends any cause, budget or pool at all.
    val statesVerdictContext: Boolean = true,

    // Whether a run that streamed points and ended undecided without its own last point reports unknown.
    val forgetsStreamedPoints: Boolean = false,

    // Whether an unbounded or unattained objective is reported when no point was printed for it.
    val claimsWithoutPoint: Boolean = false,

    // Whether the native optimum's proved bound and unattained limit are printed.
    val statesNativeOptimum: Boolean = true,

    // Whether the route's own counters are printed before the common statistics.
    val printsCountersFirst: Boolean = false,

    // Whether the LP work spent choosing the route is part of the LP statistics.
    val countsRoutingLp: Boolean = true,

    // Whether source preparation is part of the solve time.
    val countsPreparationTime: Boolean = false,

    // Whether presolve statistics are printed.
    val statesPreparation: Boolean = true,

    // Whether a verbose run prints the presolve work it spent.
    val logsPreparationWork: Boolean = false,
) {
    OPEN_SATISFACTION(statesCompletePool = false, logsPreparationWork = true),

    OPEN_OPTIMIZATION(forgetsStreamedPoints = true, logsPreparationWork = true),

    // An open optimization that ended with a linear result.
    LINEAR_OPTIMIZATION(
        readsBudgetAfterLastPoint = true,
        cause = StatedCause.PROOF,
        forgetsStreamedPoints = true,
        claimsWithoutPoint = true,
        logsPreparationWork = true,
    ),

    TRANSCENDENTAL_OPTIMIZATION(forgetsStreamedPoints = true),

    // Polynomial or transcendental satisfaction.
    NATIVE_SATISFACTION(budget = BudgetFlag.NEVER, countsRoutingLp = false),

    QUADRATIC_OPTIMIZATION(budget = BudgetFlag.NEVER, countsRoutingLp = false),

    // Refuted while the source was prepared, before an engine ran.
    REFUTED(statesVerdictContext = false, countsPreparationTime = true),

    // Declined while the source was prepared, before an engine ran.
    DECLINED(budget = BudgetFlag.NEVER, countsRoutingLp = false),

    LINEAR_SOURCE(budget = BudgetFlag.ENGINE, statesNativeOptimum = false, printsCountersFirst = true),

    // A linear source solved over its finite lowering.
    FINITE_LINEAR_SOURCE(
        budget = BudgetFlag.ENGINE,
        cause = StatedCause.TIMEOUT,
        printsCountersFirst = true,
    ),

    // A linear source declined before it was bound to an execution.
    UNBOUND_LINEAR_SOURCE(budget = BudgetFlag.NEVER, countsRoutingLp = false, statesPreparation = false),

    FINITE(cause = StatedCause.RECORDED),
}

internal enum class BudgetFlag {
    NEVER,

    // When the engine reports a timeout.
    ENGINE,

    // When the engine reports a timeout or the invocation deadline has passed.
    DEADLINE,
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
