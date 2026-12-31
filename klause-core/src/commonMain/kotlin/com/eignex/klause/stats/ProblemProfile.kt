package com.eignex.klause.stats

/** What kind of model a solve faces, the one classification every engine choice and portfolio pool reads. */
enum class ProblemClass {
    /** Boolean columns under clauses only. */
    Sat,

    /** Boolean columns only, under constraints other than clauses: pseudo-Boolean and cardinality rows. */
    PseudoBoolean,

    /** Finite integer columns, possibly with Boolean ones, and no continuous columns. */
    FiniteCp,

    /** Finite integer or Boolean columns together with continuous ones. */
    MixedInteger,

    /** Continuous columns only. */
    Continuous,

    /** An integer column with an unstated side: the open route's model. */
    Open,
}

/**
 * The classification of one model: its [problemClass], whether it [optimizing], and two traits that cut across the
 * classes. [wide] marks values or row constants past the 32-bit range, where some engines change arithmetic or
 * search windows; [scheduling] marks resource or placement constraints.
 *
 * Computed by `problemProfileOf` on whichever model is at hand: the source model when a route is chosen, the
 * presolved one when a portfolio is built, since presolve can change a model's shape.
 */
data class ProblemProfile(
    /** The model's class. */
    val problemClass: ProblemClass,
    /** Whether the model has an objective. */
    val optimizing: Boolean,
    /** Whether an integer column lacks a side, or a bound or row constant leaves the 32-bit range. */
    val wide: Boolean,
    /** Whether a cumulative or placement constraint is present. */
    val scheduling: Boolean,
) {
    /** Whether the model has continuous columns. */
    val realColumns: Boolean
        get() = problemClass == ProblemClass.MixedInteger || problemClass == ProblemClass.Continuous
}
