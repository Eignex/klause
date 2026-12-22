package com.eignex.klause.solver.objective

import com.eignex.klause.solver.Sample
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction

/**
 * The variables a score reads, by original-problem variable id. Input arrays are copied and exported arrays
 * are independent.
 */
class ObjectiveSupport(
    bools: IntArray = emptyIntArray(),
    ints: IntArray = emptyIntArray(),
    reals: IntArray = emptyIntArray(),
) {
    internal val boolIds: IntArray = bools.copyOf()
    internal val intIds: IntArray = ints.copyOf()
    internal val realIds: IntArray = reals.copyOf()

    /** Independent copy of the Boolean variable ids. */
    val bools: IntArray get() = boolIds.copyOf()

    /** Independent copy of the integer variable ids. */
    val ints: IntArray get() = intIds.copyOf()

    /** Independent copy of the real variable ids. */
    val reals: IntArray get() = realIds.copyOf()
}

/**
 * An [Objective] whose score reads only [support]: two samples that agree on those variables score equally.
 * An objective without this capability may read every variable. [SelectiveObjective.admits] is not bound by
 * the support.
 */
interface ScopedObjective : Objective {
    /** The variables [Objective.evaluate] reads. */
    val support: ObjectiveSupport
}

/**
 * An [Objective] that scores several samples in one call. Batch scores only rank candidates: they may differ
 * from [Objective.evaluate] in their last bits with the shape of the batch, so a point chosen by them is valued again
 * with [Objective.evaluate] before it is reported or prunes anything.
 */
interface BatchObjective : Objective {
    /** Most samples one [evaluateBatch] call takes; at least 1. An engine sends the candidates it already
     *  holds, up to this many, and never waits to fill a batch. */
    val batchLimit: Int

    /** Write the score of each of [samples] to the same index of [scores]. */
    fun evaluateBatch(samples: List<Sample>, scores: DoubleArray)
}

/** The ranges complete search has left each variable, by original-problem variable id. */
interface ObjectiveBox {
    /** Value of Boolean [variable], or null while it is undecided. */
    fun boolValue(variable: Int): Boolean?

    /** Least value integer [variable] can still take. */
    fun intLowerBound(variable: Int): Long

    /** Greatest value integer [variable] can still take. */
    fun intUpperBound(variable: Int): Long

    /** Least value real [variable] can still take, or negative infinity. */
    fun realLowerBound(variable: Int): Double

    /** Greatest value real [variable] can still take, or positive infinity. */
    fun realUpperBound(variable: Int): Double
}

/**
 * An [Objective] with a proved lower bound over a box. Complete search discards a box whose bound cannot
 * improve on the incumbent, so a bound above the [Objective.evaluate] value of any point inside the box loses that
 * point and can make a reported optimum wrong.
 */
interface BoundedObjective : Objective {
    /** A value no assignment inside [box] scores below under [Objective.evaluate], or negative infinity when none is
     *  known. */
    fun lowerBound(box: ObjectiveBox): Double
}

/**
 * An [Objective] whose score has an exact value. Where the model's semantics are exact, engines compare incumbents and
 * bounds by [evaluateExact], and results carry it as
 * [com.eignex.klause.solver.result.MinimizeResult.WithSample.exactObjective] beside its nearest finite binary64 value.
 * [Objective.evaluate] then only guides the search, so it may tie or misorder points the exact score tells apart. A
 * model with a positive feasibility tolerance is searched by [Objective.evaluate] alone.
 *
 * The exact score reads only the support of a [ScopedObjective].
 */
interface ExactObjective : Objective {
    /**
     * Exact objective value of [sample]; lower is better. It must be the same for the same sample throughout one
     * solve. Null marks a point that cannot become an incumbent.
     */
    fun evaluateExact(sample: Sample): BigFraction?

    /**
     * A value no assignment inside [box] scores below under [evaluateExact], or null when none is known. Complete
     * search discards a box whose bound cannot improve on the incumbent, as with [BoundedObjective.lowerBound], which
     * bounds [Objective.evaluate] and so prunes nothing under exact scores.
     */
    fun exactLowerBound(box: ObjectiveBox): BigFraction? = null
}

/**
 * Marks an [Objective] whose methods may run on several threads at once. Without it, engines sharing the
 * objective make one call at a time, in an order set by scheduling. A score that depends on the order of its
 * first visits is then reproducible only on one lane with `reproducible = true`: an ordinary schedule ends its
 * slices by elapsed time, on one lane as well.
 */
interface ConcurrentObjective : Objective
