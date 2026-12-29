package com.eignex.klause.solver.source

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/** A search a source brings itself, which decides the unlowered source beside the engines of its route. */
internal interface SourceSolveArm {
    /** Id for progress and telemetry. */
    val label: String

    /** What this search spent on the source before its portfolio was built, or null when it starts there. */
    val advance: SearchAdvance? get() = null

    /**
     * Opens one private search within [params], doing no work before its first slice. A satisfiable verdict carries a
     * sample [completion] returned and a refutation covers the whole source; anything less is reported as unknown.
     * The search owns [completion] and closes it.
     */
    fun open(params: TheoryParams, completion: SourcePointCompletion): ResumableSolve

    /**
     * Whether the unlowered source asks for the least value of this objective, or for the greatest one when [maximize]
     * is set. The value it gives a solution is then exactly the one the objective gives its assignment. False for a
     * search of a block.
     */
    fun asksFor(affine: LinearObjective?, quadratic: QuadraticObjectiveSpec?, maximize: Boolean): Boolean

    /**
     * Opens one private search for the best solution within [params], doing no work before its first slice. The search
     * must ask for the objective [pool] prices. Every incumbent is a sample [completion] returned, and an optimum or
     * an infeasible source is claimed for the whole source. Exhaustion without a sample says that nothing is cheaper
     * than the best assignment of [pool]. The search owns [completion] and closes it.
     */
    fun minimize(params: TheoryParams, completion: SourcePointCompletion, pool: SourcePool): SourceMinimization

    /**
     * The searches of [blocks], which share no column, in their order. Together with columns that need no search they
     * compose the source. A point of such a search numbers the columns by their place in the block. Its refutation
     * covers the source as a whole, which is what one refuted block refutes. Null where this search has nothing to say
     * about a block, or when [stop] ends the division, which is done once for all blocks.
     */
    fun restrictedTo(blocks: List<SourceColumns>, stop: ExecutionControl): List<SourceSolveArm?>
}

/** A search for the best solution of a source. */
internal interface SourceMinimization : ResumableSearch {
    /** Once done, the cost that solutions of the source approach without end and none reaches, or null. */
    val provedLimit: BigFraction?
}

/** The portfolio a [SourceMinimization] runs in. A cost is a value of the source objective, negated to maximize it. */
internal class SourcePool(
    /** The best assignment so far, or null before the first one. */
    val standing: () -> Sample?,
    /** Exact cost of an assignment, or null when it has no rational one. */
    val costOf: (Sample) -> BigFraction?,
    /** The objective value the portfolio reports for an assignment, which presolve may have moved or scaled. */
    val reportedValueOf: (Sample) -> Double,
)

/** Some columns of a source, by id. */
internal class SourceColumns(val bools: IntArray, val ints: IntArray, val reals: IntArray)

/** The values a search found for some source columns, by column id. */
internal class SourcePoint(
    val bools: Map<Int, Boolean>,
    val ints: Map<Int, BigInt>,
    val reals: Map<Int, BigFraction>,
)

/** Extends a partial point to a checked assignment of the problem its search runs beside. */
internal interface SourcePointCompletion : AutoCloseable {
    /** Work spent on all points so far. */
    val work: Long

    /** Keeps the values of [point] its problem admits and searches the other columns until [stop] fires. */
    fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion
}

/** What came of extending a point. */
internal sealed interface SourceCompletion {
    /** A checked assignment of every column of that problem. */
    class Completed(val sample: Sample) : SourceCompletion

    /** The stop fired first. Asking again continues with what this attempt learned. */
    data object Stopped : SourceCompletion

    /** No assignment was found, and asking again would not find one. */
    data object Withheld : SourceCompletion
}
