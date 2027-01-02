package com.eignex.klause.solver.execution

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.IndependentCoordinates
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.extractGroupLayout
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.selectedFactorProjections
import com.eignex.klause.solver.source.ColumnBlocks
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntDisjointSet

// Where a problem derived from a source holds each source column, or a negative id for a column it lacks.
internal class SourcePlaces(val bools: IntArray, val ints: IntArray, val reals: IntArray)

// [arm] beside a problem whose preparation may have settled, merged or dropped columns of the source. A point of the
// arm reaches the completion in the columns of that problem. The arm decides the source or a relaxation of it, so its
// refutation refutes the source whichever derived problem it runs beside.
internal class DerivedSourceArm(
    private val arm: SourceSolveArm,
    // The conjuncts to divide the arm along, or null to give every block the whole arm.
    private val source: Problem?,
    placesOf: () -> SourcePlaces?,
) : SourceSolveArm {
    // Null when preparation does not tell what became of the columns, which leaves the arm its refutations.
    private val places: SourcePlaces? by lazy(placesOf)

    override val label: String get() = arm.label
    override val advance: SearchAdvance? get() = arm.advance
    override val continuedShare: Boolean get() = arm.continuedShare

    override fun open(params: TheoryParams, completion: SourcePointCompletion): ResumableSolve =
        arm.open(params, PlacedCompletion(completion))

    override fun asksFor(affine: LinearObjective?, quadratic: QuadraticObjectiveSpec?, maximize: Boolean): Boolean =
        arm.asksFor(affine, quadratic, maximize)

    override fun minimize(
        params: TheoryParams,
        completion: SourcePointCompletion,
        pool: SourcePool,
    ): SourceMinimization = arm.minimize(params, PlacedCompletion(completion), pool)

    // The source is divided along its own components, for presolve can settle or eliminate a column that ties the
    // conjuncts of a block together, and a search without that column would find models the block refutes. Components
    // that meet in one block stay together, and a component presolve took apart serves each of its blocks.
    override fun restrictedTo(blocks: List<SourceColumns>, stop: ExecutionControl): List<SourceSolveArm?> {
        val held = places ?: return blocks.map { this }
        val placed = PlacedBlocks(held, blocks)
        val parts = partsOf(placed, stop)
            ?: return blocks.indices.map { block -> DerivedSourceArm(arm, null) { placed.within(block, null) } }
        val served = parts.filterNotNull().distinct()
        val arms = arm.restrictedTo(served, stop)
        val order = served.withIndex().associate { (index, part) -> part to index }
        return parts.mapIndexed { block, part ->
            part?.let { arms[order.getValue(it)] }
                ?.let { restricted -> DerivedSourceArm(restricted, null) { placed.within(block, part) } }
        }
    }

    // The part of the source behind each block, or null when the source does not divide.
    private fun partsOf(placed: PlacedBlocks, stop: ExecutionControl): List<SourceColumns?>? {
        if (source == null || placed.count < 2) return null
        val layout = source.selectedFactorProjections().independentLayout(stop)
        val groups = layout.selection.extractGroupLayout(layout.groups, stop)?.groups ?: return null
        if (groups.size < 2) return null
        val sets = IntDisjointSet(groups.size)
        val met = IntArray(placed.count) { -1 }
        for ((index, group) in groups.withIndex()) {
            placed.forEachBlockOf(group) { block ->
                if (met[block] < 0) met[block] = index else sets.union(index, met[block])
            }
        }
        val members = groups.indices.groupBy { sets.find(it) }
        val parts = HashMap<Int, SourceColumns>()
        return met.map { group ->
            if (group < 0) return@map null
            val root = sets.find(group)
            parts.getOrPut(root) { columnsOf(members.getValue(root).map { groups[it] }) }
        }
    }

    private inner class PlacedCompletion(private val completion: SourcePointCompletion) :
        SourcePointCompletion by completion {
        private var asked: SourcePoint? = null
        private var placed: SourcePoint? = null

        // A completion goes on with a stopped search only when it is asked about the same point object again.
        override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion {
            val held = places ?: return SourceCompletion.Withheld
            val mapped = placed?.takeIf { asked === point } ?: SourcePoint(
                point.bools.placedIn(held.bools), point.ints.placedIn(held.ints), point.reals.placedIn(held.reals),
            )
            asked = point
            placed = mapped
            return completion.complete(mapped, stop)
        }
    }
}

// The blocks of a derived problem, read from the columns of its source.
private class PlacedBlocks(private val held: SourcePlaces, blocks: List<SourceColumns>) {
    val count = blocks.size
    private val bools = ColumnBlocks(widthOf(held.bools), blocks.map { it.bools })
    private val ints = ColumnBlocks(widthOf(held.ints), blocks.map { it.ints })
    private val reals = ColumnBlocks(widthOf(held.reals), blocks.map { it.reals })

    fun forEachBlockOf(columns: IndependentCoordinates, visit: (Int) -> Unit) {
        fun meet(ids: IntArray, places: IntArray, blocks: ColumnBlocks) {
            for (id in ids) {
                val block = if (places[id] < 0) ColumnBlocks.NO_BLOCK else blocks.owners[places[id]]
                if (block >= 0) visit(block)
            }
        }
        meet(columns.bools, held.bools, bools)
        meet(columns.ints, held.ints, ints)
        meet(columns.reals, held.reals, reals)
    }

    // The places in [block] of the source columns of [part], or of every source column.
    fun within(block: Int, part: SourceColumns?): SourcePlaces {
        fun places(ids: IntArray?, columns: IntArray, blocks: ColumnBlocks): IntArray =
            IntArray(ids?.size ?: columns.size) {
                val column = columns[if (ids == null) it else ids[it]]
                if (column >= 0 && blocks.owners[column] == block) blocks.places[column] else -1
            }
        return SourcePlaces(places(part?.bools, held.bools, bools), places(part?.ints, held.ints, ints),
            places(part?.reals, held.reals, reals))
    }
}

private fun widthOf(places: IntArray): Int = (places.maxOrNull() ?: -1) + 1

private fun columnsOf(groups: List<IndependentCoordinates>): SourceColumns {
    fun joined(ids: (IndependentCoordinates) -> IntArray): IntArray = groups.flatMap { ids(it).asList() }.toIntArray()
    return SourceColumns(joined { it.bools }, joined { it.ints }, joined { it.reals })
}

private fun <T> Map<Int, T>.placedIn(places: IntArray): Map<Int, T> {
    val placed = HashMap<Int, T>(size)
    for ((column, value) in this) if (places[column] >= 0) placed[places[column]] = value
    return placed
}

// Where the target of this renumbering holds the columns of [source].
internal fun VarRemap.placesOf(source: Problem): SourcePlaces = SourcePlaces(
    IntArray(source.numBoolVars) { bool(it) },
    IntArray(source.numIntVars) { int(it) },
    IntArray(source.numRealVars) { real(it) },
)

// The arms of each of [blocks], which share no column and compose the problem [this] runs beside.
internal fun List<SourceSolveArm>.restrictedTo(
    blocks: List<IndependentSourceProjection>,
    stop: ExecutionControl,
): List<List<SourceSolveArm>> {
    if (isEmpty()) return blocks.map { emptyList<SourceSolveArm>() }
    val columns = blocks.map { SourceColumns(it.bools, it.ints, it.reals) }
    val restricted = map { it.restrictedTo(columns, stop) }
    return blocks.indices.map { block -> restricted.mapNotNull { it[block] } }
}
