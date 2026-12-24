package com.eignex.klause.solver.neighborhood

import com.eignex.klause.bnb.linear.BooleanColumnModel
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round

internal class JointRepairNeighborhood private constructor(
    private val integers: Int,
    private val rows: List<IntArray>,
    private val occurrences: Array<IntArray>,
    private val inputs: IntArray?,
) : ExactNeighborhoodProposal {
    private val eligible = inputs?.let { indices ->
        BooleanArray(integers).also { mask -> indices.forEach { mask[it] = true } }
    }
    private var seeds = inputs?.toList() ?: (0 until integers).toList()
    var selectedIntegers: Long = 0
        private set
    var visitedEntries: Long = 0
        private set

    fun guide(point: Map<SourceCoordinate, Double>) {
        seeds = seeds.sortedByDescending { id ->
            val value = point[SourceCoordinate(SourceCoordinate.Kind.Integer, id)]
            if (value == null || !value.isFinite()) 0.0 else abs(value - round(value))
        }
    }

    override fun propose(
        centers: List<BigFraction>, bools: BooleanArray, count: Int, round: Long,
        radius: BigFraction, cutoff: BigFraction?,
    ): ExactNeighborhoodCondition {
        val freed = if (round == 0L || seeds.isEmpty()) emptySet() else {
            val width = minOf(inputs?.size ?: integers, maxOf(2, count), REPAIR_MAX_FREE_INTEGERS)
            connected(seeds[((round - 1) % seeds.size).toInt()], width)
        }
        selectedIntegers += freed.size
        val pins = (inputs?.asIterable() ?: (0 until integers)).filter { it !in freed }.associateWith { centers[it] }
        // The full continuous residual stays free: an omitted boundary row could invalidate a local repair.
        return ExactNeighborhoodCondition(bools.indices.associateWith { bools[it] }, pins, pins, cutoff)
    }

    private fun connected(root: Int, count: Int): Set<Int> {
        val selected = linkedSetOf(root)
        val seenColumns = IntHashSet().also { it.add(root) }
        val seenRows = IntHashSet()
        val queue = IntArrayDeque().also { it.addLast(root) }
        var visits = 0
        while (queue.isNotEmpty() && selected.size < count && visits < REPAIR_MAX_SELECTION_VISITS) {
            val column = queue.removeFirst()
            for (row in occurrences[column]) {
                if (++visits > REPAIR_MAX_SELECTION_VISITS) break
                if (!seenRows.add(row)) continue
                for (peer in rows[row]) {
                    if (++visits > REPAIR_MAX_SELECTION_VISITS) break
                    if (!seenColumns.add(peer)) continue
                    queue.addLast(peer)
                    if (peer < integers && (eligible == null || eligible[peer])) selected += peer
                    if (selected.size == count) break
                }
                if (selected.size == count) break
            }
        }
        visitedEntries += visits
        return selected
    }

    companion object {
        fun prepare(
            source: SourceProofContext, integers: Int, reals: Int, cancellation: ExecutionControl,
            sourceIntegers: IntArray? = null,
        ): JointRepairNeighborhood? {
            if (cancellation() || integers.toLong() + reals > REPAIR_MAX_INDEX_ENTRIES) return null
            cancellation.charge(integers.toLong() + reals)
            if (cancellation()) return null
            val inputs = sourceIntegers?.copyOf()
            if (inputs != null) {
                cancellation.charge(inputs.size.toLong())
                if (cancellation()) return null
                require(inputs.size <= integers && inputs.all { it in 0 until integers } &&
                    inputs.distinct().size == inputs.size)
            }
            val topology = Topology(integers + reals)
            var entries = integers + reals
            for (premise in source.premises.values) {
                cancellation.charge(1)
                if (cancellation() || ++entries > REPAIR_MAX_INDEX_ENTRIES) return null
                val columns = IntArrayList()
                for ((coordinate, coefficient) in premise.inequality.coefficients) {
                    cancellation.charge(1)
                    if (cancellation() || ++entries > REPAIR_MAX_INDEX_ENTRIES) return null
                    if (coefficient.isZero || coordinate.kind == SourceCoordinate.Kind.Boolean) continue
                    val column = if (coordinate.kind == SourceCoordinate.Kind.Integer) coordinate.id
                    else integers + coordinate.id
                    columns.add(column)
                }
                for (coordinate in premise.integerPins.keys) {
                    cancellation.charge(1)
                    if (cancellation() || ++entries > REPAIR_MAX_INDEX_ENTRIES) return null
                    if (coordinate.id !in columns) columns.add(coordinate.id)
                }
                topology.add(columns)
            }
            return if (cancellation()) null else topology.build(integers, inputs)
        }

        fun prepare(problem: Problem, cancellation: ExecutionControl): JointRepairNeighborhood? {
            val integers = problem.numIntVars
            if (cancellation()) return null
            cancellation.charge(integers.toLong() + problem.numRealVars)
            val topology = Topology(integers + problem.numRealVars)
            for (factor in problem.factors) {
                if (cancellation()) return null
                val form = (if (factor is Linear && factor.isImplied) factor.guardedForm else factor.linearForm)
                    ?: return null
                for (row in form.rows) {
                    cancellation.charge(row.size.toLong() + 1L)
                    if (cancellation()) return null
                    val columns = IntArrayList()
                    for (entry in 0 until row.size) {
                        val reference = row.ref(entry)
                        when {
                            Term.isInt(reference) -> columns.add(Term.intVar(reference))
                            Term.isReal(reference) -> columns.add(integers + Term.realVar(reference))
                        }
                    }
                    topology.add(columns)
                }
            }
            return if (cancellation()) null else topology.build(integers, null)
        }

        // Frees the first `integers` columns; the side choices behind them only connect rows, like the reals.
        fun prepare(
            model: BooleanColumnModel,
            integers: Int,
            cancellation: ExecutionControl,
        ): JointRepairNeighborhood? {
            val reals = model.problem.numRealVars
            val columnCount = reals + model.problem.numIntVars
            if (cancellation()) return null
            cancellation.charge(columnCount.toLong())
            val topology = Topology(columnCount)
            fun position(column: Int) = when {
                column < reals -> integers + column
                column < reals + integers -> column - reals
                else -> column
            }
            fun add(columns: IntArray, guards: List<BooleanColumnModel.Guard>) {
                cancellation.charge(columns.size + guards.size + 1L)
                val connected = IntArrayList()
                for (column in columns) connected.add(position(column))
                for (guard in guards) {
                    val at = position(reals + guard.integer)
                    if (at !in connected) connected.add(at)
                }
                topology.add(connected)
            }
            for (row in model.rows) {
                if (cancellation()) return null
                add(row.columns, emptyList())
            }
            for (guarded in model.guardedRows) {
                if (cancellation()) return null
                if (guarded.slack < 0) continue
                add(guarded.row.columns, guarded.guards)
            }
            return if (cancellation()) null else topology.build(integers, null)
        }
    }

    private class Topology(columns: Int) {
        private val rows = ArrayList<IntArray>()
        private val occurrences = arrayOfNulls<IntArrayList>(columns)

        fun add(columns: IntArrayList) {
            if (columns.size < 2) return
            columns.forEach { column ->
                val adjacent = occurrences[column] ?: IntArrayList(1).also { occurrences[column] = it }
                adjacent.add(rows.size)
            }
            rows += columns.toIntArray()
        }

        fun build(integers: Int, inputs: IntArray?) = JointRepairNeighborhood(integers, rows,
            Array(occurrences.size) { occurrences[it]?.toIntArray() ?: emptyIntArray() }, inputs)
    }
}
