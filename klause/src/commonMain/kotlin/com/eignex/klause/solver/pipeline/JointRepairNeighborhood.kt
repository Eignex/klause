package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceProofContext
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
    var onRefutationRoots: ((List<Int>) -> Unit)? = null
    private var rankedSeeds: List<Int>? = null
    private val refutedPins = ArrayDeque<Pair<Int, BigFraction>>()
    private var refutationBools: Map<Int, Boolean>? = null
    private var refutationBudget: SourceLpBudget? = null
    private var refutationToken: ExecutionControl = ExecutionControl.Never
    var refutationSeeds: Long = 0
        private set
    var additionalRefutationSeeds: Long = 0
        private set
    var selectedIntegers: Long = 0
        private set
    var visitedEntries: Long = 0
        private set

    fun guide(point: Map<SourceCoordinate, Double>) {
        rankedSeeds = null
        clearRefutation()
        seeds = seeds.sortedByDescending { id ->
            val value = point[SourceCoordinate(SourceCoordinate.Kind.Integer, id)]
            if (value == null || !value.isFinite()) 0.0 else abs(value - round(value))
        }
    }

    fun eligibleInteger(id: Int): Boolean =
        id in 0 until integers && eligible?.get(id) != false

    fun clearRefutation() {
        refutedPins.clear()
        refutationBools = null
        refutationBudget = null
        refutationToken = ExecutionControl.Never
    }

    fun guideRefutation(assumptions: Set<SourceDerivation.Assumption>, condition: ExactNeighborhoodCondition,
        budget: SourceLpBudget, token: ExecutionControl): Boolean {
        val funding = budget.funding
        if (funding == null || condition.cutoff != null || condition.bools.size > REPAIR_MAX_REFUTATION_BOOLEANS) {
            clearRefutation()
            return false
        }
        for (assumption in assumptions) {
            if (token() || funding.availableWork <= 1L || funding.remainingAllocation <= 64L) break
            budget.observe(preparation = 1L)
            funding.charge(0L, 64L)
            val coordinate = assumption.coordinate
            if (coordinate.kind != SourceCoordinate.Kind.Integer || coordinate.id !in 0 until integers ||
                eligible?.get(coordinate.id) == false) continue
            val value = condition.lower[coordinate.id] ?: continue
            if (condition.upper[coordinate.id] != value) continue
            val bits = value.numeratorBitLength().toLong() + value.denominatorBitLength()
            if (bits > REPAIR_MAX_GUIDANCE_SCALAR_BITS || !payRefutation(budget, token,
                    1L + condition.bools.size + REPAIR_MAX_REFUTED_PINS * (1L + bits),
                    128L + 64L * condition.bools.size)) break
            if (refutationBudget !== budget || refutationBools != condition.bools ||
                refutedPins.any { it.first == coordinate.id && it.second != value }) clearRefutation()
            refutedPins.removeAll { it.first == coordinate.id }
            if (refutedPins.size == REPAIR_MAX_REFUTED_PINS) refutedPins.removeFirst()
            refutedPins.addLast(coordinate.id to value)
            refutationBools = refutationBools ?: condition.bools.toMap()
            refutationBudget = budget
            refutationToken = token
            return true
        }
        clearRefutation()
        return false
    }

    private fun payRefutation(budget: SourceLpBudget, token: ExecutionControl, work: Long, bytes: Long): Boolean {
        val funding = budget.funding ?: return false
        if (token() || funding.remainingWork <= work || funding.remainingAllocation <= bytes) return false
        // Advisory metadata spends the containing ledger without renewing a numerical query grant.
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        return !token() && !funding.exhausted
    }

    private fun refutationRoots(centers: List<BigFraction>, bools: BooleanArray, cutoff: BigFraction?): List<Int> {
        val context = refutationBools ?: return emptyList()
        val budget = refutationBudget ?: return emptyList()
        val token = refutationToken
        if (cutoff != null || !payRefutation(budget, token, 1L + context.size + refutedPins.size, 64L) ||
            context.any { (id, value) -> id !in bools.indices || bools[id] != value }) {
            clearRefutation()
            return emptyList()
        }
        var work = 1L
        for ((id, value) in refutedPins) {
            if (token() || id !in centers.indices) {
                clearRefutation()
                return emptyList()
            }
            val center = centers[id]
            val bits = center.numeratorBitLength().toLong() + center.denominatorBitLength()
            if (bits > REPAIR_MAX_GUIDANCE_SCALAR_BITS) {
                clearRefutation()
                return emptyList()
            }
            work += 1L + bits + value.numeratorBitLength() + value.denominatorBitLength()
        }
        if (!payRefutation(budget, token, work, 256L) || refutedPins.any { (id, value) -> centers[id] != value }) {
            clearRefutation()
            return emptyList()
        }
        return refutedPins.reversed().map { it.first }
    }

    fun guide(hint: LinearRepairGuidance.Hint?, centers: List<BigFraction>,
        budget: SourceLpBudget, token: ExecutionControl): Boolean {
        rankedSeeds = null
        if (hint == null || token() || seeds.isEmpty() || centers.size < integers ||
            centers.size > REPAIR_GUIDANCE_MAX_COLUMNS) return false
        val funding = budget.funding ?: return false
        val work = 1L + 16L * seeds.size
        val bytes = 256L + 128L * seeds.size
        if (funding.availableWork <= work || funding.remainingAllocation <= bytes) return false
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        val distances = DoubleArray(seeds.size)
        for (index in seeds.indices) {
            if (token()) return false
            val center = centers[seeds[index]]
            val bits = center.numeratorBitLength().toLong() + center.denominatorBitLength()
            if (bits > REPAIR_MAX_GUIDANCE_SCALAR_BITS) return false
            val conversion = 1L + bits * bits / 64L
            if (funding.availableWork <= conversion || funding.remainingAllocation <= 8L * bits) return false
            budget.observe(preparation = conversion)
            funding.charge(0L, 8L * bits)
            val value = center.toDouble()
            if (!value.isFinite()) return false
            val distance = hint.integer(seeds[index])?.let { abs(it - value) } ?: 0.0
            if (!distance.isFinite()) return false
            distances[index] = distance
        }
        if (token() || distances.none { it > 0.0 }) return false
        val ranked = seeds.indices.sortedByDescending { distances[it] }.map { seeds[it] }
        if (token()) return false
        rankedSeeds = ranked
        return true
    }

    override fun propose(
        centers: List<BigFraction>, bools: BooleanArray, count: Int, round: Long,
        radius: BigFraction, cutoff: BigFraction?,
    ): ExactNeighborhoodCondition {
        val order = rankedSeeds ?: seeds
        onRefutationRoots?.invoke(emptyList())
        val freed = if (round == 0L || order.isEmpty()) emptySet() else {
            val width = minOf(inputs?.size ?: integers, maxOf(2, count), REPAIR_MAX_FREE_INTEGERS)
            val preferred = refutationRoots(centers, bools, cutoff).take(width)
            onRefutationRoots?.invoke(preferred)
            val roots = preferred.ifEmpty { listOf(order[((round - 1) % order.size).toInt()]) }
            if (preferred.isNotEmpty()) {
                refutationSeeds++
                additionalRefutationSeeds += preferred.size - 1
            }
            connected(roots, width)
        }
        selectedIntegers += freed.size
        val pins = (inputs?.asIterable() ?: (0 until integers)).filter { it !in freed }.associateWith { centers[it] }
        // The full continuous residual stays free: an omitted boundary row could invalidate a local repair.
        return ExactNeighborhoodCondition(bools.indices.associateWith { bools[it] }, pins, pins, cutoff)
    }

    fun relaxationNeighborhood(hint: LinearRepairGuidance.Hint?, centers: List<BigFraction>,
        bools: BooleanArray, cutoff: BigFraction?, budget: SourceLpBudget,
        token: ExecutionControl): ExactNeighborhoodCondition? {
        if (hint == null || cutoff == null || centers.size < integers || token()) return null
        val integralityTol = lpIntegralityTolerance(budget.context.feasibilityTolerance)
        val pins = linkedMapOf<Int, BigFraction>()
        var free = 0
        for (id in inputs?.asIterable() ?: (0 until integers)) {
            val center = centers[id]
            val bits = center.numeratorBitLength().toLong() + center.denominatorBitLength()
            if (bits > REPAIR_MAX_GUIDANCE_SCALAR_BITS ||
                !payRefutation(budget, token, 1L + bits * bits / 64L, 128L + 8L * bits)) return null
            val value = center.toDouble()
            val relaxed = hint.integer(id)
            if (!value.isFinite()) return null
            if (relaxed != null && abs(relaxed - value) <= integralityTol) pins[id] = center else free++
        }
        if (token() || pins.isEmpty() || free == 0) return null
        selectedIntegers += free
        // Agreement selects a subproblem; it proves neither a fixing nor a source bound.
        return ExactNeighborhoodCondition(bools.indices.associateWith { bools[it] }, pins, pins, cutoff)
    }

    fun binaryNeighborhood(hint: LinearRepairGuidance.Hint?, centers: List<BigFraction>, bounds: IntBounds,
        bools: BooleanArray, cutoff: BigFraction?, budget: SourceLpBudget,
        token: ExecutionControl, recordSelection: Boolean = true): ExactNeighborhoodCondition? {
        if (inputs != null || hint == null || cutoff == null || integers !in 2..4096 ||
            centers.size < integers || token()) return null
        val integralityTol = lpIntegralityTolerance(budget.context.feasibilityTolerance)
        val pins = linkedMapOf<Int, BigFraction>()
        for (id in 0 until integers) {
            if (!payRefutation(budget, token, 16L, 256L) ||
                !bounds.hasLower(id) || !bounds.hasUpper(id) || bounds.lower(id) < 0L || bounds.upper(id) > 1L
            ) return null
            val center = centers[id]
            if (center != BigFraction.ZERO && center != BigFraction.ONE) return null
            val relaxed = hint.integer(id) ?: return null
            if (center.isZero && abs(relaxed) <= integralityTol) pins[id] = BigFraction.ZERO
        }
        if (token() || pins.size == integers ||
            !payRefutation(budget, token, integers.toLong(), 256L * integers)) return null
        if (recordSelection) selectedIntegers += integers - pins.size
        // Incumbent ones stay free so a repair can exchange them for several entering variables.
        return ExactNeighborhoodCondition(bools.indices.associateWith { bools[it] }, pins, pins, cutoff)
    }

    private fun connected(roots: List<Int>, count: Int): Set<Int> {
        val selected = roots.toCollection(linkedSetOf())
        val seenColumns = IntHashSet().also { seen -> roots.forEach { seen.add(it) } }
        val seenRows = IntHashSet()
        val queue = IntArrayDeque().also { queue -> roots.forEach { queue.addLast(it) } }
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
