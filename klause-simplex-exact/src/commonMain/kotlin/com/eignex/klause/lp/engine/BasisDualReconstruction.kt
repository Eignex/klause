package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.RationalBasisBuild
import com.eignex.klause.simplex.basis.RationalBasisDecline
import com.eignex.klause.simplex.basis.RationalBasisSolve
import com.eignex.klause.simplex.basis.RationalBasisStats
import com.eignex.klause.simplex.basis.factorRationalColumns
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

private class BasisDualStop(val reason: String) : RuntimeException()

@InternalKlauseApi
fun reconstructBasisDual(
    authority: ReconstructionAuthority,
    basis: Basis,
    layout: LogicalBasisLayout,
    candidate: List<BigFraction>,
    meter: ReconstructionMeter,
    openPivotMaxCells: Int = LpEngineTuning.DEFAULT.openPivotMaxCells,
): List<BigFraction>? = BasisDualRun(authority, basis, layout, candidate, meter, openPivotMaxCells).run()

private class BasisDualRun(
    private val a: ReconstructionAuthority,
    private val basis: Basis,
    private val layout: LogicalBasisLayout,
    candidate: List<BigFraction>,
    private val meter: ReconstructionMeter,
    private val openPivotMaxCells: Int = LpEngineTuning.DEFAULT.openPivotMaxCells,
) {
    private class Deferred(val row: Int, val pivot: BigFraction, val rhs: BigFraction,
        val others: List<Pair<Int, BigFraction>>)

    private val y: MutableList<BigFraction>
    private val equations: List<List<Pair<Int, BigFraction>>>
    private val byRow: Array<ArrayList<Pair<Int, BigFraction>>>
    private val rhs: MutableList<BigFraction>
    private val activeRow: BooleanArray
    private val activeEquation: BooleanArray
    private val rowDegree: IntArray
    private val equationDegree: IntArray
    private val rows = IntArrayDeque()
    private val columns = IntArrayDeque()
    private val deferred = ArrayList<Deferred>()
    private var peeledRows = 0
    private var peeledColumns = 0
    private var coreRows = 0
    private var components = 0
    private var largest = 0
    private var solved = 0
    private var openBasicColumns = 0
    private var restrictedComponents = 0
    private var restrictedColumns = 0
    private var largestRestrictedColumns = 0
    private var factorWork = 0L
    private var factorAllocation = 0L
    private var decline: String? = null
    private var factorWorkLeft = 0L
    private var factorAllocationLeft = 0L

    init {
        meter.phase = ReconstructionPhase.BASIS
        meter.storage(a.m * 104L + layout.structuralSlots.size * 80L + 256L)
        y = candidate.toMutableList()
        activeRow = BooleanArray(a.m)
        for (row in layout.retainedRows) activeRow[row] = true
        for (row in layout.logicalSlots.indices) {
            meter.step()
            val slot = layout.logicalSlots[row]
            if (slot >= 0) y[row] = a.costs[basis.basicVars[slot]]
        }
        rhs = layout.structuralSlots.map { a.costs[basis.basicVars[it]] }.toMutableList()
        openBasicColumns = layout.structuralSlots.count {
            meter.step()
            val bounds = a.bounds[basis.basicVars[it]]
            bounds.lower == null || bounds.upper == null
        }
        byRow = Array(a.m) { ArrayList() }
        equations = layout.structuralSlots.mapIndexed { equation, slot ->
            val support = ArrayList<Pair<Int, BigFraction>>()
            for ((row, coefficient) in a.matrix[basis.basicVars[slot]]) {
                meter.step()
                if (coefficient.isZero) continue
                if (activeRow[row]) {
                    meter.storage(96L)
                    support += row to coefficient
                    byRow[row] += equation to coefficient
                } else {
                    rhs[equation] = subtract(rhs[equation], coefficient, y[row])
                }
            }
            support
        }
        activeEquation = BooleanArray(equations.size) { true }
        rowDegree = IntArray(a.m) { byRow[it].size }
        equationDegree = IntArray(equations.size) { equations[it].size }
        for (equation in equations.indices) if (equationDegree[equation] == 1) rows.addLast(equation)
        for (row in layout.retainedRows) if (rowDegree[row] == 1) columns.addLast(row)
    }

    fun run(): List<BigFraction>? = try {
        if (layout.retainedRows.any {
                meter.step()
                rowDegree[it] == 0
            } ||
            equationDegree.any {
                meter.step()
                it == 0
            }
        ) {
            throw BasisDualStop("SINGULAR")
        }
        peel()
        solveComponents()
        for (entry in deferred.asReversed()) {
            var value = entry.rhs
            for ((row, coefficient) in entry.others) value = subtract(value, coefficient, y[row])
            y[entry.row] = divide(value, entry.pivot)
        }
        meter.poll()
        y.toList()
    } catch (stop: BasisDualStop) {
        decline = stop.reason
        null
    } finally {
        meter.basisRepair = ReconstructionBasisMetrics(peeledRows, peeledColumns, coreRows, components,
            largest, solved, factorWork, factorAllocation, openBasicColumns, decline,
            restrictedComponents, restrictedColumns, largestRestrictedColumns)
    }

    // Singleton elimination preserves the remaining equations without creating factor fill.
    private fun peel() {
        while (rows.isNotEmpty() || columns.isNotEmpty()) {
            meter.step()
            if (rows.isNotEmpty()) {
                val equation = rows.removeFirst()
                if (!activeEquation[equation] || equationDegree[equation] != 1) continue
                val pivot = equations[equation].first {
                    meter.step()
                    activeRow[it.first]
                }
                val row = pivot.first
                y[row] = divide(rhs[equation], pivot.second)
                activeEquation[equation] = false
                activeRow[row] = false
                peeledRows++
                for ((other, coefficient) in byRow[row]) {
                    meter.step()
                    if (!activeEquation[other]) continue
                    rhs[other] = subtract(rhs[other], coefficient, y[row])
                    if (--equationDegree[other] == 0) throw BasisDualStop("SINGULAR")
                    if (equationDegree[other] == 1) rows.addLast(other)
                }
            } else {
                val row = columns.removeFirst()
                if (!activeRow[row] || rowDegree[row] != 1) continue
                val pivot = byRow[row].first {
                    meter.step()
                    activeEquation[it.first]
                }
                val equation = pivot.first
                meter.storage(equations[equation].size * 24L + 64L)
                val others = equations[equation].filter {
                    meter.step()
                    activeRow[it.first] && it.first != row
                }
                deferred += Deferred(row, pivot.second, rhs[equation], others)
                activeRow[row] = false
                activeEquation[equation] = false
                peeledColumns++
                for ((other, _) in others) {
                    meter.step()
                    if (--rowDegree[other] == 0) throw BasisDualStop("SINGULAR")
                    if (rowDegree[other] == 1) columns.addLast(other)
                }
            }
        }
    }

    private fun solveComponents() {
        meter.storage(a.m * 128L + equations.size * 64L)
        val parent = IntArray(a.m) { it }
        val size = IntArray(a.m) { 1 }
        fun root(row: Int): Int {
            var current = row
            while (parent[current] != current) {
                meter.step()
                parent[current] = parent[parent[current]]
                current = parent[current]
            }
            return current
        }
        for (equation in equations.indices) {
            meter.step()
            if (!activeEquation[equation]) continue
            var first = -1
            for ((row, _) in equations[equation]) {
                meter.step()
                if (!activeRow[row]) continue
                if (first < 0) first = row
                var left = root(first)
                var right = root(row)
                if (left == right) continue
                if (size[left] < size[right]) {
                    val previous = left
                    left = right
                    right = previous
                }
                parent[right] = left
                size[left] += size[right]
            }
        }
        val groups = LinkedHashMap<Int, ArrayList<Int>>()
        for (row in layout.retainedRows) {
            meter.step()
            if (activeRow[row]) groups.getOrPut(root(row)) { ArrayList() }.add(row)
        }
        val groupedEquations = HashMap<Int, ArrayList<Int>>()
        for (equation in equations.indices) {
            meter.step()
            if (!activeEquation[equation]) continue
            val row = equations[equation].first {
                meter.step()
                activeRow[it.first]
            }.first
            groupedEquations.getOrPut(root(row)) { ArrayList() }.add(equation)
        }
        coreRows = groups.values.sumOf { it.size }
        components = groups.size
        largest = groups.values.maxOfOrNull { it.size } ?: 0
        val limits = meter.basisLimits()
        factorWorkLeft = limits.work
        factorAllocationLeft = limits.allocationBytes
        val local = IntArray(a.m) { -1 }
        for ((key, group) in groups) {
            meter.step()
            val selected = groupedEquations[key] ?: throw BasisDualStop("SINGULAR")
            if (selected.size != group.size) throw BasisDualStop("SINGULAR")
            if (group.size > limits.dimension) {
                val open = selected.filter { equation ->
                    meter.step()
                    val bounds = a.bounds[basis.basicVars[layout.structuralSlots[equation]]]
                    bounds.lower == null || bounds.upper == null
                }
                if (!solveOpen(group, open, local, limits.dimension)) break
                continue
            }
            if (!solve(group, selected, local)) break
        }
    }

    private fun solveOpen(group: List<Int>, open: List<Int>, local: IntArray, dimension: Int): Boolean {
        val initial = repairDirections(open, dimension)
        meter.storage(64L + open.size * 8L + equations.size)
        meter.step(initial.size.toLong())
        val required = ArrayList<Int>(open.size).apply { addAll(initial) }
        val chosen = BooleanArray(equations.size)
        for (equation in required) {
            meter.step()
            chosen[equation] = true
        }
        while (true) {
            largestRestrictedColumns = maxOf(largestRestrictedColumns, required.size)
            if (required.size > dimension || (open.isNotEmpty() && required.isEmpty())) {
                decline = "DIMENSION"
                return true
            }
            val matched = selectOpenPivots(group, required)
            if (matched == null) {
                decline = "OPEN_RANK"
                return true
            }
            if (required.isNotEmpty() && !solve(matched, required, local, restricted = true)) return false
            var added = false
            for (equation in open) {
                meter.step()
                if (!chosen[equation] && requiresMissingSide(equation)) {
                    chosen[equation] = true
                    required += equation
                    added = true
                }
            }
            if (!added) {
                restrictedComponents++
                restrictedColumns += required.size
                return true
            }
        }
    }

    private fun repairDirections(open: List<Int>, dimension: Int): List<Int> {
        if (open.isEmpty()) return open
        meter.storage(64L + open.size * 8L)
        val required = open.filterTo(ArrayList<Int>(open.size), ::requiresMissingSide)
        // An admitted full subsystem can also repair residues on nonbasic columns.
        return if (required.isEmpty() && open.size <= dimension) open else required
    }

    private fun requiresMissingSide(equation: Int): Boolean {
        var reduced = rhs[equation]
        for ((row, coefficient) in equations[equation]) {
            meter.step()
            if (activeRow[row]) reduced = subtract(reduced, coefficient, y[row])
        }
        val bounds = a.bounds[basis.basicVars[layout.structuralSlots[equation]]]
        return (reduced.signum() > 0 && bounds.lower == null) ||
            (reduced.signum() < 0 && bounds.upper == null)
    }

    private fun selectOpenPivots(group: List<Int>, selected: List<Int>): List<Int>? {
        if (selected.isEmpty()) return emptyList()
        val cells = selected.size.toLong() * group.size
        if (cells > minOf(meter.limits.maxEntries, openPivotMaxCells)) return null
        meter.step(cells + a.m)
        meter.storage(128L + cells * 8L + a.m * 4L + selected.size * 80L + group.size)
        val local = IntArray(a.m) { -1 }
        for (column in group.indices) local[group[column]] = column
        val projected = Array(selected.size) { DoubleArray(group.size) }
        for (index in selected.indices) {
            var scale = 0.0
            for ((row, value) in equations[selected[index]]) {
                meter.step()
                val column = local[row]
                if (column < 0) continue
                val words = (value.numeratorBitLength().toLong() + value.denominatorBitLength() + 63L) / 64L
                meter.step(1L + words * words)
                val scalar = value.toDouble()
                if (!scalar.isFinite()) return null
                projected[index][column] = scalar
                scale = maxOf(scale, abs(scalar))
            }
            if (scale == 0.0) return null
            for (column in group.indices) {
                meter.step()
                projected[index][column] /= scale
            }
        }
        val used = BooleanArray(group.size)
        val result = ArrayList<Int>(selected.size)
        // Projected pivots propose a square subsystem; exact factors and the full dual check authorize it.
        for (index in selected.indices) {
            var pivotRow = -1
            var pivotColumn = -1
            var largest = OPEN_PIVOT_MIN_MAGNITUDE
            for (row in index until selected.size) {
                for (column in group.indices) {
                    meter.step()
                    val magnitude = abs(projected[row][column])
                    if (!used[column] && magnitude > largest) {
                        largest = magnitude
                        pivotRow = row
                        pivotColumn = column
                    }
                }
            }
            if (pivotRow < 0) return null
            val previous = projected[index]
            projected[index] = projected[pivotRow]
            projected[pivotRow] = previous
            used[pivotColumn] = true
            result += group[pivotColumn]
            for (row in index + 1 until selected.size) {
                meter.step()
                val multiplier = projected[row][pivotColumn] / projected[index][pivotColumn]
                for (column in group.indices) {
                    meter.step()
                    if (used[column]) continue
                    val value = projected[row][column] - multiplier * projected[index][column]
                    if (!value.isFinite()) return null
                    projected[row][column] = value
                }
                projected[row][pivotColumn] = 0.0
            }
        }
        return result
    }

    private fun solve(
        group: List<Int>, selected: List<Int>, local: IntArray, restricted: Boolean = false,
    ): Boolean {
        val size = group.size
        meter.step(size.toLong())
        meter.storage(128L + size * 80L)
        for (id in group.indices) local[group[id]] = id
        val target = selected.map { rhs[it] }.toMutableList()
        val columns = List(size) { id ->
            val column = ArrayList<Pair<Int, BigFraction>>()
            for ((row, value) in equations[selected[id]]) {
                meter.step()
                if (!activeRow[row]) continue
                if (local[row] >= 0) {
                    if (!value.isZero) {
                        meter.storage(48L)
                        column += local[row] to value
                    }
                } else {
                    check(restricted)
                    target[id] = subtract(target[id], value, y[row])
                }
            }
            column
        }
        val factorAllowance = allowance()
        val build = factorRationalColumns(columns, limits = factorAllowance, cancellation = meter.cancellation)
        record(build.stats)
        val factors = when (build) {
            is RationalBasisBuild.Ready -> build.factors
            is RationalBasisBuild.Singular -> {
                if (!restricted) throw BasisDualStop("SINGULAR")
                decline = "OPEN_SINGULAR"
                return false
            }
            is RationalBasisBuild.Declined -> return declineFactor(build.reason)
        }
        val result = factors.solve(target, transpose = true, limits = allowance(), cancellation = meter.cancellation)
        record(result.stats)
        when (result) {
            is RationalBasisSolve.Solved -> {
                for (id in group.indices) y[group[id]] = meter.fraction(result.values[id])
                if (!restricted) solved++
            }
            is RationalBasisSolve.Declined -> return declineFactor(result.reason)
        }
        for (row in group) local[row] = -1
        return true
    }

    private fun declineFactor(reason: RationalBasisDecline): Boolean {
        decline = reason.name
        if (reason == RationalBasisDecline.CANCELLED) throw ReconstructionStop(ReconstructionDecline.CANCELLED)
        return false
    }

    private fun record(stats: RationalBasisStats) {
        meter.recordBasis(stats)
        factorWork += stats.work
        factorAllocation += stats.allocationBytes
        factorWorkLeft -= stats.work
        factorAllocationLeft -= stats.allocationBytes
    }

    private fun allowance() = meter.basisLimits().let { limits ->
        limits.copy(work = minOf(limits.work, factorWorkLeft),
            allocationBytes = minOf(limits.allocationBytes, factorAllocationLeft))
    }

    private fun subtract(value: BigFraction, coefficient: BigFraction, other: BigFraction): BigFraction =
        meter.fraction(value - meter.fraction(coefficient * other))

    private fun divide(value: BigFraction, coefficient: BigFraction): BigFraction =
        meter.fraction(value * meter.fraction(coefficient.reciprocal()))
}
