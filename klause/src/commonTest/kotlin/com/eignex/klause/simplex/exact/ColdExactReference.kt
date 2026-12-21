@file:Suppress("MatchingDeclarationName")

package com.eignex.klause.simplex.exact

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

internal enum class RationalFeasibility { FEASIBLE, INFEASIBLE, UNKNOWN }

internal class RationalOutcome(
    val feasibility: RationalFeasibility,
    val rows: IntArray? = null,
    val conflict: BigRationalConflict? = null,
)

internal class BigRationalOutcome(
    val feasibility: RationalFeasibility,
    val witness: List<BigFraction>? = null,
    val tableau: List<BigRationalTableauRow>? = null,
    val conflict: BigRationalConflict? = null,
)

internal class BigRationalOptimizationOutcome(
    val feasibility: RationalFeasibility,
    val infimum: BigFraction? = null,
    val unbounded: Boolean = false,
)

internal class BigRationalTableauRow(
    val basic: Int,
    val rhs: BigFraction,
    val columns: IntArray,
    val coefficients: List<BigFraction>,
)

internal class ExactRationalFeasibilityModel(
    override val n: Int,
    rows: List<ExactRationalInequality>,
    structuralUpper: List<BigFraction?> = List(n) { null },
) : ExactSimplexModel {
    override val m: Int = rows.size
    override val numVars: Int = n + m
    override val rhs: LongArray = LongArray(m)
    override val lower: LongArray = LongArray(numVars)
    override val hasLower: BooleanArray = BooleanArray(numVars) { true }
    override val upper: LongArray = LongArray(numVars)
    override val hasUpper: BooleanArray = BooleanArray(numVars)
    override val rowStrict: BooleanArray = BooleanArray(m) { rows[it].strict }
    override val doubleView: ExactSimplexDoubleView? = null

    override val bigView: ExactSimplexBigView

    init {
        require(structuralUpper.size == n) { "exact structural upper bounds differ from variable count" }
        val counts = IntArray(n)
        for (row in rows) {
            for (column in row.columns) {
                require(column in 0 until n) { "exact row column $column is outside 0 until $n" }
                counts[column]++
            }
        }
        val colPtr = IntArray(n + 1)
        for (column in 0 until n) colPtr[column + 1] = colPtr[column] + counts[column]
        val next = colPtr.copyOf()
        val rowIdx = IntArray(colPtr[n])
        val colVal = MutableList(colPtr[n]) { BigFraction.ZERO }
        for ((rowIndex, row) in rows.withIndex()) {
            for (entry in row.columns.indices) {
                val at = next[row.columns[entry]]++
                rowIdx[at] = rowIndex
                colVal[at] = row.coefficients[entry]
            }
        }
        bigView = ExactSimplexBigView(
            colPtr,
            rowIdx,
            colVal,
            rows.map(ExactRationalInequality::rhs),
            List(numVars) { BigFraction.ZERO },
            structuralUpper + List(m) { null },
        )
    }

    override fun forEachExactColumn(j: Int, action: (row: Int, value: Long) -> Unit) = Unit

    override fun loShiftD(j: Int): Double = 0.0
}

internal fun bigRationalOutcome(
    model: ExactSimplexModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
    maxPivots: Int = defaultRationalPivotCap(model),
): BigRationalOutcome {
    if (model.m == 0) {
        return BigRationalOutcome(
            RationalFeasibility.FEASIBLE,
            List(model.n) { BigFraction.ZERO },
        )
    }
    val state = buildState(model) ?: return BigRationalOutcome(RationalFeasibility.UNKNOWN)
    var pivots = 0
    while (true) {
        if (cancellation.isCancelled() || pivots >= maxPivots) {
            return BigRationalOutcome(RationalFeasibility.UNKNOWN)
        }
        state.refreshBasicValues()
        val row = state.selectViolatedRow()
        if (row < 0) {
            return BigRationalOutcome(
                RationalFeasibility.FEASIBLE,
                structuralBigWitness(state),
                bigTableau(state),
            )
        }
        val enter = state.selectEnteringColumn(row)
        if (enter < 0) {
            val refutation = state.refutation(row) ?: return BigRationalOutcome(RationalFeasibility.UNKNOWN)
            return BigRationalOutcome(
                refutation.feasibility,
                conflict = refutation.conflict,
            )
        }
        state.pivot(row, enter)
        pivots++
    }
}

internal fun bigRationalMinimum(
    model: ExactSimplexModel,
    costs: List<BigFraction>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    maxPivots: Int = Int.MAX_VALUE,
): BigRationalOptimizationOutcome {
    require(costs.size == model.n) { "exact objective has ${costs.size} columns, expected ${model.n}" }
    val state = buildState(model) ?: return BigRationalOptimizationOutcome(RationalFeasibility.UNKNOWN)
    var pivots = 0
    while (true) {
        if (cancellation.isCancelled() || pivots >= maxPivots) {
            return BigRationalOptimizationOutcome(RationalFeasibility.UNKNOWN)
        }
        state.refreshBasicValues()
        val row = state.selectViolatedRow()
        if (row < 0) break
        val enter = state.selectEnteringColumn(row)
        if (enter < 0) return BigRationalOptimizationOutcome(RationalFeasibility.INFEASIBLE)
        state.pivot(row, enter)
        pivots++
    }
    while (true) {
        if (cancellation.isCancelled() || pivots >= maxPivots) {
            return BigRationalOptimizationOutcome(RationalFeasibility.UNKNOWN)
        }
        state.refreshBasicValues()
        val enter = state.selectImprovingColumn(costs)
        if (enter < 0) {
            return BigRationalOptimizationOutcome(
                RationalFeasibility.FEASIBLE,
                state.objectiveValue(costs),
            )
        }
        val blocker = state.selectObjectiveBlocker(enter)
        if (blocker == null) {
            return BigRationalOptimizationOutcome(RationalFeasibility.FEASIBLE, unbounded = true)
        }
        if (blocker.row < 0) {
            state.flipNonbasicBound(enter)
        } else {
            state.pivotAtBound(blocker.row, enter, blocker.upper)
        }
        pivots++
    }
}

private fun buildState(model: ExactSimplexModel): SimplexState? {
    val m = model.m
    val dv = model.doubleView
    val bv = model.bigView
    val tab = SparseTableau(m, model.numVars)
    val counts = IntArray(m)
    if (bv != null) {
        for (j in 0 until model.n) for (p in bv.colPtr[j] until bv.colPtr[j + 1]) counts[bv.rowIdx[p]]++
    } else if (dv != null) {
        for (j in 0 until model.n) for (p in dv.colPtr[j] until dv.colPtr[j + 1]) counts[dv.rowIdx[p]]++
    } else {
        for (j in 0 until model.n) model.forEachExactColumn(j) { i, _ -> counts[i]++ }
    }
    for (i in 0 until m) tab.reserveRow(i, counts[i] + 1)
    if (bv != null) {
        for (j in 0 until model.n) {
            for (p in bv.colPtr[j] until bv.colPtr[j + 1]) {
                tab.append(bv.rowIdx[p], j, bv.colVal[p])
            }
        }
    } else if (dv != null) {
        for (j in 0 until model.n) {
            for (p in dv.colPtr[j] until dv.colPtr[j + 1]) {
                tab.append(dv.rowIdx[p], j, BigFraction.ofDouble(dv.colVal[p]) ?: return null)
            }
        }
    } else {
        for (j in 0 until model.n) model.forEachExactColumn(j) { i, a -> tab.append(i, j, BigFraction.ofLong(a)) }
    }
    for (i in 0 until m) tab.append(i, model.n + i, BigFraction.ONE)
    // A strict row `a·x < b` becomes `a·x ≤ b − δ`; only the rhs carries a delta part.
    val rhsA = MutableList(m) { BigFraction.ZERO }
    val rhsD = MutableList(m) { BigFraction.ZERO }
    for (i in 0 until m) {
        rhsA[i] = when {
            bv != null -> bv.rhs[i]
            dv != null -> BigFraction.ofDouble(dv.rhs[i]) ?: return null
            else -> BigFraction.ofLong(model.rhs[i])
        }
        if (model.rowStrict[i]) rhsD[i] = BigFraction.MINUS_ONE
    }
    val uppers = MutableList<BigFraction?>(model.numVars) { null }
    for (j in 0 until model.numVars) {
        if (bv != null) {
            val lower = bv.lower[j]
            if (lower == null || !lower.isZero) return null
            uppers[j] = bv.upper[j]
            continue
        }
        val hasLo = dv?.hasLower?.get(j) ?: model.hasLower[j]
        if (!hasLo) return null
        val lo = if (dv != null) {
            BigFraction.ofDouble(dv.lower[j]) ?: return null
        } else {
            BigFraction.ofLong(model.lower[j])
        }
        if (!lo.isZero) {
            for (r in tab.columnRows(j)) {
                val c = tab.get(r, j)
                if (!c.isZero) rhsA[r] = rhsA[r] - c * lo
            }
        }
        val hasHi = dv?.hasUpper?.get(j) ?: model.hasUpper[j]
        if (!hasHi) continue
        val hi = if (dv != null) {
            BigFraction.ofDouble(dv.upper[j]) ?: return null
        } else {
            BigFraction.ofLong(model.upper[j])
        }
        uppers[j] = if (lo.isZero) hi else hi - lo
    }
    return SimplexState(model, tab, rhsA, rhsD, uppers)
}

private class SimplexState(
    val model: ExactSimplexModel,
    val tab: SparseTableau,
    val rhsA: MutableList<BigFraction>,
    val rhsD: MutableList<BigFraction>,
    val uppers: MutableList<BigFraction?>,
) {
    val basis = IntArray(model.m) { model.n + it }
    val inBasisRow = IntArray(model.numVars) { -1 }

    val atUpper = BooleanArray(model.numVars)

    val basicA = MutableList(model.m) { BigFraction.ZERO }

    private val upperCols = IntArrayList(4)

    var needIncrease = false
        private set

    var targetUpper = false
        private set

    init {
        for (i in 0 until model.m) inBasisRow[basis[i]] = i
    }

    fun refreshBasicValues() {
        for (i in 0 until model.m) basicA[i] = rhsA[i]
        for (k in 0 until upperCols.size) {
            val j = upperCols[k]
            val u = uppers[j] ?: continue
            for (r in tab.columnRows(j)) {
                val c = tab.get(r, j)
                if (!c.isZero) basicA[r] = basicA[r] - c * u
            }
        }
    }

    fun selectViolatedRow(): Int {
        var row = -1
        for (i in 0 until model.m) {
            val bvA = basicA[i]
            val u = uppers[basis[i]]
            if (deltaSignum(bvA, rhsD[i]) < 0) {
                if (row < 0 || basis[i] < basis[row]) {
                    row = i
                    needIncrease = true
                    targetUpper = false
                }
            } else if (u != null && deltaSignum(bvA - u, rhsD[i]) > 0) {
                if (row < 0 || basis[i] < basis[row]) {
                    row = i
                    needIncrease = false
                    targetUpper = true
                }
            }
        }
        return row
    }

    fun selectEnteringColumn(row: Int): Int {
        for (k in 0 until tab.rowSize(row)) {
            val j = tab.colAt(row, k)
            if (inBasisRow[j] >= 0) continue
            val c = tab.valAt(row, k)
            if (c.isZero) continue
            val movesUp = if (atUpper[j]) c.signum() > 0 else c.signum() < 0
            if (movesUp == needIncrease) return j
        }
        return -1
    }

    fun refutation(row: Int): RationalOutcome? {
        val leaving = basis[row]
        for (bound in blockingBounds(row)) {
            if (bound.column >= model.n) continue
            val hasSide = if (bound.upper) model.hasUpper else model.hasLower
            if (!hasSide[bound.column]) return RationalOutcome(RationalFeasibility.UNKNOWN)
        }
        val certRows = ArrayList<Int>()
        if (leaving >= model.n) certRows.add(leaving - model.n)
        for (k in 0 until tab.rowSize(row)) {
            val j = tab.colAt(row, k)
            if (j < model.n || j == leaving || tab.valAt(row, k).isZero) continue
            certRows.add(j - model.n)
        }
        val rows = certRows.toIntArray()
        val conflict = bigConflict(this, row, rows)
        return RationalOutcome(RationalFeasibility.INFEASIBLE, rows = rows, conflict = conflict)
    }

    fun blockingBounds(row: Int): List<ExactSimplexBound> = buildList {
        add(ExactSimplexBound(basis[row], targetUpper))
        for (k in 0 until tab.rowSize(row)) {
            val column = tab.colAt(row, k)
            if (inBasisRow[column] < 0 && !tab.valAt(row, k).isZero) {
                add(ExactSimplexBound(column, atUpper[column]))
            }
        }
    }

    fun pivot(row: Int, enter: Int) {
        val leave = basis[row]
        val inv = tab.get(row, enter).reciprocal()
        tab.scaleRow(row, inv)
        rhsA[row] = rhsA[row] * inv
        rhsD[row] = rhsD[row] * inv
        // Basic columns are stored as zero, so the leaving column's `e_row` is written back here.
        tab.set(row, leave, inv)
        tab.set(row, enter, BigFraction.ZERO)
        for (i in tab.columnRows(enter)) {
            if (i == row) continue
            val f = tab.get(i, enter)
            if (f.isZero) continue
            tab.axpy(i, f, row)
            rhsA[i] = rhsA[i] - rhsA[row] * f
            rhsD[i] = rhsD[i] - rhsD[row] * f
            tab.set(i, enter, BigFraction.ZERO)
        }
        tab.clearColumn(enter)
        basis[row] = enter
        inBasisRow[enter] = row
        inBasisRow[leave] = -1
        atUpper[leave] = targetUpper
        atUpper[enter] = false
        removeUpperCol(enter)
        if (targetUpper && uppers[leave] != null) addUpperCol(leave)
    }

    fun selectImprovingColumn(costs: List<BigFraction>): Int {
        for (column in 0 until model.numVars) {
            if (inBasisRow[column] >= 0) continue
            var reduced = if (column < model.n) costs[column] else BigFraction.ZERO
            for (row in tab.columnRows(column)) {
                val basic = basis[row]
                if (basic >= model.n) continue
                reduced -= costs[basic] * tab.get(row, column)
            }
            if ((!atUpper[column] && reduced < BigFraction.ZERO) || (atUpper[column] && reduced > BigFraction.ZERO)) {
                return column
            }
        }
        return -1
    }

    fun selectObjectiveBlocker(enter: Int): ObjectiveBlocker? {
        val direction = if (atUpper[enter]) BigFraction.MINUS_ONE else BigFraction.ONE
        var best: BigFraction? = uppers[enter]
        var blocker = if (best == null) null else ObjectiveBlocker(row = -1, upper = !atUpper[enter])
        for (row in tab.columnRows(enter)) {
            val slope = BigFraction.MINUS_ONE * tab.get(row, enter) * direction
            if (slope.isZero) continue
            val upper = uppers[basis[row]]
            val candidate: BigFraction
            val hitsUpper: Boolean
            if (slope > BigFraction.ZERO) {
                if (upper == null) continue
                candidate = (upper - basicA[row]) * slope.reciprocal()
                hitsUpper = true
            } else {
                candidate = basicA[row] * (BigFraction.MINUS_ONE * slope).reciprocal()
                hitsUpper = false
            }
            if (candidate < BigFraction.ZERO) continue
            if (
                best == null || candidate < best ||
                (candidate == best && blocker != null && (blocker.row < 0 || basis[row] < basis[blocker.row]))
            ) {
                best = candidate
                blocker = ObjectiveBlocker(row, hitsUpper)
            }
        }
        return blocker
    }

    fun pivotAtBound(row: Int, enter: Int, upper: Boolean) {
        targetUpper = upper
        pivot(row, enter)
    }

    fun flipNonbasicBound(column: Int) {
        check(inBasisRow[column] < 0) { "only a non-basic column has a bound to flip" }
        atUpper[column] = !atUpper[column]
        if (atUpper[column]) addUpperCol(column) else removeUpperCol(column)
    }

    fun objectiveValue(costs: List<BigFraction>): BigFraction {
        var value = BigFraction.ZERO
        for (column in 0 until model.n) {
            val row = inBasisRow[column]
            val x = when {
                row >= 0 -> basicA[row]
                atUpper[column] -> uppers[column] ?: BigFraction.ZERO
                else -> BigFraction.ZERO
            }
            value += costs[column] * x
        }
        return value
    }

    private fun deltaSignum(a: BigFraction, d: BigFraction): Int {
        val sa = a.signum()
        return if (sa != 0) sa else d.signum()
    }

    private fun addUpperCol(j: Int) {
        val at = upperCols.lowerBound(j)
        if (at < upperCols.size && upperCols[at] == j) return
        upperCols.insertAt(at, j)
    }

    private fun removeUpperCol(j: Int) {
        val at = upperCols.lowerBound(j)
        if (at >= upperCols.size || upperCols[at] != j) return
        for (k in at until upperCols.size - 1) upperCols[k] = upperCols[k + 1]
        upperCols.truncateTo(upperCols.size - 1)
    }
}

private class ObjectiveBlocker(val row: Int, val upper: Boolean)

private class SparseTableau(m: Int, total: Int) {
    private val cols = Array(m) { emptyIntArray() }
    private val vals = Array(m) { EmptyFracs }
    private val sizes = IntArray(m)
    private val colRows = arrayOfNulls<IntArrayList>(total)
    private val seen = IntArray(m)
    private var seenTick = 0

    fun rowSize(i: Int): Int = sizes[i]

    fun colAt(i: Int, k: Int): Int = cols[i][k]

    fun valAt(i: Int, k: Int): BigFraction = requireNotNull(vals[i][k])

    fun get(i: Int, j: Int): BigFraction {
        val k = search(i, j)
        return if (k >= 0) valAt(i, k) else BigFraction.ZERO
    }

    fun reserveRow(i: Int, capacity: Int) {
        if (cols[i].size >= capacity) return
        cols[i] = IntArray(capacity)
        vals[i] = arrayOfNulls(capacity)
    }

    fun append(i: Int, j: Int, v: BigFraction) {
        if (v.isZero) return
        val nnz = sizes[i]
        if (nnz > 0 && cols[i][nnz - 1] == j) {
            vals[i][nnz - 1] = v
            return
        }
        grow(i, nnz + 1)
        cols[i][nnz] = j
        vals[i][nnz] = v
        sizes[i] = nnz + 1
        register(j, i)
    }

    fun set(i: Int, j: Int, v: BigFraction) {
        val k = search(i, j)
        if (k >= 0) {
            if (v.isZero) removeAt(i, k) else vals[i][k] = v
            return
        }
        if (v.isZero) return
        val at = -(k + 1)
        val nnz = sizes[i]
        grow(i, nnz + 1)
        val c = cols[i]
        val w = vals[i]
        for (p in nnz downTo at + 1) {
            c[p] = c[p - 1]
            w[p] = w[p - 1]
        }
        c[at] = j
        w[at] = v
        sizes[i] = nnz + 1
        register(j, i)
    }

    fun scaleRow(i: Int, f: BigFraction) {
        val w = vals[i]
        for (k in 0 until sizes[i]) w[k] = valAt(i, k) * f
    }

    fun axpy(dest: Int, f: BigFraction, src: Int) {
        val dc = cols[dest]
        val dw = vals[dest]
        val dn = sizes[dest]
        val sc = cols[src]
        val sn = sizes[src]
        val outC = IntArray(dn + sn)
        val outW = arrayOfNulls<BigFraction?>(dn + sn)
        var a = 0
        var b = 0
        var o = 0
        while (a < dn || b < sn) {
            val ca = if (a < dn) dc[a] else Int.MAX_VALUE
            val cb = if (b < sn) sc[b] else Int.MAX_VALUE
            if (ca < cb) {
                outC[o] = ca
                outW[o] = dw[a]
                o++
                a++
                continue
            }
            val v = if (cb < ca) {
                BigFraction.ZERO - f * valAt(src, b)
            } else {
                valAt(dest, a) - f * valAt(src, b)
            }
            if (!v.isZero) {
                outC[o] = minOf(ca, cb)
                outW[o] = v
                o++
                if (cb < ca) register(cb, dest)
            }
            if (cb <= ca) b++
            if (ca <= cb) a++
        }
        cols[dest] = if (o == outC.size) outC else outC.copyOf(o)
        vals[dest] = if (o == outW.size) outW else outW.copyOf(o)
        sizes[dest] = o
    }

    fun columnRows(j: Int): IntArray {
        val list = colRows[j] ?: return emptyIntArray()
        seenTick++
        var w = 0
        for (k in 0 until list.size) {
            val r = list[k]
            if (seen[r] == seenTick || search(r, j) < 0) continue
            seen[r] = seenTick
            list[w++] = r
        }
        list.truncateTo(w)
        return list.toIntArray()
    }

    fun clearColumn(j: Int) {
        colRows[j]?.clear()
    }

    private fun register(j: Int, i: Int) {
        val list = colRows[j] ?: IntArrayList(4).also { colRows[j] = it }
        list.add(i)
    }

    private fun removeAt(i: Int, k: Int) {
        val c = cols[i]
        val w = vals[i]
        val nnz = sizes[i]
        for (p in k until nnz - 1) {
            c[p] = c[p + 1]
            w[p] = w[p + 1]
        }
        w[nnz - 1] = null
        sizes[i] = nnz - 1
    }

    private fun grow(i: Int, needed: Int) {
        val c = cols[i]
        if (c.size >= needed) return
        val capacity = maxOf(needed, c.size * 2, MIN_ROW_CAPACITY)
        cols[i] = c.copyOf(capacity)
        vals[i] = vals[i].copyOf(capacity)
    }

    private fun search(i: Int, j: Int): Int {
        val c = cols[i]
        var lo = 0
        var hi = sizes[i] - 1
        while (lo <= hi) {
            val mid = (lo + hi) ushr 1
            val v = c[mid]
            when {
                v < j -> lo = mid + 1
                v > j -> hi = mid - 1
                else -> return mid
            }
        }
        return -(lo + 1)
    }

    private companion object {
        const val MIN_ROW_CAPACITY = 4
        val EmptyFracs = arrayOfNulls<BigFraction?>(0)
    }
}

private fun structuralBigWitness(st: SimplexState): List<BigFraction> {
    val delta = bigWitnessDelta(st)
    return List(st.model.n) { j ->
        val row = st.inBasisRow[j]
        when {
            row >= 0 -> st.basicA[row] + st.rhsD[row] * delta
            st.atUpper[j] -> st.uppers[j] ?: BigFraction.ZERO
            else -> BigFraction.ZERO
        }
    }
}

private fun bigConflict(state: SimplexState, row: Int, rows: IntArray): BigRationalConflict {
    val sign = if (state.targetUpper) BigFraction.MINUS_ONE else BigFraction.ONE
    val multipliers = rows.map { source ->
        val slack = state.model.n + source
        sign * if (slack == state.basis[row]) BigFraction.ONE else state.tab.get(row, slack)
    }
    return BigRationalConflict(rows, multipliers, state.blockingBounds(row))
}

private fun bigTableau(st: SimplexState): List<BigRationalTableauRow> {
    val delta = bigWitnessDelta(st)
    return List(st.model.m) { row ->
        val size = st.tab.rowSize(row)
        val columns = IntArray(size) { index -> st.tab.colAt(row, index) }
        val coefficients = List(size) { index -> st.tab.valAt(row, index) }
        BigRationalTableauRow(
            basic = st.basis[row],
            rhs = st.rhsA[row] + st.rhsD[row] * delta,
            columns = columns,
            coefficients = coefficients,
        )
    }
}

private fun bigWitnessDelta(st: SimplexState): BigFraction {
    var delta = BigFraction.ONE
    for (i in 0 until st.model.m) {
        val a = st.basicA[i]
        val d = st.rhsD[i]
        if (d.signum() < 0) {
            val cap = a * (BigFraction.MINUS_ONE * d).reciprocal()
            if (cap < delta) delta = cap
        }
        val upper = st.uppers[st.basis[i]]
        if (upper != null && d.signum() > 0) {
            val cap = (upper - a) * d.reciprocal()
            if (cap < delta) delta = cap
        }
    }
    return delta * BigFraction.of(1L, 2L)
}

internal fun defaultRationalPivotCap(model: ExactSimplexModel): Int = 200 + 20 * (model.m + model.n)
