package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.ceilDivLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.linalg.SparseMatrix
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.round
import kotlin.math.sqrt
import kotlin.time.TimeSource

// Per-family caps for one extraction; a zero cap leaves that family out.
internal class TableauCutRequest(
    val gomoryCuts: Int,
    val mirCuts: Int,
    val cancellation: ExecutionControl = ExecutionControl.Never,
    val charge: (Long) -> Unit = {},
) {
    init {
        require(gomoryCuts >= 0 && mirCuts >= 0)
    }

    val empty: Boolean get() = gomoryCuts == 0 && mirCuts == 0
}

// Extraction (tableau rows and their rounded multipliers) is shared by both families; rounding is per family.
internal data class TableauCutMetrics(
    val liveRows: Int = 0,
    val freshRows: Int = 0,
    val factorizations: Int = 0,
    val declinedFactorizations: Int = 0,
    val extractionWork: Long = 0L,
    val extractionNanos: Long = 0L,
    val gomoryNanos: Long = 0L,
    val mirNanos: Long = 0L,
) {
    operator fun plus(other: TableauCutMetrics) = TableauCutMetrics(
        liveRows + other.liveRows,
        freshRows + other.freshRows,
        factorizations + other.factorizations,
        declinedFactorizations + other.declinedFactorizations,
        saturatedAdd(extractionWork, other.extractionWork),
        saturatedAdd(extractionNanos, other.extractionNanos),
        saturatedAdd(gomoryNanos, other.gomoryNanos),
        saturatedAdd(mirNanos, other.mirNanos),
    )
}

internal class TableauCuts(
    val gomory: List<Cut>,
    val mir: List<Cut>,
    val metrics: TableauCutMetrics = TableauCutMetrics(),
) {
    fun family(mir: Boolean): List<Cut> = if (mir) this.mir else gomory

    companion object {
        val EMPTY = TableauCuts(emptyList(), emptyList())
    }
}

// The transpose row ρ = B⁻ᵀeᵢ of one optimal basis slot, in source units.
internal interface TableauRowReader {
    // Charged before each `read`.
    val rowWork: Long

    // False on an arithmetic failure.
    fun read(slot: Int, row: DoubleArray): Boolean
}

// Opened at the first fractional row, so an optimum without one pays no validity check.
internal fun interface TableauRowSource {
    // Null when the source cannot serve the basis; `charge` funds the check.
    fun open(charge: (Long) -> Unit): TableauRowReader?
}

// For each fractional basic structural variable, the float tableau row ρ = B⁻ᵀeᵢ is rounded to integer multipliers
// at a power-of-two scale (`roundDuals`). Aggregating the original rows with them gives an exact integer equality
// Σₖ gₖ zₖ + Σ_{≤-row r} w_r s_r = H over shifted columns zₖ ∈ [0, uₖ] and nonnegative ≤-row slacks s_r. A
// super-additive f (⌊·/d⌋ for Chvátal–Gomory, the MIR function) gives Σ f(gₖ) zₖ + Σ f(w_r) s_r ≤ f(H);
// substituting s_r = rhs_r − Σₖ A_{rk} zₖ leaves only structural columns. The divisor d maximizing violation wins.
// Every step is exact in `Int128`; an overflow or a non-violated result drops the candidate, so cuts are valid, and a
// row read from any factorization of the basis is only a guide. Each row is read once for both families: from `live`
// when given, else from one fresh factorization of `basis`, which serves every row from the first one `live` fails on.
// Gomory, "Outline of an algorithm for integer solutions to linear programs", Bull. AMS 64, 1958,
// https://doi.org/10.1090/S0002-9904-1958-10224-4; MIR after Marchand and Wolsey, "Aggregation and mixed
// integer rounding to solve MIPs", Oper. Res. 49(3), 2001, https://doi.org/10.1287/opre.49.3.363.11211.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
internal fun integerTableauCuts(
    model: LpModel,
    basis: Basis,
    primal: DoubleArray,
    request: TableauCutRequest,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    live: TableauRowSource? = null,
): TableauCuts {
    val m = model.m
    val n = model.n
    if (m == 0 || n == 0 || request.empty) return TableauCuts.EMPTY
    if (primal.size != n || primal.any { !it.isFinite() } || basis.basicVars.size != m ||
        basis.basicVars.any { it !in 0 until model.numVars }
    ) {
        return TableauCuts.EMPTY
    }
    val input = IntegerTableauInput.create(model) ?: return TableauCuts.EMPTY
    val cancellation = request.cancellation
    val isLeRow = BooleanArray(m) { !model.hasFiniteUpper(model.slackCol(it)) }
    val zStar = DoubleArray(n) { primal[it] - input.origins[it].toDouble() }

    val gomory = ArrayList<Cut>()
    val mir = ArrayList<Cut>()
    val tableauRow = DoubleArray(m)
    var reader: TableauRowReader? = null
    var liveOpened = false
    var fresh: FreshTableauRows? = null
    var freshDeclined = false
    var liveRows = 0
    var freshRows = 0
    var extractionWork = 0L
    var extractionNanos = 0L
    var gomoryNanos = 0L
    var mirNanos = 0L
    fun charge(work: Long) {
        extractionWork = saturatedAdd(extractionWork, work)
        request.charge(work)
    }
    try {
        for (i in 0 until m) {
            if (gomory.size >= request.gomoryCuts && mir.size >= request.mirCuts) break
            val bvar = basis.basicVars[i]
            if (bvar >= n) continue
            if (abs(primal[bvar] - round(primal[bvar])) < lpIntegralityTolerance(feasibilityTolerance)) continue
            if (cancellation()) break

            val extraction = TimeSource.Monotonic.markNow()
            var read = false
            if (!liveOpened) {
                liveOpened = true
                reader = live?.open(::charge)
            }
            reader?.let {
                charge(it.rowWork)
                read = it.read(i, tableauRow)
                if (read) liveRows++ else reader = null
            }
            if (!read) {
                if (fresh == null && !freshDeclined) {
                    fresh = FreshTableauRows.create(input, basis, ::charge)
                    freshDeclined = fresh == null
                }
                read = fresh?.let { rows ->
                    charge(rows.rowWork)
                    rows.read(i, tableauRow)
                } == true
                if (read) freshRows++
            }
            if (!read) {
                extractionNanos += extraction.elapsedNow().inWholeNanoseconds
                break
            }
            val w = roundDuals(model, tableauRow)?.mult
            if (w != null) for (row in 0 until m) if (!input.supportedRows[row]) w[row] = 0L
            extractionNanos += extraction.elapsedNow().inWholeNanoseconds
            if (w == null || w.all { it == 0L }) continue

            val minViolation = maxOf(tuning.tableauMinViolation, lpIntegralityTolerance(feasibilityTolerance))
            if (gomory.size < request.gomoryCuts) {
                val rounding = TimeSource.Monotonic.markNow()
                bestRoundedCut(
                    input, w, isLeRow, zStar, mir = false, minViolation = minViolation,
                    maxDivisors = tuning.maxTableauCutDivisors,
                )?.let(gomory::add)
                gomoryNanos += rounding.elapsedNow().inWholeNanoseconds
            }
            if (mir.size < request.mirCuts) {
                val rounding = TimeSource.Monotonic.markNow()
                bestRoundedCut(
                    input, w, isLeRow, zStar, mir = true, minViolation = minViolation,
                    maxDivisors = tuning.maxTableauCutDivisors,
                )?.let(mir::add)
                mirNanos += rounding.elapsedNow().inWholeNanoseconds
            }
        }
    } finally {
        fresh?.close()
    }
    val metrics = TableauCutMetrics(liveRows, freshRows, if (fresh != null) 1 else 0, if (freshDeclined) 1 else 0,
        extractionWork, extractionNanos, gomoryNanos, mirNanos)
    return TableauCuts(gomory, mir, metrics)
}

// Column t of the float basis B is basicVars(t), possibly a slack.
private class FreshTableauRows private constructor(
    private val solver: KotlinBasisSolver,
    m: Int,
    basisEntries: Long,
) : TableauRowReader, AutoCloseable {
    private val unit = IndexedVector(m)
    override val rowWork: Long = 8L * m + maxOf(basisEntries, solver.nnz.toLong())

    override fun read(slot: Int, row: DoubleArray): Boolean {
        unit.unit(slot)
        try {
            solver.btran(unit, expectedDensity = 1.0)
        } catch (_: ArithmeticException) {
            return false
        }
        unit.gather(row)
        return row.all { it.isFinite() }
    }

    override fun close() = solver.close()

    companion object {
        fun create(input: IntegerTableauInput, basis: Basis, charge: (Long) -> Unit): FreshTableauRows? {
            val model = input.model
            val m = model.m
            val n = model.n
            var entries = 0L
            val columns = List(m) { t ->
                val col = basis.basicVars[t]
                if (col < n) {
                    val column = ArrayList<Pair<Int, Double>>()
                    input.forEachCoefficient(col) { i, v -> column.add(i to v.toDouble()) }
                    entries += column.size
                    column
                } else {
                    entries++
                    listOf((col - n) to 1.0)
                }
            }
            charge(entries + m)
            val solver = KotlinBasisSolver(SparseMatrix.ofColumns(m, m, columns))
            var rows: FreshTableauRows? = null
            try {
                val factorized = try {
                    solver.refactorize(IntArray(m) { it })
                } catch (_: ArithmeticException) {
                    false
                }
                charge(solver.basisOperationWork?.refactorization?.units ?: entries)
                if (factorized) rows = FreshTableauRows(solver, m, entries)
                return rows
            } finally {
                if (rows == null) solver.close()
            }
        }
    }
}
private class IntegerTableauInput(
    val model: LpModel,
    private val integers: IntegerLpView,
    val origins: LongArray,
    val rhs: LongArray,
    val supportedRows: BooleanArray,
) {
    inline fun forEachCoefficient(column: Int, action: (Int, Long) -> Unit) {
        check(integers.forEachCoefficient(column, action))
    }

    companion object {
        fun create(model: LpModel): IntegerTableauInput? {
            val integers = IntegerLpView.create(model, requireObjectiveUnits = false) ?: return null
            val origins = LongArray(model.n)
            val rightHandSide = Array(model.m) { row ->
                Int128().also { it.addLong(integers.rhs(row) ?: return null) }
            }
            val product = Int128()
            for (column in 0 until model.n) {
                if (!integers.integralColumn(column) || model.colContinuous[column]) return null
                val lower = integers.lower(column) ?: return null
                val origin = integers.origin(column) ?: return null
                val shiftedOrigin = Int128().also {
                    it.addLong(lower)
                    it.addLong(origin)
                }
                if (!shiftedOrigin.fitsLong()) return null
                origins[column] = shiftedOrigin.toLong()
                if (!integers.forEachCoefficient(column) { row, coefficient ->
                        product.clear()
                        product.addProduct(coefficient, lower)
                        rightHandSide[row].subtract(product)
                    }
                ) {
                    return null
                }
            }
            if (rightHandSide.any { !it.fitsLong() }) return null
            val rows = BooleanArray(model.m) { row ->
                val bounds = model.exactBounds(model.slackCol(row))
                bounds.lower?.let { !it.strict && it.number.value.isZero } == true &&
                    bounds.upper?.let { !it.strict && it.number.value.isZero } != false
            }
            return IntegerTableauInput(
                model,
                integers,
                origins,
                LongArray(model.m) { rightHandSide[it].toLong() },
                rows,
            )
        }
    }
}

// gₖ = Σ_r w_r·A_{rk}.
private fun aggregatedColumn(input: IntegerTableauInput, w: LongArray, k: Int): Int128 {
    val g = Int128()
    input.forEachCoefficient(k) { r, a -> g.addProduct(w[r], a) }
    return g
}

// ⌊a/d⌋ for Chvátal–Gomory, (d−f0)·⌊a/d⌋ + max(0, (a mod d) − f0) (scaled MIR) when `mir`. Null on overflow.
private fun superAdditive(a: Int128, d: Long, f0: Long, mir: Boolean): Long? {
    val floor = a.floorDivPositive(d) ?: return null
    if (!mir) return floor
    val rem = a.copy()
    rem.addProduct(-d, floor) // a − d·⌊a/d⌋ ∈ [0, d)
    if (!rem.fitsLong()) return null
    val extra = (rem.toLong() - f0).coerceAtLeast(0L)
    val t = Int128()
    t.addProduct(d - f0, floor)
    t.addLong(extra)
    return if (t.fitsLong()) t.toLong() else null
}

@Suppress("LongMethod", "ReturnCount")
private fun bestRoundedCut(
    input: IntegerTableauInput,
    w: LongArray,
    isLeRow: BooleanArray,
    zStar: DoubleArray,
    mir: Boolean,
    minViolation: Double,
    maxDivisors: Int = LpEngineTuning.DEFAULT.maxTableauCutDivisors,
): Cut? {
    val model = input.model
    val m = model.m
    val n = model.n

    // H = Σ_r w_r·rhs_r.
    val hAgg = Int128()
    for (r in 0 until m) if (w[r] != 0L) hAgg.addProduct(w[r], input.rhs[r])
    // Every structural column gets gₖ: a ≤-row slack back-substitution can put a nonzero coefficient on a column
    // whose gₖ = 0, so the cut loop must visit all columns.
    val colG = Array(n) { aggregatedColumn(input, w, it) }
    val divisorSeen = LongHashSet()
    // Trial order is the column order, so membership and order are tracked separately.
    val divisorSet = LongArrayList()
    var anyTouched = false
    for (k in 0 until n) {
        val g = colG[k]
        if (g.fitsLong()) {
            if (g.toLong() != 0L) anyTouched = true
            val mag = abs(g.toLong())
            if (mag > 1L && divisorSeen.add(mag)) divisorSet.add(mag)
        } else {
            anyTouched = true
        }
    }
    if (!anyTouched) return null
    val divisors = divisorSet.toLongArray()
    divisors.sort()
    // Highest magnitudes first (likely the basic column), capped.
    val divisorCount = minOf(divisors.size, maxDivisors)
    val fw = LongArray(m)
    val cutCols = IntArrayList()
    val cutVals = LongArrayList()

    val cAcc = Int128()
    var best: Cut? = null
    var bestScore = minViolation
    for (index in 0 until divisorCount) {
        val d = divisors[divisors.lastIndex - index]
        val floorH = hAgg.floorDivPositive(d) ?: continue
        val remH = hAgg.copy()
        remH.addProduct(-d, floorH)
        if (!remH.fitsLong()) continue
        val f0 = remH.toLong() // H mod d ∈ [0, d)
        val fH = superAdditive(hAgg, d, f0, mir) ?: continue

        // f(w_r) for the ≤-row slacks, which back-substitution folds into the structural columns / rhs.
        fw.fill(0L)
        var fwOk = true
        for (r in 0 until m) {
            if (w[r] == 0L || !isLeRow[r]) continue
            val wr = Int128()
            wr.addLong(w[r])
            val f = superAdditive(wr, d, f0, mir) ?: run {
                fwOk = false
                0L
            }
            if (f == Long.MIN_VALUE) fwOk = false
            if (!fwOk) break
            fw[r] = f
        }
        if (!fwOk) continue

        // Cₖ = f(gₖ) − Σ_{≤-row r ∋ k} f(w_r)·A_{rk}; D = f(H) − Σ_{≤-row r} f(w_r)·rhs_r.
        val dAcc = Int128()
        dAcc.addLong(fH)
        for (r in 0 until m) if (fw[r] != 0L) dAcc.addProduct(-fw[r], input.rhs[r])
        if (!dAcc.fitsLong()) continue
        val rhsLe = dAcc.toLong()

        cutCols.clear()
        cutVals.clear()
        var ok = true
        var dot = 0.0
        for (k in 0 until n) {
            val fg = superAdditive(colG[k], d, f0, mir) ?: run {
                ok = false
                0L
            }
            if (!ok) break
            cAcc.clear()
            cAcc.addLong(fg)
            input.forEachCoefficient(k) { r, a -> if (fw[r] != 0L) cAcc.addProduct(-fw[r], a) }
            if (!cAcc.fitsLong()) {
                ok = false
                break
            }
            val ck = cAcc.toLong()
            if (ck == 0L) continue
            cutCols.add(k)
            cutVals.add(ck)
            dot += ck.toDouble() * zStar[k]
        }
        if (!ok || cutCols.size == 0) continue

        // Violated iff Σ Cₖ zₖ* > D; score by the violation normalized by the cut's L2 norm.
        val violation = dot - rhsLe.toDouble()
        if (violation <= 0.0) continue
        var norm = 0.0
        for (idx in 0 until cutVals.size) norm += cutVals[idx].toDouble() * cutVals[idx].toDouble()
        norm = sqrt(norm)
        val score = if (norm > 0.0) violation / norm else 0.0
        if (score <= bestScore) continue

        val cut = emitGeCut(input, cutCols, cutVals, rhsLe, tableauProvenance(input, w, d, mir)) ?: continue
        best = cut
        bestScore = score
    }
    return best
}

// Unshifts z_k = x_k − lo_k, negates into ≥ form and gcd-reduces; null when a coefficient or the rhs overflows Long.
private fun emitGeCut(
    input: IntegerTableauInput,
    cols: IntArrayList,
    leVals: LongArrayList,
    rhsLe: Long,
    provenance: TableauCutProvenance,
): Cut? {
    // Σ vals_k z_k ≤ rhsLe ⇔ Σ (−vals_k) x_k ≥ −rhsLe − Σ vals_k·lo_k.
    val rhsAcc = Int128()
    rhsAcc.addLong(rhsLe)
    for (idx in 0 until cols.size) rhsAcc.addProduct(leVals[idx], input.origins[cols[idx]])
    // rhsAcc = rhsLe + Σ vals_k·lo_k; the GE rhs is its negation.
    if (!rhsAcc.fitsLong()) return null
    if (rhsAcc.toLong() == Long.MIN_VALUE) return null
    var rhs = -rhsAcc.toLong()

    val count = cols.size
    val outCols = IntArray(count)
    val outVals = LongArray(count)
    var g = 0L
    for (idx in 0 until count) {
        if (leVals[idx] == Long.MIN_VALUE) return null
        val v = -leVals[idx]
        outCols[idx] = cols[idx]
        outVals[idx] = v
        g = gcdMagnitude(g, v).toLong()
    }
    if (g == 0L) return null
    if (g > 1L) {
        for (idx in 0 until count) outVals[idx] /= g
        // Σ (vals/g) x ≥ rhs/g, integral LHS ⇒ ≥ ⌈rhs/g⌉.
        rhs = ceilDivLong(rhs, g)
    }
    return Cut(SparseLongRow.takeSorted(outCols, outVals), Relation.GE, rhs, tableau = provenance.reduced(g))
}

private class TableauProofRow(rhs: Long) {
    val columns = IntArrayList()
    val values = LongArrayList()
    var rhs = BigFraction.ofLong(rhs)
}

private fun tableauProvenance(
    input: IntegerTableauInput,
    weights: LongArray,
    divisor: Long,
    mir: Boolean,
): TableauCutProvenance {
    val model = input.model
    val selected = Array(weights.size) { row ->
        if (weights[row] == 0L) null else TableauProofRow(input.rhs[row])
    }
    val columns = ArrayList<CutColumnPremise>()
    // Scanning in column order keeps each row sorted and records each touched column once.
    for (col in 0 until model.n) {
        var touched = false
        input.forEachCoefficient(col) { r, value ->
            val proof = selected[r] ?: return@forEachCoefficient
            proof.columns.add(col)
            proof.values.add(value)
            proof.rhs += BigFraction.ofLong(value) * BigFraction.ofLong(input.origins[col])
            touched = true
        }
        if (touched) columns.add(CutColumnPremise(col, input.origins[col], integral = true))
    }
    val rows = selected.mapIndexedNotNull { row, proof ->
        if (proof == null) return@mapIndexedNotNull null
        CutInputRow(
            SparseLongRow.take(proof.columns.toIntArray(), proof.values.toLongArray()),
            row,
            model.exactState?.model?.row(row)?.global ?: model.rowGlobal[row],
            weights[row],
            proof.rhs,
            if (model.hasFiniteUpper(model.slackCol(row))) Relation.EQ else Relation.LE,
            model.rowPremises[row],
            model.exactState?.model?.row(row)?.premises,
        )
    }
    return TableauCutProvenance(model, columns, rows, divisor, mir)
}
