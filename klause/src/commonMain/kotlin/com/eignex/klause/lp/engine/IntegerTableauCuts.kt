package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.ceilDivLong
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.linalg.SparseMatrix
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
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
    val gomoryWork: Long = 0L,
    val mirWork: Long = 0L,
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
        saturatedAdd(gomoryWork, other.gomoryWork),
        saturatedAdd(mirWork, other.mirWork),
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

    // Solves `Bᵀ·row = rhs` in source units for a sparse basis-slot right-hand side (`slots(k) -> values(k)`).
    // False when unsupported or on an arithmetic failure.
    fun solveTranspose(slots: IntArray, values: DoubleArray, count: Int, row: DoubleArray): Boolean = false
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
    val cancellation = request.cancellation
    if (m == 0 || n == 0 || request.empty || cancellation()) return TableauCuts.EMPTY
    if (primal.size != n || primal.any { !it.isFinite() } || basis.basicVars.size != m ||
        basis.basicVars.any { it !in 0 until model.numVars }
    ) {
        return TableauCuts.EMPTY
    }
    val input = IntegerTableauInput.create(model) ?: return TableauCuts.EMPTY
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
    var gomoryWork = 0L
    var mirWork = 0L
    var extractionNanos = 0L
    var gomoryNanos = 0L
    var mirNanos = 0L
    fun charge(work: Long) {
        extractionWork = saturatedAdd(extractionWork, work)
        request.charge(work)
    }
    fun chargeGomory(work: Long) {
        gomoryWork = saturatedAdd(gomoryWork, work)
        request.charge(work)
    }
    fun chargeMir(work: Long) {
        mirWork = saturatedAdd(mirWork, work)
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
                if (cancellation()) {
                    extractionNanos += extraction.elapsedNow().inWholeNanoseconds
                    break
                }
            }
            reader?.let {
                charge(it.rowWork)
                if (cancellation()) {
                    extractionNanos += extraction.elapsedNow().inWholeNanoseconds
                    break
                }
                read = it.read(i, tableauRow)
                if (read) liveRows++ else reader = null
            }
            if (!read) {
                if (fresh == null && !freshDeclined) {
                    fresh = FreshTableauRows.create(model, basis, ::charge)
                    freshDeclined = fresh == null
                    if (cancellation()) {
                        extractionNanos += extraction.elapsedNow().inWholeNanoseconds
                        break
                    }
                }
                read = fresh?.let { rows ->
                    charge(rows.rowWork)
                    if (cancellation()) {
                        extractionNanos += extraction.elapsedNow().inWholeNanoseconds
                        break
                    }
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
            if (cancellation()) break
            if (w == null || w.all { it == 0L }) continue

            val minViolation = maxOf(tuning.tableauMinViolation, lpIntegralityTolerance(feasibilityTolerance))
            if (gomory.size < request.gomoryCuts) {
                val rounding = TimeSource.Monotonic.markNow()
                bestRoundedCut(
                    input, w, isLeRow, zStar, mir = false, minViolation = minViolation,
                    maxDivisors = tuning.maxTableauCutDivisors, cancellation = cancellation, charge = ::chargeGomory,
                )?.let(gomory::add)
                gomoryNanos += rounding.elapsedNow().inWholeNanoseconds
            }
            if (cancellation()) break
            if (mir.size < request.mirCuts) {
                val rounding = TimeSource.Monotonic.markNow()
                bestRoundedCut(
                    input, w, isLeRow, zStar, mir = true, minViolation = minViolation,
                    maxDivisors = tuning.maxTableauCutDivisors, cancellation = cancellation, charge = ::chargeMir,
                )?.let(mir::add)
                mirNanos += rounding.elapsedNow().inWholeNanoseconds
            }
        }
    } finally {
        fresh?.close()
    }
    val metrics = TableauCutMetrics(liveRows, freshRows, if (fresh != null) 1 else 0, if (freshDeclined) 1 else 0,
        extractionWork, extractionNanos, gomoryNanos, mirNanos, gomoryWork, mirWork)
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

    override fun solveTranspose(slots: IntArray, values: DoubleArray, count: Int, row: DoubleArray): Boolean {
        unit.clear()
        for (k in 0 until count) {
            val v = values[k]
            if (!v.isFinite()) return false
            if (v != 0.0) unit.store(slots[k], v)
        }
        if (unit.count == 0) {
            row.fill(0.0)
            return true
        }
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
        fun create(model: LpModel, basis: Basis, charge: (Long) -> Unit): FreshTableauRows? {
            val m = model.m
            val n = model.n
            var entries = 0L
            val columns = List(m) { t ->
                val col = basis.basicVars[t]
                if (col < n) {
                    val column = ArrayList<Pair<Int, Double>>()
                    model.forEachInColumnD(col) { i, v ->
                        if (v != 0.0) column.add(i to v)
                    }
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
                charge(solver.basisOperationWork.refactorization.units.takeIf { it > 0L } ?: entries)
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

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
private fun bestRoundedCut(
    input: IntegerTableauInput,
    w: LongArray,
    isLeRow: BooleanArray,
    zStar: DoubleArray,
    mir: Boolean,
    minViolation: Double,
    maxDivisors: Int = LpEngineTuning.DEFAULT.maxTableauCutDivisors,
    cancellation: ExecutionControl = ExecutionControl.Never,
    charge: (Long) -> Unit = {},
): Cut? {
    if (cancellation()) return null
    val model = input.model
    val m = model.m
    val n = model.n

    // H = Σ_r w_r·rhs_r.
    val hAgg = Int128()
    for (r in 0 until m) if (w[r] != 0L) hAgg.addProduct(w[r], input.rhs[r])
    // Every structural column gets gₖ: a ≤-row slack back-substitution can put a nonzero coefficient on a column
    // whose gₖ = 0, so the cut loop must visit all columns.
    var matrixEntries = 0L
    val colG = Array(n) { col ->
        val g = Int128()
        input.forEachCoefficient(col) { r, a ->
            matrixEntries++
            g.addProduct(w[r], a)
        }
        g
    }
    val scanWork = m.toLong() + n + matrixEntries
    charge(scanWork)
    if (cancellation()) return null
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
        if (cancellation()) return best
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
        charge(scanWork)
        if (!ok || cutCols.size == 0) continue

        // Violated iff Σ Cₖ zₖ* > D; score by the violation normalized by the cut's L2 norm.
        val violation = dot - rhsLe.toDouble()
        if (violation <= 0.0) continue
        var norm = 0.0
        for (idx in 0 until cutVals.size) norm += cutVals[idx].toDouble() * cutVals[idx].toDouble()
        norm = sqrt(norm)
        val score = if (norm > 0.0) violation / norm else 0.0
        if (score <= bestScore) continue
        if (cancellation()) return best
        charge(scanWork)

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

internal class MixedTableauCuts(
    val cuts: List<ModelCut>,
    val metrics: TableauCutMetrics = TableauCutMetrics(),
) {
    companion object {
        val EMPTY = MixedTableauCuts(emptyList())
    }
}

// Generalized Gomory Mixed-Integer (GMI) cuts over arbitrary MILP `LpModel`s: supports continuous columns,
// fractional coefficients/RHS, open lower or upper bounds, and ranged/equality/inequality rows.
//
// In numerical mode, every bound shift, row aggregation, MIR rounding, slack back-substitution, and
// unshifting uses directed binary64 enclosures (never exact arithmetic), preserving soundness under
// floating-point rounding. In exact mode, uses exact `BigFraction` arithmetic within `maxExactBits`.
// Gomory, "An algorithm for the mixed integer problem", RAND RM-2597, 1960; Balas, Ceria, Cornuejols
// and Natraj, "Gomory cuts revisited", Oper. Res. Lett. 19(1), 1996.
@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
internal fun mixedIntegerTableauCuts(
    model: LpModel,
    basis: Basis,
    primal: DoubleArray,
    maxCuts: Int,
    numericalMode: Boolean,
    globalBoundsOnly: Boolean,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    minEfficacy: Double = DEFAULT_TABLEAU_MIN_VIOLATION,
    maxExactBits: Int = LpEngineTuning.DEFAULT.maxTableauExactBits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    charge: (Long) -> Unit = {},
    live: TableauRowSource? = null,
): MixedTableauCuts {
    val m = model.m
    val n = model.n
    if (m == 0 || n == 0 || maxCuts <= 0 || cancellation()) return MixedTableauCuts.EMPTY
    if (primal.size != n || primal.any { !it.isFinite() } || basis.basicVars.size != m ||
        basis.status.size != model.numVars || basis.basicVars.any { it !in 0 until model.numVars }
    ) {
        return MixedTableauCuts.EMPTY
    }
    for (j in 0 until n) {
        if (model.loShiftD(j) != 0.0) return MixedTableauCuts.EMPTY
    }
    val exactModel = if (!numericalMode) model.exactState?.model else null
    if (!numericalMode && exactModel == null) return MixedTableauCuts.EMPTY

    val integralityTol = lpIntegralityTolerance(feasibilityTolerance)
    val effectiveMinEfficacy = maxOf(minEfficacy, 10.0 * feasibilityTolerance)

    // Collect fractional basic integer slots and prioritize most fractional first.
    val fracSlots = IntArrayList()
    val fracDist = ArrayList<Double>()
    for (slot in 0 until m) {
        val bvar = basis.basicVars[slot]
        if (bvar >= n || model.colContinuous[bvar]) continue
        val v = primal[bvar]
        val f = v - floor(v)
        if (f > integralityTol && f < 1.0 - integralityTol) {
            fracSlots.add(slot)
            fracDist.add(abs(f - 0.5))
        }
    }
    if (fracSlots.isEmpty()) return MixedTableauCuts.EMPTY
    val slotOrder = argsortBy(fracSlots.size) { a, b -> fracDist[a].compareTo(fracDist[b]) }

    // Build a row-major view once for O(nnz(row)) slack back-substitution and row integrality flags.
    val csr = MixedRowIndex.build(model, exactModel, numericalMode) ?: return MixedTableauCuts.EMPTY
    var extractionWork = 0L
    var extractionNanos = 0L
    var gomoryNanos = 0L
    var liveRows = 0
    var freshRows = 0
    fun noteWork(w: Long) {
        extractionWork = saturatedAdd(extractionWork, w)
        charge(w)
    }
    noteWork(csr.totalEntries.toLong() + m + n)
    if (cancellation()) return MixedTableauCuts.EMPTY

    val out = ArrayList<ModelCut>(minOf(maxCuts, fracSlots.size))
    val tableauRow = DoubleArray(m)
    var reader: TableauRowReader? = null
    var liveOpened = false
    var fresh: FreshTableauRows? = null
    var freshDeclined = false
    val scratch = if (numericalMode) MixedNumericalScratch(n, m) else null
    val basicSlotOf = if (numericalMode) {
        IntArray(n) { -1 }.also { slots ->
            for (slot in 0 until m) {
                val v = basis.basicVars[slot]
                if (v < n) slots[v] = slot
            }
        }
    } else null
    try {
        for (ordIdx in slotOrder) {
            if (out.size >= maxCuts || cancellation()) break
            val slot = fracSlots[ordIdx]
            val bvar = basis.basicVars[slot]

            val extraction = TimeSource.Monotonic.markNow()
            var read = false
            var activeReader: TableauRowReader? = null
            if (!liveOpened) {
                liveOpened = true
                reader = live?.open(::noteWork)
            }
            reader?.let {
                noteWork(it.rowWork)
                read = it.read(slot, tableauRow)
                if (read) {
                    liveRows++
                    activeReader = it
                } else {
                    reader = null
                }
            }
            if (!read) {
                if (fresh == null && !freshDeclined) {
                    fresh = FreshTableauRows.create(model, basis, ::noteWork)
                    freshDeclined = fresh == null
                }
                read = fresh?.let { rows ->
                    noteWork(rows.rowWork)
                    rows.read(slot, tableauRow)
                } == true
                if (read) {
                    freshRows++
                    activeReader = fresh
                }
            }
            extractionNanos += extraction.elapsedNow().inWholeNanoseconds
            if (!read || cancellation()) break

            val rounding = TimeSource.Monotonic.markNow()
            val cut = if (numericalMode) {
                val solveDelta: ((IntArray, DoubleArray, Int, DoubleArray) -> Boolean)? = activeReader?.let { r ->
                    { slots, values, count, deltaOut ->
                        noteWork(r.rowWork)
                        !cancellation() && r.solveTranspose(slots, values, count, deltaOut)
                    }
                }
                deriveNumericalGmiCut(
                    model = model,
                    basis = basis,
                    primal = primal,
                    bvar = bvar,
                    rho = tableauRow,
                    csr = csr,
                    scratch = checkNotNull(scratch),
                    basicSlotOf = checkNotNull(basicSlotOf),
                    globalBoundsOnly = globalBoundsOnly,
                    minEfficacy = effectiveMinEfficacy,
                    charge = ::noteWork,
                    solveDelta = solveDelta,
                )
            } else {
                deriveExactGmiCut(
                    model = model,
                    exactModel = checkNotNull(exactModel),
                    basis = basis,
                    primal = primal,
                    bvar = bvar,
                    rho = tableauRow,
                    csr = csr,
                    globalBoundsOnly = globalBoundsOnly,
                    minEfficacy = effectiveMinEfficacy,
                    maxExactBits = maxExactBits,
                    charge = ::noteWork,
                )
            }
            gomoryNanos += rounding.elapsedNow().inWholeNanoseconds
            if (cut != null) out.add(cut)
        }
    } finally {
        fresh?.close()
    }
    val metrics = TableauCutMetrics(
        liveRows = liveRows,
        freshRows = freshRows,
        factorizations = if (fresh != null) 1 else 0,
        declinedFactorizations = if (freshDeclined) 1 else 0,
        extractionWork = extractionWork,
        extractionNanos = extractionNanos,
        gomoryNanos = gomoryNanos,
    )
    return MixedTableauCuts(out, metrics)
}

private class MixedRowIndex(
    val rowPtr: IntArray,
    val colIdx: IntArray,
    val values: DoubleArray,
    val exactValues: Array<BigFraction>?,
    val rowIntegral: BooleanArray,
    val rowEligible: BooleanArray,
    val totalEntries: Int,
) {
    companion object {
        fun build(model: LpModel, exactModel: ExactLpModel?, numericalMode: Boolean): MixedRowIndex? {
            val m = model.m
            val n = model.n
            val counts = IntArray(m)
            val rowIntegral = BooleanArray(m) { r ->
                if (!numericalMode && exactModel != null) {
                    exactModel.rhs(r).value.isInteger
                } else {
                    val b = model.rhsD(r)
                    b.isFinite() && b == floor(b)
                }
            }
            var total = 0
            for (j in 0 until n) {
                val isInt = if (!numericalMode && exactModel != null) {
                    exactModel.column(j).integral
                } else {
                    !model.colContinuous[j]
                }
                if (!numericalMode && exactModel != null) {
                    for (e in exactModel.columnEntries(j)) {
                        if (e.number.value.isZero) continue
                        counts[e.row]++
                        total++
                        if (!isInt || !e.number.value.isInteger) rowIntegral[e.row] = false
                    }
                } else {
                    model.forEachInColumnD(j) { r, v ->
                        if (v != 0.0) {
                            counts[r]++
                            total++
                            if (!isInt || v != floor(v)) rowIntegral[r] = false
                        }
                    }
                }
            }
            val rowPtr = IntArray(m + 1)
            for (r in 0 until m) rowPtr[r + 1] = rowPtr[r] + counts[r]
            val cursor = rowPtr.copyOf(m)
            val colIdx = IntArray(total)
            val values = DoubleArray(total)
            val exactValues = if (!numericalMode && exactModel != null) Array(total) { BigFraction.ZERO } else null
            for (j in 0 until n) {
                if (!numericalMode && exactModel != null) {
                    for (e in exactModel.columnEntries(j)) {
                        if (e.number.value.isZero) continue
                        val pos = cursor[e.row]++
                        colIdx[pos] = j
                        values[pos] = e.number.approximation
                        checkNotNull(exactValues)[pos] = e.number.value
                    }
                } else {
                    model.forEachInColumnD(j) { r, v ->
                        if (v != 0.0) {
                            val pos = cursor[r]++
                            colIdx[pos] = j
                            values[pos] = v
                        }
                    }
                }
            }
            val rowEligible = BooleanArray(m) { r ->
                val sc = model.slackCol(r)
                val active = model.exactState?.rows?.row(r)?.active != false
                val hasSide = model.hasFiniteLower(sc) || model.hasFiniteUpper(sc)
                val strictSlack = exactModel?.column(sc)?.bounds?.let {
                    it.lower?.strict == true || it.upper?.strict == true
                } ?: false
                active && !model.rowStrict[r] && !strictSlack && hasSide && model.rhsD(r).isFinite()
            }
            return MixedRowIndex(rowPtr, colIdx, values, exactValues, rowIntegral, rowEligible, total)
        }
    }
}

private class MixedNumericalScratch(n: Int, m: Int) {
    val aLo = DoubleArray(n)
    val aHi = DoubleArray(n)
    val touched = BooleanArray(n)
    val touchedCols = IntArrayList()
    val shiftedCoeff = DoubleArray(n)
    val shiftUpper = BooleanArray(n)
    val shiftSeat = DoubleArray(n)
    val colSpan = DoubleArray(n)
    val colFixed = BooleanArray(n)
    val colFreeInt = BooleanArray(n)
    val colShifted = BooleanArray(n)
    val gamma = DoubleArray(n)
    val activeRows = IntArrayList()
    val slackShiftUpper = BooleanArray(m)
    val slackSeat = DoubleArray(m)
    val slackFixed = BooleanArray(m)
    val slackAlpha = DoubleArray(m)
    val nudgeSlots = IntArray(m)
    val nudgeValues = DoubleArray(m)
    val deltaRho = DoubleArray(m)
    var bLo = 0.0
    var bHi = 0.0
    var allRowsGlobal = true
}

// Accumulates directed binary64 enclosures `[aLo(j), aHi(j)] = Σ_r rho(r) * A(r, j)` and `[bLo, bHi]` over
// eligible active rows. Caller must ensure `scratch.touched` is clean.
@Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
private fun accumulateTableauEnclosures(
    model: LpModel,
    rho: DoubleArray,
    csr: MixedRowIndex,
    scratch: MixedNumericalScratch,
    charge: (Long) -> Unit,
): Boolean {
    val m = model.m
    scratch.activeRows.clear()
    var allRowsGlobal = true
    var bLo = 0.0
    var bHi = 0.0
    var bTouched = false
    for (r in 0 until m) {
        val w = rho[r]
        if (!w.isFinite()) return false
        if (abs(w) <= NEGLIGIBLE_DUAL || !csr.rowEligible[r]) {
            rho[r] = 0.0
            continue
        }
        scratch.activeRows.add(r)
        if (!model.rowGlobal[r]) allRowsGlobal = false
        val rhsR = model.rhsD(r)
        if (rhsR != 0.0) {
            val p = w * rhsR
            if (!p.isFinite()) return false
            val pLo = p.nextDown()
            val pHi = p.nextUp()
            bLo = if (!bTouched) pLo else (bLo + pLo).nextDown()
            bHi = if (!bTouched) pHi else (bHi + pHi).nextUp()
            bTouched = true
        }
    }
    if (scratch.activeRows.isEmpty() || !bLo.isFinite() || !bHi.isFinite()) return false
    scratch.bLo = bLo
    scratch.bHi = bHi
    scratch.allRowsGlobal = allRowsGlobal

    scratch.touchedCols.clear()
    var visited = 0L
    for (idx in 0 until scratch.activeRows.size) {
        val r = scratch.activeRows[idx]
        val w = rho[r]
        val start = csr.rowPtr[r]
        val end = csr.rowPtr[r + 1]
        visited += (end - start)
        for (k in start until end) {
            val j = csr.colIdx[k]
            val p = w * csr.values[k]
            if (!p.isFinite()) return false
            val pLo = p.nextDown()
            val pHi = p.nextUp()
            if (!scratch.touched[j]) {
                scratch.touched[j] = true
                scratch.touchedCols.add(j)
                scratch.aLo[j] = pLo
                scratch.aHi[j] = pHi
            } else {
                scratch.aLo[j] = (scratch.aLo[j] + pLo).nextDown()
                scratch.aHi[j] = (scratch.aHi[j] + pHi).nextUp()
            }
        }
    }
    charge(visited + scratch.activeRows.size)
    return true
}

// Populates slack shift sides for every active row. Returns `1` when negating `rho` reduces negative non-fixed
// slack weights, `0` otherwise, or `-1` when any slack has inconsistent or absent finite bounds.
@Suppress("CyclomaticComplexMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun prepareSlackShifts(
    model: LpModel,
    basis: Basis,
    primal: DoubleArray,
    rho: DoubleArray,
    csr: MixedRowIndex,
    scratch: MixedNumericalScratch,
): Int {
    var negPos = 0
    var negNeg = 0
    for (idx in 0 until scratch.activeRows.size) {
        val r = scratch.activeRows[idx]
        val sc = model.slackCol(r)
        val hasLo = model.hasFiniteLower(sc)
        val hasHi = model.hasFiniteUpper(sc)
        val lo = if (hasLo) model.lowerD(sc) else Double.NEGATIVE_INFINITY
        val hi = if (hasHi) model.upperD(sc) else Double.POSITIVE_INFINITY
        if (hasLo && hasHi && lo > hi) return -1
        if (hasLo && hasHi && lo == hi) {
            scratch.slackFixed[r] = true
            scratch.slackSeat[r] = lo
            scratch.slackShiftUpper[r] = false
            continue
        }
        scratch.slackFixed[r] = false
        val useUpper = when {
            basis.status[sc] == VarStatus.AT_UPPER && hasHi -> true
            basis.status[sc] == VarStatus.AT_LOWER && hasLo -> false
            hasLo && hasHi -> {
                var rowAct = 0.0
                for (k in csr.rowPtr[r] until csr.rowPtr[r + 1]) {
                    rowAct += csr.values[k] * primal[csr.colIdx[k]]
                }
                val sVal = model.rhsD(r) - rowAct
                abs(hi - sVal) < abs(sVal - lo)
            }
            hasHi -> true
            hasLo -> false
            else -> return -1
        }
        scratch.slackShiftUpper[r] = useUpper
        scratch.slackSeat[r] = if (useUpper) hi else lo
        val effW = if (useUpper) -rho[r] else rho[r]
        if (effW < 0.0) negPos++ else if (effW > 0.0) negNeg++
    }
    return if (negNeg < negPos) 1 else 0
}

// Shifts every touched structural column and active slack to nonnegative `z >= 0`; returns `Double.NaN` on failure.
@Suppress("CyclomaticComplexMethod", "ReturnCount")
private fun shiftTouchedColumns(
    model: LpModel,
    basis: Basis,
    primal: DoubleArray,
    rho: DoubleArray,
    scratch: MixedNumericalScratch,
): Double {
    var shiftedRhs = scratch.bHi
    for (idx in 0 until scratch.touchedCols.size) {
        val j = scratch.touchedCols[idx]
        if (!shiftColumn(model, basis, primal, j, scratch)) return Double.NaN
        if (scratch.colFreeInt[j]) {
            if (scratch.aLo[j] != scratch.aHi[j] || scratch.aLo[j] != floor(scratch.aLo[j])) return Double.NaN
            scratch.shiftedCoeff[j] = scratch.aLo[j]
            continue
        }
        val seat = scratch.shiftSeat[j]
        if (seat != 0.0) {
            val p1 = (scratch.aLo[j] * seat).nextDown()
            val p2 = (scratch.aHi[j] * seat).nextDown()
            shiftedRhs = (shiftedRhs - minOf(p1, p2)).nextUp()
        }
        scratch.shiftedCoeff[j] = when {
            scratch.colFixed[j] -> 0.0
            scratch.shiftUpper[j] -> -scratch.aHi[j]
            else -> scratch.aLo[j]
        }
        if (!shiftedRhs.isFinite() || !scratch.shiftedCoeff[j].isFinite()) return Double.NaN
    }
    for (idx in 0 until scratch.activeRows.size) {
        val r = scratch.activeRows[idx]
        val seat = scratch.slackSeat[r]
        if (seat != 0.0) {
            shiftedRhs = minusProductUp(shiftedRhs, rho[r], seat)
            if (!shiftedRhs.isFinite()) return Double.NaN
        }
    }
    return shiftedRhs
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun deriveNumericalGmiCut(
    model: LpModel,
    basis: Basis,
    primal: DoubleArray,
    bvar: Int,
    rho: DoubleArray,
    csr: MixedRowIndex,
    scratch: MixedNumericalScratch,
    basicSlotOf: IntArray,
    globalBoundsOnly: Boolean,
    minEfficacy: Double,
    charge: (Long) -> Unit,
    solveDelta: ((IntArray, DoubleArray, Int, DoubleArray) -> Boolean)? = null,
): ModelCut? {
    val m = model.m
    try {
        if (!accumulateTableauEnclosures(model, rho, csr, scratch, charge)) return null
        if (!scratch.touched[bvar]) return null
        val bMid = 0.5 * (scratch.aLo[bvar] + scratch.aHi[bvar])
        if (!bMid.isFinite() || abs(bMid - 1.0) > TABLEAU_BASIC_RESIDUAL_LIMIT) return null

        // Choose orientation σ ∈ {+1, -1} minimizing non-fixed slacks with negative shifted coefficients.
        val flipDecision = prepareSlackShifts(model, basis, primal, rho, csr, scratch)
        if (flipDecision < 0) return null
        val flipSign = flipDecision > 0
        if (flipSign) {
            for (idx in 0 until scratch.activeRows.size) {
                val r = scratch.activeRows[idx]
                rho[r] = -rho[r]
            }
            for (idx in 0 until scratch.touchedCols.size) {
                val j = scratch.touchedCols[idx]
                val oldLo = scratch.aLo[j]
                scratch.aLo[j] = -scratch.aHi[j]
                scratch.aHi[j] = -oldLo
            }
            val oldBLo = scratch.bLo
            scratch.bLo = -scratch.bHi
            scratch.bHi = -oldBLo
        }

        // Shift touched structural columns and active slacks to nonnegative z >= 0.
        var shiftedRhs = shiftTouchedColumns(model, basis, primal, rho, scratch)
        if (!shiftedRhs.isFinite()) return null

        // When an open-sided basic column (infinite span) cancels to zero mathematically, its directed enclosure
        // straddles zero and produces a tiny negative shifted coefficient that cannot be relaxed over a finite span.
        // Nudge `rho` via `Bᵀ·delta = d` so each such basic column moves strictly positive in shifted z-space, then
        // recompute all directed enclosures from scratch on the updated `rho` so soundness never relies on `delta`.
        if (solveDelta != null) {
            var nudgeCount = 0
            for (idx in 0 until scratch.touchedCols.size) {
                val j = scratch.touchedCols[idx]
                if (j == bvar || scratch.colFixed[j] || scratch.colFreeInt[j] || scratch.colSpan[j].isFinite()) {
                    continue
                }
                val sc = scratch.shiftedCoeff[j]
                if (sc >= 0.0 || sc <= -TABLEAU_CUT_MIN_COEFF) continue
                val slot = basicSlotOf[j]
                if (slot < 0) continue
                val err = maxOf(-sc, scratch.aHi[j] - scratch.aLo[j])
                val bump = (err * OPEN_COLUMN_NUDGE_FACTOR).coerceIn(OPEN_COLUMN_MIN_NUDGE, OPEN_COLUMN_MAX_NUDGE)
                scratch.nudgeSlots[nudgeCount] = slot
                scratch.nudgeValues[nudgeCount] = if (scratch.shiftUpper[j]) -bump else bump
                nudgeCount++
            }
            if (nudgeCount > 0 && solveDelta(scratch.nudgeSlots, scratch.nudgeValues, nudgeCount, scratch.deltaRho)) {
                var allFinite = true
                for (r in 0 until m) {
                    if (!(rho[r] + scratch.deltaRho[r]).isFinite()) {
                        allFinite = false
                        break
                    }
                }
                if (allFinite) {
                    for (r in 0 until m) rho[r] += scratch.deltaRho[r]
                    clearTouched(scratch)
                    if (!accumulateTableauEnclosures(model, rho, csr, scratch, charge)) return null
                    if (!scratch.touched[bvar]) return null
                    val expectedBasic = if (flipSign) -1.0 else 1.0
                    val nextMid = 0.5 * (scratch.aLo[bvar] + scratch.aHi[bvar])
                    if (!nextMid.isFinite() || abs(nextMid - expectedBasic) > TABLEAU_BASIC_RESIDUAL_LIMIT) {
                        return null
                    }
                    if (prepareSlackShifts(model, basis, primal, rho, csr, scratch) < 0) return null
                    shiftedRhs = shiftTouchedColumns(model, basis, primal, rho, scratch)
                    if (!shiftedRhs.isFinite()) return null
                }
            }
        }

        // Apply MIR rounding to Σ shiftedCoeff(j) z_j + Σ slackCoeff(r) z_{n+r} <= shiftedRhs.
        val rounding = NumericalRounding.of(shiftedRhs, TABLEAU_CUT_MAX_COEFF, TABLEAU_CUT_MIN_FRACTIONAL_PART)
            ?: return null
        for (idx in 0 until scratch.touchedCols.size) {
            val j = scratch.touchedCols[idx]
            val alpha = when {
                scratch.colFixed[j] -> 0.0
                scratch.colFreeInt[j] -> scratch.shiftedCoeff[j]
                else -> rounding.round(scratch.shiftedCoeff[j], integral = !model.colContinuous[j])
            }
            if (!alpha.isFinite()) return null
            scratch.gamma[j] = alpha
        }

        var rhsZ = rounding.rhs
        for (idx in 0 until scratch.activeRows.size) {
            val r = scratch.activeRows[idx]
            if (scratch.slackFixed[r]) {
                scratch.slackAlpha[r] = 0.0
                continue
            }
            val sCoeff = if (scratch.slackShiftUpper[r]) -rho[r] else rho[r]
            val sc = model.slackCol(r)
            val slackInt = csr.rowIntegral[r] &&
                (!model.hasFiniteLower(sc) || model.lowerD(sc) == floor(model.lowerD(sc))) &&
                (!model.hasFiniteUpper(sc) || model.upperD(sc) == floor(model.upperD(sc)))
            val alphaS = rounding.round(sCoeff, slackInt)
            if (!alphaS.isFinite()) return null
            scratch.slackAlpha[r] = alphaS
            if (alphaS == 0.0) continue

            // Back-substitute z_{n+r} into structural z-space.
            var bHatLo = model.rhsD(r)
            var bHatHi = bHatLo
            val start = csr.rowPtr[r]
            val end = csr.rowPtr[r + 1]
            for (k in start until end) {
                val j = csr.colIdx[k]
                if (!scratch.touched[j]) {
                    scratch.touched[j] = true
                    scratch.touchedCols.add(j)
                    scratch.gamma[j] = 0.0
                    if (!shiftColumn(model, basis, primal, j, scratch)) return null
                }
                if (scratch.colFreeInt[j]) return null
                val seat = scratch.shiftSeat[j]
                if (seat != 0.0) {
                    val prod = csr.values[k] * seat
                    if (!prod.isFinite()) return null
                    bHatLo = (bHatLo - prod.nextUp()).nextDown()
                    bHatHi = (bHatHi - prod.nextDown()).nextUp()
                }
            }
            val sign: Double
            val constLo: Double
            val constHi: Double
            if (!scratch.slackShiftUpper[r]) {
                val loS = scratch.slackSeat[r]
                sign = -1.0
                constLo = (bHatLo - loS).nextDown()
                constHi = (bHatHi - loS).nextUp()
            } else {
                val hiS = scratch.slackSeat[r]
                sign = 1.0
                constLo = (hiS - bHatHi).nextDown()
                constHi = (hiS - bHatLo).nextUp()
            }
            val cProdLo = minOf((alphaS * constLo).nextDown(), (alphaS * constHi).nextDown())
            rhsZ = (rhsZ - cProdLo).nextUp()
            if (!rhsZ.isFinite()) return null
            for (k in start until end) {
                val j = csr.colIdx[k]
                if (scratch.colFixed[j]) continue
                val aHat = if (scratch.shiftUpper[j]) -csr.values[k] else csr.values[k]
                val termLo = (alphaS * (sign * aHat)).nextDown()
                scratch.gamma[j] = (scratch.gamma[j] + termLo).nextDown()
                if (!scratch.gamma[j].isFinite()) return null
            }
        }

        // Clean tiny coefficients in z-space and unshift back to x-space.
        var maxAbs = 0.0
        for (idx in 0 until scratch.touchedCols.size) {
            val j = scratch.touchedCols[idx]
            val g = scratch.gamma[j]
            if (!scratch.colFixed[j] && abs(g) >= TABLEAU_CUT_MIN_COEFF) {
                maxAbs = maxOf(maxAbs, abs(g))
            }
        }
        val openNegFloor = if (maxAbs > 0.0) {
            maxOf(
                TABLEAU_CUT_MIN_COEFF,
                (maxAbs / (TABLEAU_CUT_MAX_DYNAMISM * TABLEAU_CUT_OPEN_NEG_DYNAMISM_HEADROOM)).nextUp(),
            )
        } else {
            TABLEAU_CUT_MIN_COEFF
        }
        val cut = NumericalCutRow(rhsZ, primal, scratch.touchedCols.size)
        for (idx in 0 until scratch.touchedCols.size) {
            val j = scratch.touchedCols[idx]
            var g = scratch.gamma[j]
            if (scratch.colFixed[j] || g == 0.0) continue
            if (!scratch.colFreeInt[j] && g < 0.0 && g > -TABLEAU_CUT_MIN_COEFF &&
                !scratch.colSpan[j].isFinite() && openNegFloor <= TABLEAU_CUT_OPEN_NEG_WEAKEN_CAP
            ) {
                // Weakening a tiny negative coefficient on z >= 0 (making it more negative) soundly relaxes
                // `<= rhs` even when `z` has no finite upper bound, keeping cut dynamism within limits.
                g = -openNegFloor
            }
            val carried = if (scratch.colFreeInt[j]) {
                cut.add(j, g)
            } else {
                cut.addShifted(j, g, scratch.shiftUpper[j], scratch.shiftSeat[j], scratch.colSpan[j])
            }
            if (!carried) return null
        }
        return cut.finish(minEfficacy, globalBoundsOnly && scratch.allRowsGlobal)
    } finally {
        clearTouched(scratch)
    }
}

private fun clearTouched(scratch: MixedNumericalScratch) {
    for (idx in 0 until scratch.touchedCols.size) {
        val j = scratch.touchedCols[idx]
        scratch.touched[j] = false
        scratch.colShifted[j] = false
        scratch.colFixed[j] = false
        scratch.colFreeInt[j] = false
        scratch.gamma[j] = 0.0
    }
    scratch.touchedCols.clear()
}

private fun shiftColumn(
    model: LpModel,
    basis: Basis,
    primal: DoubleArray,
    j: Int,
    scratch: MixedNumericalScratch,
): Boolean {
    if (scratch.colShifted[j]) return true
    val isInt = !model.colContinuous[j]
    val hasLo = model.hasFiniteLower(j)
    val hasHi = model.hasFiniteUpper(j)
    val lo = if (hasLo) (if (isInt) ceil(model.lowerD(j)) else model.lowerD(j)) else Double.NEGATIVE_INFINITY
    val hi = if (hasHi) (if (isInt) floor(model.upperD(j)) else model.upperD(j)) else Double.POSITIVE_INFINITY
    if (hasLo && hasHi && lo > hi) return false
    scratch.colShifted[j] = true
    scratch.colSpan[j] = if (hasLo && hasHi) (hi - lo).nextUp() else Double.POSITIVE_INFINITY
    if (hasLo && hasHi && lo == hi) {
        scratch.colFixed[j] = true
        scratch.colFreeInt[j] = false
        scratch.shiftUpper[j] = false
        scratch.shiftSeat[j] = lo
        return true
    }
    scratch.colFixed[j] = false
    val useUpper = when {
        basis.status[j] == VarStatus.AT_UPPER && hasHi -> true
        basis.status[j] == VarStatus.AT_LOWER && hasLo -> false
        hasLo && hasHi -> abs(hi - primal[j]) < abs(primal[j] - lo)
        hasHi -> true
        hasLo -> false
        else -> {
            if (!isInt) return false
            scratch.colFreeInt[j] = true
            scratch.shiftUpper[j] = false
            scratch.shiftSeat[j] = 0.0
            return true
        }
    }
    scratch.colFreeInt[j] = false
    scratch.shiftUpper[j] = useUpper
    scratch.shiftSeat[j] = if (useUpper) hi else lo
    return true
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun deriveExactGmiCut(
    model: LpModel,
    exactModel: ExactLpModel,
    basis: Basis,
    primal: DoubleArray,
    bvar: Int,
    rho: DoubleArray,
    csr: MixedRowIndex,
    globalBoundsOnly: Boolean,
    minEfficacy: Double,
    maxExactBits: Int,
    charge: (Long) -> Unit,
): ModelCut? {
    val exactVals = csr.exactValues ?: return null
    val m = model.m
    val n = model.n
    val rounded = roundDuals(model, rho) ?: return null
    val scaleInv = BigFraction.ofLong(1L shl rounded.scaleBits).reciprocal()
    val activeRows = IntArrayList()
    val weights = Array<BigFraction?>(m) { null }
    var allRowsGlobal = true
    var aggRhs = BigFraction.ZERO
    for (r in 0 until m) {
        val wr = rounded.mult[r]
        if (wr == 0L || !csr.rowEligible[r]) continue
        val w = BigFraction.ofLong(wr) * scaleInv
        if (w.maxBitLength() > maxExactBits) return null
        activeRows.add(r)
        weights[r] = w
        if (!exactModel.row(r).global) allRowsGlobal = false
        aggRhs += w * exactModel.rhs(r).value
        if (aggRhs.maxBitLength() > maxExactBits) return null
    }
    if (activeRows.isEmpty()) return null

    val colCoeff = HashMap<Int, BigFraction>()
    var visited = 0L
    for (idx in 0 until activeRows.size) {
        val r = activeRows[idx]
        val w = checkNotNull(weights[r])
        val start = csr.rowPtr[r]
        val end = csr.rowPtr[r + 1]
        visited += (end - start)
        for (k in start until end) {
            val j = csr.colIdx[k]
            val next = (colCoeff[j] ?: BigFraction.ZERO) + w * exactVals[k]
            if (next.maxBitLength() > maxExactBits) return null
            colCoeff[j] = next
        }
    }
    charge(visited + activeRows.size)

    val bCoeff = colCoeff[bvar] ?: return null
    if (bCoeff.isZero) return null
    val bInv = bCoeff.reciprocal()
    if (bInv.maxBitLength() > maxExactBits) return null
    // Normalize so the basic column has coefficient 1 (keeps f0 matching primal[bvar]).
    if (bCoeff != BigFraction.ONE) {
        aggRhs *= bInv
        if (aggRhs.maxBitLength() > maxExactBits) return null
        for (idx in 0 until activeRows.size) {
            val r = activeRows[idx]
            val nextW = checkNotNull(weights[r]) * bInv
            if (nextW.maxBitLength() > maxExactBits) return null
            weights[r] = nextW
        }
        val keys = colCoeff.keys.toList()
        for (j in keys) {
            val nextC = checkNotNull(colCoeff[j]) * bInv
            if (nextC.maxBitLength() > maxExactBits) return null
            colCoeff[j] = nextC
        }
    }

    val shiftUpper = BooleanArray(n)
    val shiftSeat = Array<BigFraction?>(n) { null }
    val colFixed = BooleanArray(n)
    val colFreeInt = BooleanArray(n)
    val colShifted = BooleanArray(n)

    fun ensureExactShift(j: Int): Boolean {
        if (colShifted[j]) return true
        val spec = exactModel.column(j)
        val cb = spec.bounds
        if (cb.lower?.strict == true || cb.upper?.strict == true) return false
        val lo = spec.inwardLower()
        val hi = spec.inwardUpper()
        if (lo != null && hi != null && lo > hi) return false
        colShifted[j] = true
        if (lo != null && hi != null && lo == hi) {
            if (lo.maxBitLength() > maxExactBits) return false
            colFixed[j] = true
            shiftSeat[j] = lo
            return true
        }
        val useUpper = when {
            basis.status[j] == VarStatus.AT_UPPER && hi != null -> true
            basis.status[j] == VarStatus.AT_LOWER && lo != null -> false
            lo != null && hi != null -> abs(hi.toDouble() - primal[j]) < abs(primal[j] - lo.toDouble())
            hi != null -> true
            lo != null -> false
            else -> {
                if (!spec.integral) return false
                colFreeInt[j] = true
                return true
            }
        }
        val seat = if (useUpper) checkNotNull(hi) else checkNotNull(lo)
        if (seat.maxBitLength() > maxExactBits) return false
        shiftUpper[j] = useUpper
        shiftSeat[j] = seat
        return true
    }

    var shiftedRhs = aggRhs
    val shiftedCol = HashMap<Int, BigFraction>(colCoeff.size * 2)
    for ((j, a) in colCoeff) {
        if (a.isZero) continue
        if (!ensureExactShift(j)) return null
        if (colFreeInt[j]) {
            if (!a.isInteger) return null
            shiftedCol[j] = a
            continue
        }
        val seat = checkNotNull(shiftSeat[j])
        shiftedRhs -= a * seat
        if (shiftedRhs.maxBitLength() > maxExactBits) return null
        if (!colFixed[j]) {
            shiftedCol[j] = if (shiftUpper[j]) a.negated() else a
        }
    }

    val slackShiftUpper = BooleanArray(m)
    val slackSeat = Array<BigFraction?>(m) { null }
    val slackFixed = BooleanArray(m)
    for (idx in 0 until activeRows.size) {
        val r = activeRows[idx]
        val w = checkNotNull(weights[r])
        val sc = model.slackCol(r)
        val cb = exactModel.column(sc).bounds
        val lo = cb.lower?.number?.value
        val hi = cb.upper?.number?.value
        if (lo != null && hi != null && lo > hi) return null
        if (lo != null && hi != null && lo == hi) {
            slackFixed[r] = true
            slackSeat[r] = lo
            shiftedRhs -= w * lo
            if (shiftedRhs.maxBitLength() > maxExactBits) return null
            continue
        }
        val useUpper = when {
            basis.status[sc] == VarStatus.AT_UPPER && hi != null -> true
            basis.status[sc] == VarStatus.AT_LOWER && lo != null -> false
            lo != null && hi != null -> {
                var rowAct = 0.0
                for (k in csr.rowPtr[r] until csr.rowPtr[r + 1]) rowAct += csr.values[k] * primal[csr.colIdx[k]]
                val sVal = model.rhsD(r) - rowAct
                abs(hi.toDouble() - sVal) < abs(sVal - lo.toDouble())
            }
            hi != null -> true
            lo != null -> false
            else -> return null
        }
        val seat = if (useUpper) checkNotNull(hi) else checkNotNull(lo)
        if (seat.maxBitLength() > maxExactBits) return null
        slackShiftUpper[r] = useUpper
        slackSeat[r] = seat
        shiftedRhs -= w * seat
        if (shiftedRhs.maxBitLength() > maxExactBits) return null
    }

    val rounding = ExactRounding.of(shiftedRhs, maxExactBits) ?: return null

    val gamma = HashMap<Int, BigFraction>(shiftedCol.size * 2)
    for ((j, a) in shiftedCol) {
        val alpha = if (colFreeInt[j]) a else rounding.round(a, exactModel.column(j).integral) ?: return null
        if (!alpha.isZero) gamma[j] = alpha
    }

    var rhsZ = rounding.rhs
    for (idx in 0 until activeRows.size) {
        val r = activeRows[idx]
        if (slackFixed[r]) continue
        val w = checkNotNull(weights[r])
        val sCoeff = if (slackShiftUpper[r]) w.negated() else w
        val sc = model.slackCol(r)
        val cb = exactModel.column(sc).bounds
        val slackInt = csr.rowIntegral[r] &&
            (cb.lower == null || cb.lower.number.value.isInteger) &&
            (cb.upper == null || cb.upper.number.value.isInteger)
        val alphaS = rounding.round(sCoeff, slackInt) ?: return null
        if (alphaS.isZero) continue

        var bHat = exactModel.rhs(r).value
        val start = csr.rowPtr[r]
        val end = csr.rowPtr[r + 1]
        for (k in start until end) {
            val j = csr.colIdx[k]
            if (!ensureExactShift(j) || colFreeInt[j]) return null
            val seat = checkNotNull(shiftSeat[j])
            bHat -= exactVals[k] * seat
            if (bHat.maxBitLength() > maxExactBits) return null
        }
        val seatS = checkNotNull(slackSeat[r])
        val constPart = if (!slackShiftUpper[r]) bHat - seatS else seatS - bHat
        rhsZ -= alphaS * constPart
        if (rhsZ.maxBitLength() > maxExactBits) return null
        val sign = if (!slackShiftUpper[r]) -1 else 1
        for (k in start until end) {
            val j = csr.colIdx[k]
            if (colFixed[j]) continue
            val aHat = if (shiftUpper[j]) exactVals[k].negated() else exactVals[k]
            val term = if (sign < 0) (alphaS * aHat).negated() else alphaS * aHat
            val next = (gamma[j] ?: BigFraction.ZERO) + term
            if (next.maxBitLength() > maxExactBits) return null
            gamma[j] = next
        }
    }

    val cut = ExactCutRow(rhsZ, primal, maxExactBits)
    for ((j, g) in gamma) {
        if (colFixed[j]) continue
        if (!cut.addShifted(j, g, shiftUpper[j], shiftSeat[j] ?: BigFraction.ZERO)) return null
    }
    return cut.finish(minEfficacy, globalBoundsOnly && allRowsGlobal)
}
