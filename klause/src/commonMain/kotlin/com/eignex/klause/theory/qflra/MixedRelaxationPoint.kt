package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

// Solve the rows that are tight at the float optimum and keep the point only if it satisfies every row exactly.
// Integrality is not required, so the point can be fractional. A null result proves nothing about the rows unless
// onContradiction received a combination of them that no point satisfies.
internal fun recoverRelaxationPoint(
    columns: Int,
    primal: DoubleArray,
    rows: List<ExactRationalInequality>,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)? = null,
    onContradiction: ((RefutedIntegerGuess) -> Unit)? = null,
): List<BigFraction>? {
    onStage?.invoke("RELAXATION_ATTEMPT")
    if (columns !in 1..MAX_REPAIR_COLUMNS || primal.size < columns) {
        onStage?.invoke("RELAXATION_LIMIT")
        return null
    }
    val work = MixedPointArithmetic(stop)
    val tight = collectTightEqualities(columns, primal, rows, work, stop) ?: return null
    val guess = ArrayList<BigFraction>(columns)
    for (column in 0 until columns) {
        stop.charge(1L)
        if (stop()) return null
        guess += reconstructRational(primal[column], onStep = { stop.charge(1L) })?.let {
            BigFraction.of(it.numerator, it.denominator)
        } ?: BigFraction.ofDouble(primal[column]) ?: return null
    }
    val elimination = EqualityElimination(columns, work, stop)
    val eliminator = SparseEqualityEliminator(elimination, work, SparseEliminationBudget(stop, onStage), stop, null)
    for (equality in tight) {
        when (eliminator.eliminate(equality)) {
            EliminationOutcome.PIVOT, EliminationOutcome.REDUNDANT -> Unit

            // Float tolerances hide a contradiction smaller than they are. Rows that contradict each other only when
            // forced tight have no positive combination; the last one was nearly tight and the full check decides.
            EliminationOutcome.FALSE -> {
                val reversed = eliminator.bound > BigFraction.ZERO
                val contradiction = elimination.combine(equality, reversed, eliminator.steps)
                    ?.let { refuteIntegerGuess(it, rows, columns, emptyList(), work) }
                if (contradiction != null) {
                    onStage?.invoke("RELAXATION_CONTRADICTION")
                    onContradiction?.invoke(contradiction)
                    return null
                }
            }

            EliminationOutcome.DECLINED -> {
                onStage?.invoke("RELAXATION_DECLINED")
                return null
            }
        }
    }
    val point = MixedEqualityRepair(elimination, stop, null, null).point(guess)
    stop.charge(rows.sumOf { it.columns.size.toLong() + 1L })
    if (point == null || stop() || !work.satisfies(point, rows)) {
        onStage?.invoke("RELAXATION_REJECTED")
        return null
    }
    onStage?.invoke("RELAXATION_POINT")
    return point
}

private fun collectTightEqualities(
    columns: Int,
    primal: DoubleArray,
    rows: List<ExactRationalInequality>,
    work: MixedPointArithmetic,
    stop: ExecutionControl,
): List<PairedEquality>? {
    val seen = HashMap<MixedEqualityKey, TightEquality>()
    val tight = ArrayList<TightEquality>()
    for ((index, row) in rows.withIndex()) {
        stop.charge(4L * row.columns.size + 3L)
        if (stop() || row.columns.any { it !in 0 until columns }) return null
        if (!row.coefficients.all(work::admitted) || !work.admitted(row.rhs)) return null
        if (row.strict) continue
        val rhs = row.rhs.toDouble()
        var slack = rhs
        var scale = abs(rhs)
        for (entry in row.columns.indices) {
            val term = row.coefficients[entry].toDouble() * primal[row.columns[entry]]
            slack -= term
            scale += abs(term)
        }
        // The float engine admits this slack on a seated row; large terms add their own rounding error.
        if (!slack.isFinite() || abs(slack) > TIGHT_ABSOLUTE + TIGHT_RELATIVE * scale) continue
        val reversed = row.isReversed() ?: continue
        val key = row.equalityKey(reversed)
        val entry = seen.getOrPut(key) { TightEquality(PairedEquality(key)).also { tight += it } }
        entry.equality.cite(index, reversed)
        entry.doubt = minOf(entry.doubt, if (abs(slack) <= SEATED_RELATIVE * scale) 0.0 else abs(slack))
    }
    stop.charge(tight.size.toLong() * sortLogWeight(tight.size) + 1L)
    if (stop()) return null
    // Stated equalities are tight at every point. A tiny coordinate also looks tight against its bound, so rows whose
    // slack is only rounding noise take pivots before rows the tolerance merely admits.
    tight.sortWith(compareBy({ !it.equality.paired }, { it.doubt }, { it.equality.key.terms.size }))
    return tight.map { it.equality }
}

private class TightEquality(val equality: PairedEquality) {
    var doubt = Double.POSITIVE_INFINITY
}

// The primal feasibility tolerance of the float simplex.
private const val TIGHT_ABSOLUTE = 1e-6
private const val TIGHT_RELATIVE = 1e-12
private const val SEATED_RELATIVE = 1e-9
