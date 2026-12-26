package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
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
    if (columns < 1 || primal.size < columns) {
        onStage?.invoke("RELAXATION_LIMIT")
        return null
    }
    val work = MixedPointArithmetic(stop)
    val tight = collectTightEqualities(columns, primal, rows, work, stop) ?: return null
    val guess = ArrayList<BigFraction>()
    for (column in 0 until columns) {
        if (stop.stoppedAfter()) return null
        guess += reconstructRational(primal[column], onStep = { stop.charge(1L) })?.let {
            BigFraction.of(it.numerator, it.denominator)
        } ?: BigFraction.ofDouble(primal[column]) ?: return null
    }
    val elimination = eliminateTight(columns, tight, rows, work, stop, onStage, onContradiction) ?: return null
    val point = MixedEqualityRepair(elimination, stop, null, null).point(guess)
    if (point == null || stop() || !work.satisfies(point, rows)) {
        onStage?.invoke("RELAXATION_REJECTED")
        return null
    }
    onStage?.invoke("RELAXATION_POINT")
    return point
}

// Float tolerances admit more tight rows than can meet in one point. A row the pivots contradict is skipped when their
// solution satisfies it. Otherwise it either completes a positive combination, which refutes the rows, or replaces a
// pivot that has the wrong sign in that combination, as a dual simplex step would.
private fun eliminateTight(
    columns: Int,
    tight: MutableList<PairedEquality>,
    rows: List<ExactRationalInequality>,
    work: MixedPointArithmetic,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)?,
    onContradiction: ((RefutedIntegerGuess) -> Unit)?,
): EqualityElimination? {
    val stated = tight.count { it.paired }
    while (true) {
        if (stop.stoppedAfter(columns.toLong() + tight.size + 1L)) {
            onStage?.invoke("RELAXATION_DECLINED")
            return null
        }
        val elimination = EqualityElimination(columns, work, stop)
        val eliminator = SparseEqualityEliminator(elimination, work, stop, null)
        var exchange: Pair<PairedEquality, PairedEquality>? = null
        for (equality in tight) {
            val result = eliminator.eliminate(equality)
            if (result == EliminationOutcome.DECLINED) {
                onStage?.invoke("RELAXATION_DECLINED")
                return null
            }
            if (result != EliminationOutcome.FALSE) continue
            val reversed = eliminator.bound > BigFraction.ZERO
            val combination = elimination.combine(equality, reversed, eliminator.steps)
            val contradiction = combination?.let { refuteIntegerGuess(it, rows, columns, emptyList(), work) }
            if (contradiction != null) {
                onStage?.invoke("RELAXATION_CONTRADICTION")
                onContradiction?.invoke(contradiction)
                return null
            }
            if (stop()) {
                onStage?.invoke("RELAXATION_DECLINED")
                return null
            }
            // A stated equality has both signs, so blocking on one means combination stopped or overflowed.
            exchange = elimination.blocking?.takeUnless { it.paired }?.let { it to equality } ?: continue
            break
        }
        val (leaving, entering) = exchange ?: return elimination
        onStage?.invoke("RELAXATION_EXCHANGE")
        tight.remove(entering)
        tight.remove(leaving)
        tight.add(stated, entering)
    }
}

private fun collectTightEqualities(
    columns: Int,
    primal: DoubleArray,
    rows: List<ExactRationalInequality>,
    work: MixedPointArithmetic,
    stop: ExecutionControl,
): MutableList<PairedEquality>? {
    val seen = HashMap<MixedEqualityKey, TightEquality>()
    val tight = ArrayList<TightEquality>()
    for ((index, row) in rows.withIndex()) {
        if (stop.stoppedAfter(4L * row.columns.size + 3L) || row.columns.any { it !in 0 until columns }) return null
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
        if (!slack.isFinite() || abs(slack) > TIGHT_ROW_ABSOLUTE + TIGHT_ROW_RELATIVE * scale) continue
        val reversed = row.isReversed() ?: continue
        val key = row.equalityKey(reversed)
        val entry = seen.getOrPut(key) { TightEquality(PairedEquality(key)).also { tight += it } }
        entry.equality.cite(index, reversed)
        entry.doubt = minOf(entry.doubt, if (abs(slack) <= SEATED_ROW_RELATIVE * scale) 0.0 else abs(slack))
    }
    if (stop.stoppedAfter(tight.size.toLong() * sortLogWeight(tight.size) + 1L)) return null
    // Stated equalities are tight at every point. A tiny coordinate also looks tight against its bound, so rows whose
    // slack is only rounding noise take pivots before rows the tolerance merely admits.
    tight.sortWith(compareBy({ !it.equality.paired }, { it.doubt }, { it.equality.key.terms.size }))
    return tight.mapTo(ArrayList(tight.size)) { it.equality }
}

private class TightEquality(val equality: PairedEquality) {
    var doubt = Double.POSITIVE_INFINITY
}
