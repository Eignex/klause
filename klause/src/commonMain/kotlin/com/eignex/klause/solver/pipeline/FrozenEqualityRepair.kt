package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.lattice.EchelonLimits
import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.bareissEchelon
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.times

internal fun repairFrozenEqualities(
    source: SourceProofContext,
    sample: Sample,
    funding: SourceLpFunding,
    control: ExecutionControl,
    observe: (String, Long) -> Unit,
): Sample? {
    val real = requireNotNull(sample.exactReals).toMutableList()
    if (control() || !funding.reserveAllocation(512L + 128L * real.size + 256L * source.premiseCount)) return null
    val fixed = BooleanArray(real.size)
    val equalities = linkedSetOf<SourceInequality>()
    val seen = mutableSetOf<SourceInequality>()
    for (premise in source.premises.values) {
        if (control()) return null
        val row = premise.inequality
        control.charge(6L + 24L * row.supportSize)
        if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict) continue
        val coordinate = row.singleCoordinate()
        if (coordinate?.kind == SourceCoordinate.Kind.Real) {
            val coefficient = checkNotNull(row.coefficient(coordinate))
            if (coefficient * real[coordinate.id] == row.rhs) fixed[coordinate.id] = true
            continue
        }
        val opposite = SourceInequality(row.coefficients.mapValues { it.value.negated() }, row.rhs.negated())
        if (seen.add(row) && opposite in seen) equalities += opposite
    }
    val objective = source.objective.keys.singleOrNull()?.takeIf {
        it.kind == SourceCoordinate.Kind.Real && !fixed[it.id]
    }?.id
    val unresolved = buildList {
        objective?.let(::add)
        for (id in real.indices) if (!fixed[id] && id != objective) add(id)
    }
    if (unresolved.isEmpty() || equalities.isEmpty()) return null
    val column = IntArray(real.size) { -1 }
    for ((index, id) in unresolved.withIndex()) column[id] = index
    observe("ActiveEqualityFixedReals", fixed.count { it }.toLong())
    observe("ActiveEqualityFreeReals", unresolved.size.toLong())

    val rows = mutableListOf<SparseIntRow>()
    val right = mutableListOf<BigInt>()
    for (row in equalities) {
        if (control()) return null
        var rhs = row.rhs
        val free = mutableListOf<Pair<Int, BigFraction>>()
        if (!row.forEachCoefficient { key, coefficient ->
                if (control()) return@forEachCoefficient false
                val id = key.id
                control.charge(8L)
                when (key.kind) {
                    SourceCoordinate.Kind.Boolean -> if (sample.boolValue(id)) rhs -= coefficient
                    SourceCoordinate.Kind.Integer -> rhs -= coefficient * BigFraction.of(sample.exactIntValue(id), BIG_ONE)
                    SourceCoordinate.Kind.Real -> if (fixed[id]) rhs -= coefficient * real[id]
                    else free += column[id] to coefficient
                }
                true
            }
        ) return null
        if (free.isEmpty()) {
            if (!rhs.isZero) {
                observe("ActiveEqualityFixedConflict", 1L)
                return null
            }
            continue
        }
        free.sortBy { it.first }
        var scale = rhs.den
        for ((_, coefficient) in free) {
            control.charge(8L)
            scale = scale / scale.gcd(coefficient.den) * coefficient.den
        }
        val values = Array(free.size) { index ->
            control.charge(8L)
            val term = free[index].second
            term.num * (scale / term.den)
        }
        rows += SparseIntRow(IntArray(free.size) { free[it].first }, values)
        right += rhs.num * (scale / rhs.den)
    }
    if (rows.isEmpty() || control()) return null
    val entries = rows.size.toLong() * unresolved.size
    if (!funding.reserveAllocation(128L * entries)) return null
    observe("ActiveEqualityRows", rows.size.toLong())
    val upperEntries = entries.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
    val reduction = bareissEchelon(rows, unresolved.size, right.toTypedArray(), control,
        EchelonLimits(unresolved.size, upperEntries, 4096))
    observe("ActiveEqualityPivots", reduction.pivots.size.toLong())
    if (reduction.inconsistent || reduction.pivots.isEmpty() || control()) {
        observe(if (reduction.inconsistent) "ActiveEqualityInconsistent" else "ActiveEqualityUnavailable", 1L)
        return null
    }
    for (index in reduction.rows.indices.reversed()) {
        if (control()) return null
        val row = reduction.rows[index]
        var rhs = BigFraction.of(reduction.rhs[index], BIG_ONE)
        for (entry in 1 until row.index.size) {
            if (control()) return null
            control.charge(8L)
            rhs -= BigFraction.of(row.value[entry], BIG_ONE) * real[unresolved[row.index[entry]]]
        }
        real[unresolved[reduction.pivots[index]]] = rhs * BigFraction.of(row.value[0], BIG_ONE).reciprocal()
    }
    val approx = DoubleArray(real.size) { real[it].toDouble() }
    if (control() || approx.any { !it.isFinite() }) return null
    return sample.copy(reals = approx, exactReals = real)
}
