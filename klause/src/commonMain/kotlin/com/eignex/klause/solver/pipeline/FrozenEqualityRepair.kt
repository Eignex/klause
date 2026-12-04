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
    interval: Boolean = false,
    borrowPairs: Boolean = false,
): Sample? {
    val real = requireNotNull(sample.exactReals).toMutableList()
    if (control() || !funding.reserveAllocation(512L + 128L * real.size + 256L * source.premiseCount)) return null
    val fixed = BooleanArray(real.size)
    val equalities = linkedSetOf<SourceInequality>()
    val seen = if (borrowPairs) null else mutableSetOf<SourceInequality>()
    val solvedPremises = if (borrowPairs) mutableSetOf<String>() else null
    val arithmetic = CapacityClosureArithmetic(funding, control)
    val intakeWork = funding.spent
    val intakeBytes = funding.allocated
    val captured = source.allPremises { name, premise ->
        if (control()) return@allPremises false
        val row = premise.inequality
        control.charge(6L)
        if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict) return@allPremises true
        val coordinate = row.singleCoordinate()
        if (coordinate?.kind == SourceCoordinate.Kind.Real) {
            val coefficient = checkNotNull(row.coefficient(coordinate))
            if (arithmetic.multiply(coefficient, real[coordinate.id]) == row.rhs) fixed[coordinate.id] = true
            return@allPremises true
        }
        if (solvedPremises == null) {
            arithmetic.reserve(128L + 192L * row.supportSize)
            control.charge(24L * row.supportSize)
            val opposite = SourceInequality(row.coefficients.mapValues { arithmetic.negate(it.value) },
                arithmetic.negate(row.rhs))
            val visited = requireNotNull(seen)
            if (visited.add(row) && opposite in visited) equalities += opposite
        } else if (name.endsWith("/side/1")) {
            arithmetic.reserve(96L + 4L * name.length)
            val first = name.dropLast(1) + "0"
            val companion = source.premise(first)
            if (companion != null && companion.guardCount == 0 && companion.integerPinCount == 0 &&
                frozenOpposite(companion.inequality, row, arithmetic, control)
            ) {
                arithmetic.reserve(128L)
                equalities += companion.inequality
                solvedPremises += first
                solvedPremises += name
            }
        }
        true
    }
    observe("EqualityIntakeWork", funding.spent - intakeWork)
    observe("EqualityIntakeAllocation", funding.allocated - intakeBytes)
    observe("TrackedEqualitySides", solvedPremises?.size?.toLong() ?: 0L)
    if (!captured || control()) return null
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
    val freeDimension = unresolved.size - reduction.pivots.size
    observe("ActiveEqualityFreeDimension", freeDimension.toLong())
    val parameter = if (interval && freeDimension == 1) {
        val pivots = reduction.pivots.toSet()
        unresolved[unresolved.indices.single { it !in pivots }]
    } else null
    val preferred = parameter?.let(real::get)
    val slope = parameter?.let { id ->
        if (!funding.reserveAllocation(64L * real.size)) return null
        real[id] = BigFraction.ZERO
        MutableList(real.size) { column -> if (column == id) BigFraction.ONE else BigFraction.ZERO }
    }
    for (index in reduction.rows.indices.reversed()) {
        if (control()) return null
        val row = reduction.rows[index]
        var rhs = BigFraction.of(reduction.rhs[index], BIG_ONE)
        var derivative = BigFraction.ZERO
        for (entry in 1 until row.index.size) {
            if (control()) return null
            control.charge(8L)
            val realId = unresolved[row.index[entry]]
            val coefficient = BigFraction.of(row.value[entry], BIG_ONE)
            rhs -= coefficient * real[realId]
            if (slope != null) {
                control.charge(8L)
                derivative -= coefficient * slope[realId]
            }
        }
        val realId = unresolved[reduction.pivots[index]]
        val inverse = BigFraction.of(row.value[0], BIG_ONE).reciprocal()
        real[realId] = rhs * inverse
        if (slope != null) slope[realId] = derivative * inverse
    }
    if (slope != null) {
        val intervalWork = funding.spent
        val value = try {
            chooseFrozenParameter(source, sample, real, slope, requireNotNull(preferred), solvedPremises, control,
                observe)
        } finally {
            observe("EqualityIntervalWork", funding.spent - intervalWork)
        } ?: return null
        for (index in real.indices) {
            if (control()) return null
            control.charge(4L)
            real[index] += value * slope[index]
        }
    }
    val approx = DoubleArray(real.size) { real[it].toDouble() }
    if (control() || approx.any { !it.isFinite() }) return null
    return sample.copy(reals = approx, exactReals = real)
}

private fun frozenOpposite(
    left: SourceInequality,
    right: SourceInequality,
    arithmetic: CapacityClosureArithmetic,
    control: ExecutionControl,
): Boolean {
    if (left.strict || left.supportSize != right.supportSize || left.rhs != arithmetic.negate(right.rhs)) return false
    return right.forEachCoefficient { key, coefficient ->
        if (control()) return@forEachCoefficient false
        control.charge(4L)
        left.coefficient(key) == arithmetic.negate(coefficient)
    }
}

private fun chooseFrozenParameter(
    source: SourceProofContext,
    sample: Sample,
    constant: List<BigFraction>,
    slope: List<BigFraction>,
    preferred: BigFraction,
    solvedPremises: Set<String>?,
    control: ExecutionControl,
    observe: (String, Long) -> Unit,
): BigFraction? {
    if (source.scope.condition.coordinateRestrictionCount != 0L || source.scope.condition.hasIntegerRows) return null
    var lower: BigFraction? = null
    var upper: BigFraction? = null
    val checked = source.allPremises { name, premise ->
        if (control()) return@allPremises false
        if (solvedPremises != null) {
            control.charge(4L)
            if (name in solvedPremises) {
                observe("EqualityIntervalBorrowedSides", 1L)
                return@allPremises true
            }
        }
        if (premise.guards.any { (id, value) -> sample.boolValue(id) != value } ||
            premise.integerPins.any { (coordinate, value) ->
                BigFraction.of(sample.exactIntValue(coordinate.id), BIG_ONE) != value
            }
        ) return@allPremises true
        val row = premise.inequality
        if (row.strict) return@allPremises false
        var available = row.rhs
        var derivative = BigFraction.ZERO
        if (!row.forEachCoefficient { key, coefficient ->
                if (control()) return@forEachCoefficient false
                control.charge(12L)
                val id = key.id
                when (key.kind) {
                    SourceCoordinate.Kind.Boolean -> if (sample.boolValue(id)) available -= coefficient
                    SourceCoordinate.Kind.Integer -> available -= coefficient *
                        BigFraction.of(sample.exactIntValue(id), BIG_ONE)
                    SourceCoordinate.Kind.Real -> {
                        available -= coefficient * constant[id]
                        derivative += coefficient * slope[id]
                    }
                }
                true
            }
        ) return@allPremises false
        if (derivative.isZero) {
            if (available < BigFraction.ZERO) {
                observe("ActiveEqualityIntervalConstantConflict", 1L)
                return@allPremises false
            }
        } else {
            val bound = available * derivative.reciprocal()
            if (derivative > BigFraction.ZERO) {
                if (upper?.let { bound < it } != false) upper = bound
            } else if (lower?.let { bound > it } != false) lower = bound
        }
        true
    }
    if (!checked || control()) return null
    if (lower != null && upper != null && lower > upper) {
        observe("ActiveEqualityIntervalEmpty", 1L)
        return null
    }
    observe("ActiveEqualityIntervalReady", 1L)
    var preferredValue = preferred
    if (lower != null && preferredValue < lower) preferredValue = lower
    if (upper != null && preferredValue > upper) preferredValue = upper
    var direction = BigFraction.ZERO
    for ((coordinate, coefficient) in source.objective) {
        if (control()) return null
        if (coordinate.kind == SourceCoordinate.Kind.Real) direction += coefficient * slope[coordinate.id]
    }
    return when {
        direction > BigFraction.ZERO -> lower ?: preferredValue
        direction < BigFraction.ZERO -> upper ?: preferredValue
        else -> preferredValue
    }
}
