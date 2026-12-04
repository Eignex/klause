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

internal fun repairCapacityCenterEqualities(
    source: SourceProofContext,
    sample: Sample,
    funding: SourceLpFunding,
    control: ExecutionControl,
    arithmetic: CapacityClosureArithmetic,
    observe: (String, Long) -> Unit,
    borrowPairs: Boolean = false,
    allowFreeAxes: Boolean = false,
): Sample? {
    val exact = requireNotNull(sample.exactReals)
    if (control() || !funding.reserveAllocation(512L + 128L * exact.size + 256L * source.premiseCount)) return null
    val real = exact.toMutableList()
    val fixed = BooleanArray(real.size)
    val equalities = linkedSetOf<SourceInequality>()
    val seen = if (borrowPairs) null else mutableSetOf<SourceInequality>()
    val solvedPremises = if (borrowPairs) mutableSetOf<String>() else null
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
            val negated = linkedMapOf<SourceCoordinate, BigFraction>()
            if (!row.forEachCoefficient { key, coefficient ->
                    if (control()) return@forEachCoefficient false
                    negated[key] = arithmetic.negate(coefficient)
                    true
                }
            ) return@allPremises false
            val opposite = SourceInequality(negated, arithmetic.negate(row.rhs))
            val visited = requireNotNull(seen)
            if (visited.add(row) && opposite in visited) equalities += opposite
        } else if (name.endsWith("/side/1")) {
            arithmetic.reserve(96L + 4L * name.length)
            val first = name.dropLast(1) + "0"
            val companion = source.premise(first)
            if (companion != null && companion.guardCount == 0 && companion.integerPinCount == 0 &&
                capacityOpposite(companion.inequality, row, arithmetic, control)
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
        arithmetic.reserve(128L + 72L * row.supportSize)
        val free = mutableListOf<Pair<Int, BigFraction>>()
        if (!row.forEachCoefficient { key, coefficient ->
                if (control()) return@forEachCoefficient false
                val id = key.id
                control.charge(8L)
                when (key.kind) {
                    SourceCoordinate.Kind.Boolean -> if (sample.boolValue(id)) {
                        rhs = arithmetic.subtract(rhs, coefficient)
                    }
                    SourceCoordinate.Kind.Integer -> rhs = arithmetic.subtract(rhs,
                        arithmetic.multiply(coefficient, BigFraction.of(sample.exactIntValue(id), BIG_ONE)))
                    SourceCoordinate.Kind.Real -> if (fixed[id]) rhs = arithmetic.subtract(rhs,
                        arithmetic.multiply(coefficient, real[id]))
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
            if (control()) return null
            scale = arithmetic.includeDenominator(scale, coefficient.den)
        }
        arithmetic.reserve(160L + 24L * free.size)
        val values = Array(free.size) { index -> arithmetic.scaleToInteger(free[index].second, scale) }
        rows += SparseIntRow(IntArray(free.size) { free[it].first }, values)
        right += arithmetic.scaleToInteger(rhs, scale)
    }
    if (rows.isEmpty() || control()) return null
    val entries = rows.size.toLong() * unresolved.size
    arithmetic.reserve(512L + 96L * (rows.size.toLong() + unresolved.size))
    observe("ActiveEqualityRows", rows.size.toLong())
    val upperEntries = entries.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
    val reduction = bareissEchelon(rows, unresolved.size, right.toTypedArray(), control,
        EchelonLimits(unresolved.size, upperEntries, CAPACITY_RECOVERY_BITS), arithmetic::admitCombination)
    observe("ActiveEqualityPivots", reduction.pivots.size.toLong())
    if (reduction.inconsistent || reduction.pivots.isEmpty() || control()) {
        observe(if (reduction.inconsistent) "ActiveEqualityInconsistent" else "ActiveEqualityUnavailable", 1L)
        return null
    }
    val freeDimension = unresolved.size - reduction.pivots.size
    observe("ActiveEqualityFreeDimension", freeDimension.toLong())
    if (freeDimension == 0 || freeDimension != 1 && !allowFreeAxes) return null
    val pivots = reduction.pivots.toSet()
    fun solveAxis(parameter: Int): Sample? {
        arithmetic.reserve(256L + 88L * real.size)
        control.charge(1L + real.size)
        val candidate = real.toMutableList()
        val preferred = candidate[parameter]
        candidate[parameter] = BigFraction.ZERO
        val slope = MutableList(real.size) { if (it == parameter) BigFraction.ONE else BigFraction.ZERO }
        for (index in reduction.rows.indices.reversed()) {
            if (control()) return null
            val row = reduction.rows[index]
            var rhs = BigFraction.of(reduction.rhs[index], BIG_ONE)
            var derivative = BigFraction.ZERO
            for (entry in 1 until row.index.size) {
                if (control()) return null
                val realId = unresolved[row.index[entry]]
                val coefficient = BigFraction.of(row.value[entry], BIG_ONE)
                rhs = arithmetic.subtract(rhs, arithmetic.multiply(coefficient, candidate[realId]))
                derivative = arithmetic.subtract(derivative, arithmetic.multiply(coefficient, slope[realId]))
            }
            val realId = unresolved[reduction.pivots[index]]
            val pivot = BigFraction.of(row.value[0], BIG_ONE)
            candidate[realId] = arithmetic.divide(rhs, pivot)
            slope[realId] = arithmetic.divide(derivative, pivot)
        }
        val intervalWork = funding.spent
        val value = try {
            chooseCapacityCenterParameter(source, sample, candidate, slope, preferred, solvedPremises, control,
                arithmetic, observe)
        } finally {
            observe("EqualityIntervalWork", funding.spent - intervalWork)
        } ?: return null
        for (index in candidate.indices) {
            if (control()) return null
            candidate[index] = arithmetic.add(candidate[index], arithmetic.multiply(value, slope[index]))
        }
        val approx = DoubleArray(candidate.size) { arithmetic.rounded(candidate[it]) }
        if (control() || approx.any { !it.isFinite() }) return null
        return sample.copy(reals = approx, exactReals = candidate)
    }
    for (columnId in unresolved.indices) {
        if (control()) return null
        control.charge(1L)
        if (columnId in pivots) continue
        observe("EqualityAxesTried", 1L)
        solveAxis(unresolved[columnId])?.let { return it }
    }
    return null
}

internal fun capacityOpposite(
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

private fun chooseCapacityCenterParameter(
    source: SourceProofContext,
    sample: Sample,
    constant: List<BigFraction>,
    slope: List<BigFraction>,
    preferred: BigFraction,
    solvedPremises: Set<String>?,
    control: ExecutionControl,
    arithmetic: CapacityClosureArithmetic,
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
                    SourceCoordinate.Kind.Boolean -> if (sample.boolValue(id)) {
                        available = arithmetic.subtract(available, coefficient)
                    }
                    SourceCoordinate.Kind.Integer -> available = arithmetic.subtract(available,
                        arithmetic.multiply(coefficient, BigFraction.of(sample.exactIntValue(id), BIG_ONE)))
                    SourceCoordinate.Kind.Real -> {
                        available = arithmetic.subtract(available, arithmetic.multiply(coefficient, constant[id]))
                        derivative = arithmetic.add(derivative, arithmetic.multiply(coefficient, slope[id]))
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
            val bound = arithmetic.divide(available, derivative)
            if (derivative.signum() > 0) {
                if (upper?.let { arithmetic.compare(bound, it) < 0 } != false) upper = bound
            } else if (lower?.let { arithmetic.compare(bound, it) > 0 } != false) lower = bound
        }
        true
    }
    if (!checked || control()) return null
    if (lower != null && upper != null && arithmetic.compare(lower, upper) > 0) {
        observe("ActiveEqualityIntervalEmpty", 1L)
        return null
    }
    observe("ActiveEqualityIntervalReady", 1L)
    var preferredValue = preferred
    if (lower != null && arithmetic.compare(preferredValue, lower) < 0) preferredValue = lower
    if (upper != null && arithmetic.compare(preferredValue, upper) > 0) preferredValue = upper
    var direction = BigFraction.ZERO
    for ((coordinate, coefficient) in source.objective) {
        if (control()) return null
        if (coordinate.kind == SourceCoordinate.Kind.Real) {
            direction = arithmetic.add(direction, arithmetic.multiply(coefficient, slope[coordinate.id]))
        }
    }
    return when {
        direction > BigFraction.ZERO -> lower ?: preferredValue
        direction < BigFraction.ZERO -> upper ?: preferredValue
        else -> preferredValue
    }
}
