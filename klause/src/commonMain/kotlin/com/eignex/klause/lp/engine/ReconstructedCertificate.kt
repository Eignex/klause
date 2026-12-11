package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ExactSimplexBound
import com.eignex.klause.simplex.exact.Frac128
import com.eignex.klause.simplex.exact.Frac128Ops
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.toLong
import com.eignex.util.numbers.toLongExact

private class ReconstructedPoint(
    val witness: ExactLpWitness,
    val coordinates: List<BigFraction>,
    val seats: FixedPointSeats? = null,
    val fixedCoordinates: List<Frac128>? = null,
)

internal class LpPointSideChecks {
    internal class CheckedPoint(
        val matrix: List<List<Pair<Int, BigFraction>>>,
        val rhs: List<BigFraction>,
        val bounds: List<ExactLpBounds>,
        val coordinates: List<Frac128>,
        val equalSides: ByteArray,
        val bits: Int,
    )

    private var checked: CheckedPoint? = null
    // A failed or cancelled comparison may write scratch without changing the last checked sides.
    private var scratch: ByteArray? = null

    fun previous(authority: ReconstructionAuthority): CheckedPoint? = checked?.takeIf {
        it.matrix === authority.matrix && it.rhs == authority.rhs && it.bits <= authority.meter.limits.maxBits
    }

    fun equalityScratch(size: Int): ByteArray? = scratch?.takeIf { it.size == size }

    fun remember(authority: ReconstructionAuthority, coordinates: List<Frac128>) {
        val meter = authority.meter
        val equalSides = equalityScratch(coordinates.size)
        val arrayBytes = 32L + coordinates.size
        if (equalSides == null) {
            if (meter.retainPointChecks(arrayBytes)) {
                scratch = ByteArray(coordinates.size)
                checked = null
            }
            return
        }
        val spare = checked?.equalSides?.takeIf { it.size == coordinates.size }
        if (!meter.retainPointChecks(64L + if (spare == null) arrayBytes else 0L)) return
        checked = CheckedPoint(
            authority.matrix, authority.rhs, authority.bounds, coordinates, equalSides, meter.spentBits,
        )
        scratch = spare ?: ByteArray(coordinates.size)
    }

    fun clear() {
        checked = null
        scratch = null
    }
}

private class FixedPointSeats {
    var columns = 0
        private set
    var matches = true
        private set

    fun check(status: VarStatus, bounds: ExactLpBounds, lowerEqual: Boolean, upperEqual: Boolean, zero: Boolean) {
        if (!matches) return
        columns++
        matches = when (status) {
            VarStatus.BASIC -> true
            VarStatus.AT_LOWER -> lowerEqual
            VarStatus.AT_UPPER -> upperEqual
            VarStatus.FIXED -> lowerEqual && bounds.fixed
            VarStatus.FREE -> bounds.lower == null && bounds.upper == null && zero
        }
    }
}
private class ReconstructedDual(
    val value: BigFraction,
    val reduced: List<BigFraction>,
    val selected: List<ExactSimplexBound>,
    val strict: Boolean,
)

private class FixedReconstructionVerifier(
    private val a: ReconstructionAuthority,
    private val meter: ReconstructionMeter,
    private val pointSideChecks: LpPointSideChecks? = null,
) {
    var pointRejection: LpPointRejection? = null
        private set

    private val ops = Frac128Ops()

    private fun checked(value: Frac128): Frac128 {
        if (ops.overflowed()) throw ReconstructionOverflow()
        return meter.fixed(value)
    }

    private fun from(value: BigFraction): Frac128 {
        val numeratorBits = meter.integerBits(value.num)
        val denominatorBits = meter.integerBits(value.den)
        if (numeratorBits > 127 || denominatorBits > 127) throw ReconstructionOverflow()
        if (ops.overflowed()) throw ReconstructionOverflow()
        meter.admitFixedBits(maxOf(numeratorBits, denominatorBits))
        if (denominatorBits == 1 && numeratorBits <= 1) {
            return when (value.signum()) {
                -1 -> Frac128.MINUS_ONE
                1 -> Frac128.ONE
                else -> Frac128.ZERO
            }
        }
        if (numeratorBits <= 63 && denominatorBits <= 63) {
            val numerator = value.num.toLong()
            return Frac128(if (numerator < 0L) -1L else 0L, numerator, 0L, value.den.toLong())
        }
        val magnitude = value.num.abs()
        val low = magnitude.toLong()
        val high = (magnitude shr 64).toLong()
        val negative = value.signum() < 0
        return Frac128(
            if (negative) high.inv() + if (low == 0L) 1L else 0L else high,
            if (negative) -low else low,
            (value.den shr 64).toLongExact(),
            value.den.toLong(),
        )
    }

    private fun big(value: Frac128): BigFraction {
        val signedLong = (value.nHi == 0L && value.nLo >= 0L) || (value.nHi == -1L && value.nLo < 0L)
        val fraction = if (signedLong && value.dHi == 0L && value.dLo == 1L) {
            when (value.nLo) {
                -1L -> BigFraction.MINUS_ONE
                1L -> BigFraction.ONE
                else -> BigFraction.ofLong(value.nLo)
            }
        } else if (signedLong && value.dHi == 0L && value.dLo > 0L) {
            BigFraction.of(bigIntOf(value.nLo), bigIntOf(value.dLo))
        } else {
            BigFraction.of(
                (bigIntOf(value.nHi) shl 64) + bigIntOf(value.nLo.toULong()),
                (bigIntOf(value.dHi) shl 64) + bigIntOf(value.dLo.toULong()),
            )
        }
        return meter.fraction(fraction)
    }

    private fun plus(x: Frac128, y: Frac128): Frac128 = checked(ops.plus(x, y))
    private fun minus(x: Frac128, y: Frac128): Frac128 = checked(ops.minus(x, y))
    private fun times(x: Frac128, y: Frac128): Frac128 = checked(ops.times(x, y))
    private fun reciprocal(x: Frac128): Frac128 = checked(ops.reciprocal(x))
    private fun sign(x: Frac128): Int {
        meter.step()
        return ops.signum(x)
    }
    private fun compare(x: Frac128, y: Frac128): Int = sign(minus(x, y))

    private fun compareBound(
        coordinate: Frac128,
        side: ExactLpSide,
        previous: ExactLpSide?,
        previousBits: Int,
        equal: Boolean,
        upper: Boolean,
    ): Int {
        if (previous === side || (previous != null && previous.strict == side.strict &&
                previous.number.value == side.number.value)
        ) {
            meter.useCheckedFixedComparison(previousBits)
            return if (equal) 0 else if (upper) -1 else 1
        }
        return compare(coordinate, from(side.number.value))
    }

    fun point(primal: List<BigFraction>, compact: Boolean, basis: Basis?): ReconstructedPoint? {
        meter.storage(a.size.toLong() * 32L)
        val x = primal.map { from(it) }.toMutableList()
        x.addAll(activities(x))
        var value = from(a.constant)
        val statuses = if (compact) basis?.status?.takeIf { it.size == x.size } else null
        val seats = if (compact) FixedPointSeats() else null
        val previous = pointSideChecks?.previous(a)
        val equalSides = pointSideChecks?.equalityScratch(x.size)
        for (j in x.indices) {
            val bounds = a.bounds[j]
            val prior = previous?.takeIf { x[j].sameFixedValue(it.coordinates[j]) }
            val priorBounds = prior?.bounds?.get(j)
            val priorEquality = prior?.equalSides?.get(j)?.toInt() ?: 0
            val priorBits = prior?.bits ?: 0
            var lowerEqual = false
            var upperEqual = false
            bounds.lower?.let {
                val compare = compareBound(
                    x[j], it, priorBounds?.lower, priorBits, equal = (priorEquality and 1) != 0, upper = false,
                )
                if (compare < 0 || (compare == 0 && it.strict)) {
                    pointRejection = classifyPointRejection(j, a.n, compare == 0 && it.strict)
                    return null
                }
                lowerEqual = compare == 0
            }
            bounds.upper?.let {
                val compare = compareBound(
                    x[j], it, priorBounds?.upper, priorBits, equal = (priorEquality and 2) != 0, upper = true,
                )
                if (compare > 0 || (compare == 0 && it.strict)) {
                    pointRejection = classifyPointRejection(j, a.n, compare == 0 && it.strict)
                    return null
                }
                upperEqual = compare == 0
            }
            if (equalSides != null) equalSides[j] = ((if (lowerEqual) 1 else 0) + (if (upperEqual) 2 else 0)).toByte()
            if (statuses != null) {
                checkNotNull(seats).check(statuses[j], bounds, lowerEqual, upperEqual, x[j].isZero)
            }
            if (a.costs[j].isZero) meter.step()
            else value = plus(value, times(from(a.costs[j]), x[j]))
        }
        val sourceObjective = plus(times(value, reciprocal(from(a.scale))), from(a.external))
        // The fixed conversion preserves the structural coordinates exactly.
        val coordinates = List(if (compact) a.n else x.size) { column ->
            if (column < primal.size) meter.fraction(primal[column]) else big(x[column])
        }
        if (compact) {
            // These logical coordinates have already been checked exactly and a point-only claim cannot consume them.
            for (column in a.n until x.size) {
                val logical = x[column]
                if (logical.isSignedWord()) meter.accountExportedInteger(logical.nLo)
                else big(logical)
            }
        }
        val sourcePrimal = List(a.n) {
            if (a.origins[it].isZero) {
                meter.step()
                coordinates[it]
            } else big(plus(x[it], from(a.origins[it])))
        }
        return ReconstructedPoint(a.witness(sourcePrimal, big(sourceObjective)), coordinates, seats,
            fixedCoordinates = x.takeIf { pointSideChecks != null })
    }

    private fun Frac128.sameFixedValue(other: Frac128): Boolean =
        this === other || (nHi == other.nHi && nLo == other.nLo && dHi == other.dHi && dLo == other.dLo)

    private fun activities(point: List<Frac128>): List<Frac128> {
        val slack = a.rhs.map { from(it) }.toMutableList()
        val useWords = meter.limits.maxBits >= Long.SIZE_BITS
        for (column in point.indices) {
            val value = point[column]
            val entries = a.matrix[column]
            if (value.isZero) {
                meter.step(entries.size.toLong())
                continue
            }
            val coordinate = if (useWords && value.isSignedWord()) value.nLo else null
            for ((row, coefficient) in entries) {
                val current = slack[row]
                val integral = if (coordinate != null && current.isSignedWord()) {
                    integralActivity(current.nLo, coefficient, coordinate)
                } else null
                slack[row] = integral ?: minus(current, times(from(coefficient), value))
            }
        }
        return slack
    }

    private fun integralActivity(current: Long, coefficient: BigFraction, coordinate: Long): Frac128? {
        val product = when {
            coefficient === BigFraction.ONE -> coordinate
            coefficient === BigFraction.MINUS_ONE -> {
                if (coordinate == Long.MIN_VALUE) return null
                -coordinate
            }

            else -> {
                if (coefficient.den != BIG_ONE || !coefficient.num.fitsLong()) return null
                mulExactOrNull(coefficient.num.toLongExact(), coordinate) ?: return null
            }
        }
        val activity = subExactOrNull(current, product) ?: return null
        meter.step(2L)
        meter.recordIntegralActivity(product, activity)
        return checked(ops.ofLong(activity))
    }

    private fun Frac128.isSignedWord(): Boolean = dHi == 0L && dLo == 1L && nHi == (nLo shr 63)

    fun dual(multipliers: List<BigFraction>, ray: Boolean): ReconstructedDual? {
        meter.storage((a.m.toLong() + a.size) * 48L)
        val y = multipliers.map { from(it) }
        var value = if (ray) from(BigFraction.ZERO) else from(a.constant)
        if (!a.hasOpenStructuralBounds) {
            for (i in y.indices) {
                if (y[i].isZero || a.rhs[i].isZero) meter.step()
                else value = plus(value, times(y[i], from(a.rhs[i])))
            }
        }
        val reduced = ArrayList<BigFraction>(a.size)
        val selected = ArrayList<ExactSimplexBound>()
        val selectedReduced = if (a.hasOpenStructuralBounds) {
            meter.storage(64L + a.size.toLong() * 8L)
            ArrayList<Frac128>(a.size)
        } else null
        var strict = false
        for (j in 0 until a.size) {
            var d = if (ray) from(BigFraction.ZERO) else from(a.costs[j])
            for ((row, coefficient) in a.matrix[j]) {
                if (y[row].isZero) meter.step() else d = minus(d, times(y[row], from(coefficient)))
            }
            val sign = sign(d)
            if (sign != 0) {
                val upper = sign < 0
                val side = (if (upper) a.bounds[j].upper else a.bounds[j].lower) ?: run {
                    meter.dualRejection = ReconstructionDualRejection(j, upper, big(d))
                    return null
                }
                if (selectedReduced == null) {
                    if (side.number.value.isZero) meter.step()
                    else value = plus(value, times(d, from(side.number.value)))
                } else selectedReduced += d
                selected += ExactSimplexBound(j, upper)
                strict = strict || side.strict
            }
            reduced += big(d)
        }
        if (selectedReduced != null) {
            for (i in y.indices) {
                if (y[i].isZero || a.rhs[i].isZero) meter.step()
                else value = plus(value, times(y[i], from(a.rhs[i])))
            }
            for (index in selected.indices) {
                meter.step()
                val cited = selected[index]
                val side = requireNotNull(
                    if (cited.upper) a.bounds[cited.column].upper else a.bounds[cited.column].lower,
                )
                if (side.number.value.isZero) meter.step()
                else value = plus(value, times(selectedReduced[index], from(side.number.value)))
            }
        }
        if (!ray) value = plus(times(value, reciprocal(from(a.scale))), from(a.external))
        return ReconstructedDual(big(value), reduced, selected.toList(), strict)
    }
}

private class BigReconstructionVerifier(
    private val a: ReconstructionAuthority,
    private val meter: ReconstructionMeter,
) {
    var pointRejection: LpPointRejection? = null
        private set

    private fun from(value: BigFraction): BigFraction = meter.fraction(value)
    private fun big(value: BigFraction): BigFraction = meter.fraction(value)
    private fun plus(x: BigFraction, y: BigFraction): BigFraction = meter.fraction(x + y)
    private fun minus(x: BigFraction, y: BigFraction): BigFraction = meter.fraction(x - y)
    private fun times(x: BigFraction, y: BigFraction): BigFraction = meter.fraction(x * y)
    private fun reciprocal(x: BigFraction): BigFraction = meter.fraction(x.reciprocal())
    private fun sign(x: BigFraction): Int {
        meter.step()
        return x.signum()
    }
    private fun compare(x: BigFraction, y: BigFraction): Int = sign(minus(x, y))

    fun point(primal: List<BigFraction>): ReconstructedPoint? {
        meter.storage(a.size.toLong() * 32L)
        val x = primal.map { from(it) }.toMutableList()
        val slack = a.rhs.map { from(it) }.toMutableList()
        for (j in 0 until a.n) {
            val value = x[j]
            val entries = a.matrix[j]
            if (value.isZero) meter.step(entries.size.toLong())
            else for ((row, coefficient) in entries) slack[row] = minus(slack[row], times(from(coefficient), value))
        }
        x.addAll(slack)
        var value = from(a.constant)
        for (j in x.indices) {
            val bounds = a.bounds[j]
            bounds.lower?.let {
                val compare = compare(x[j], from(it.number.value))
                if (compare < 0 || (compare == 0 && it.strict)) {
                    pointRejection = classifyPointRejection(j, a.n, compare == 0 && it.strict)
                    return null
                }
            }
            bounds.upper?.let {
                val compare = compare(x[j], from(it.number.value))
                if (compare > 0 || (compare == 0 && it.strict)) {
                    pointRejection = classifyPointRejection(j, a.n, compare == 0 && it.strict)
                    return null
                }
            }
            if (a.costs[j].isZero) meter.step()
            else value = plus(value, times(from(a.costs[j]), x[j]))
        }
        val sourceObjective = plus(times(value, reciprocal(from(a.scale))), from(a.external))
        val coordinates = x.map { big(it) }
        val sourcePrimal = List(a.n) {
            if (a.origins[it].isZero) {
                meter.step()
                coordinates[it]
            } else big(plus(x[it], from(a.origins[it])))
        }
        return ReconstructedPoint(a.witness(sourcePrimal, big(sourceObjective)), coordinates)
    }

    fun dual(multipliers: List<BigFraction>, ray: Boolean): ReconstructedDual? {
        meter.storage((a.m.toLong() + a.size) * 48L)
        val y = multipliers.map { from(it) }
        var value = if (ray) from(BigFraction.ZERO) else from(a.constant)
        if (!a.hasOpenStructuralBounds) {
            for (i in y.indices) {
                if (y[i].isZero || a.rhs[i].isZero) meter.step()
                else value = plus(value, times(y[i], from(a.rhs[i])))
            }
        }
        val reduced = ArrayList<BigFraction>(a.size)
        val selected = ArrayList<ExactSimplexBound>()
        var strict = false
        for (j in 0 until a.size) {
            var d = if (ray) from(BigFraction.ZERO) else from(a.costs[j])
            for ((row, coefficient) in a.matrix[j]) {
                if (y[row].isZero) meter.step() else d = minus(d, times(y[row], from(coefficient)))
            }
            val sign = sign(d)
            if (sign != 0) {
                val upper = sign < 0
                val side = (if (upper) a.bounds[j].upper else a.bounds[j].lower) ?: run {
                    meter.dualRejection = ReconstructionDualRejection(j, upper, big(d))
                    return null
                }
                if (!a.hasOpenStructuralBounds) {
                    if (side.number.value.isZero) meter.step()
                    else value = plus(value, times(d, from(side.number.value)))
                }
                selected += ExactSimplexBound(j, upper)
                strict = strict || side.strict
            }
            reduced += big(d)
        }
        if (a.hasOpenStructuralBounds) {
            for (i in y.indices) {
                if (y[i].isZero || a.rhs[i].isZero) meter.step()
                else value = plus(value, times(y[i], from(a.rhs[i])))
            }
            for (cited in selected) {
                meter.step()
                val side = requireNotNull(
                    if (cited.upper) a.bounds[cited.column].upper else a.bounds[cited.column].lower,
                )
                if (side.number.value.isZero) meter.step()
                else value = plus(value, times(reduced[cited.column], from(side.number.value)))
            }
        }
        if (!ray) value = plus(times(value, reciprocal(from(a.scale))), from(a.external))
        return ReconstructedDual(big(value), reduced, selected.toList(), strict)
    }
}

private fun classifyPointRejection(column: Int, structuralColumns: Int, strictEndpoint: Boolean): LpPointRejection =
    if (strictEndpoint) {
        if (column < structuralColumns) {
            LpPointRejection.STRICT_COLUMN_ENDPOINT
        } else {
            LpPointRejection.STRICT_LOGICAL_ENDPOINT
        }
    } else {
        if (column < structuralColumns) LpPointRejection.COLUMN_BOUND else LpPointRejection.LOGICAL_BOUND
    }

private class ReconstructionRun(
    private val a: ReconstructionAuthority, private val meter: ReconstructionMeter,
    private val compactBound: Boolean = false,
    private val compactPoint: Boolean = false,
    private val pointSideChecks: LpPointSideChecks? = null,
) {
    var pointRejection: LpPointRejection? = null
        private set
    var point: ReconstructedPoint? = null
    var bound: CertifiedLpBound? = null
    var dual: ReconstructedDual? = null
    var conflict: BigRationalConflict? = null
    var conflictSupport: LpExactSupport? = null
    var statusesMatch = false
    var complementary = false
    var boundUsesBasis = false
        private set

    fun point(candidate: List<BigFraction>, basis: Basis?) {
        meter.phase = ReconstructionPhase.POINT
        meter.pointChecks++
        val checked = try {
            val verifier = FixedReconstructionVerifier(a, meter, pointSideChecks)
            verifier.point(candidate, compactPoint, basis).also { pointRejection = verifier.pointRejection }
        } catch (_: ReconstructionOverflow) {
            meter.verificationRestarts++
            val verifier = BigReconstructionVerifier(a, meter)
            verifier.point(candidate).also { pointRejection = verifier.pointRejection }
        } ?: return
        val matches = checked.seats?.let { statusesMatch(it, basis) } ?: statusesMatch(checked.coordinates, basis)
        meter.step()
        meter.pointSuccesses++
        if (point == null || checked.witness.objective < requireNotNull(point).witness.objective) {
            point = checked
            statusesMatch = matches
        }
    }

    fun retainPointSides() {
        point?.fixedCoordinates?.let { pointSideChecks?.remember(a, it) }
    }

    fun dual(candidate: List<BigFraction>, ray: Boolean, usesBasis: Boolean = false, basis: Basis? = null) {
        meter.phase = if (ray) ReconstructionPhase.RAY else ReconstructionPhase.DUAL
        if (ray) meter.rayChecks++ else meter.dualChecks++
        val checked = verifyDual(candidate, ray) ?: run {
            if (usesBasis) meter.basisDualRejection = meter.dualRejection?.let {
                it.copy(basic = basis?.status?.get(it.column) == VarStatus.BASIC)
            }
            return
        }
        if (ray && !(checked.value.signum() > 0 || (checked.value.isZero && checked.strict))) return
        val support = if (compactBound) null else a.support(candidate, checked.selected)
        meter.storage((candidate.size.toLong() + checked.selected.size) * 32L)
        if (ray) {
            val rows = candidate.indices.filter { !candidate[it].isZero }
            // Conflict storage uses RHS below the box minimum, the opposite orientation to this ray.
            val proof = BigRationalConflict(
                rows.toIntArray(),
                rows.map { candidate[it].negated() },
                checked.selected.toList(),
            )
            meter.step()
            conflict = proof
            conflictSupport = support
            meter.raySuccesses++
        } else {
            meter.storage(candidate.size.toLong() * 8L)
            val proof = CertifiedLpBound(checked.value, support = support, dualMultipliers = candidate)
            meter.step()
            meter.dualSuccesses++
            if (bound == null || proof.value > requireNotNull(bound).value) {
                bound = proof
                dual = checked
                boundUsesBasis = usesBasis
            }
        }
    }

    private fun verifyDual(candidate: List<BigFraction>, ray: Boolean): ReconstructedDual? {
        if (compactBound) {
            check(!ray)
            try {
                return scaledProbeBound(a, candidate)?.let { ReconstructedDual(it, emptyList(), emptyList(), false) }
            } catch (stop: ReconstructionStop) {
                if (stop.reason != ReconstructionDecline.BITS) throw stop
                meter.verificationRestarts++
            }
        }
        return try {
            FixedReconstructionVerifier(a, meter).dual(candidate, ray)
        } catch (_: ReconstructionOverflow) {
            meter.verificationRestarts++
            BigReconstructionVerifier(a, meter).dual(candidate, ray)
        }
    }

    fun attained(): Boolean {
        val x = point ?: return false
        val y = dual ?: return false
        if (x.witness.objective != y.value) return false
        for (side in y.selected) {
            val endpoint = requireNotNull(if (side.upper) a.bounds[side.column].upper else a.bounds[side.column].lower)
            val movement = meter.fraction(x.coordinates[side.column] - endpoint.number.value)
            if (!meter.fraction(y.reduced[side.column] * movement).isZero) return false
        }
        complementary = true
        return true
    }

    fun seated(candidate: List<BigFraction>, basis: Basis?): List<BigFraction>? {
        if (!validHeadings(basis)) return null
        return candidate.mapIndexed { j, value ->
            endpoint(j, requireNotNull(basis).status[j]) ?: run {
                if (basis.status[j] == VarStatus.BASIC) value else return null
            }
        }
    }

    fun reconstructedSeated(candidate: List<BigFraction>, basis: Basis?, denominator: BigInt): List<BigFraction>? {
        val seated = seated(candidate, basis) ?: return null
        meter.storage(a.n.toLong() * 32L)
        val basics = (0 until a.n).filter { requireNotNull(basis).status[it] == VarStatus.BASIC }
        val parts = reconstructExactVector(basics.map { candidate[it] }, denominator, meter) ?: return null
        val result = seated.toMutableList()
        for (i in basics.indices) result[basics[i]] = parts[i]
        return result.toList()
    }

    fun basisDual(candidate: List<BigFraction>, basis: Basis): List<BigFraction>? {
        val before = meter.spentWork
        try {
            if (!validHeadings(basis)) return null
            meter.phase = ReconstructionPhase.BASIS
            val layout = try {
                LogicalBasisLayout.prepare(a.n, a.m, basis.basicVars, { a.matrix[it] },
                    { work, bytes ->
                        meter.step(work)
                        if (bytes > 0L) meter.storage(bytes)
                    },
                    { reason -> throw ReconstructionLayoutStop(reason) })
            } catch (stop: ReconstructionLayoutStop) {
                meter.basisRepair = ReconstructionBasisMetrics(decline = stop.reason.name)
                return null
            }
            return reconstructBasisDual(a, basis, layout, candidate, meter)
        } finally {
            meter.basisWork += meter.spentWork - before
        }
    }

    private fun validHeadings(basis: Basis?): Boolean {
        meter.step(a.size.toLong())
        if (basis == null || basis.status.size != a.size || basis.basicVars.size != a.m) return false
        meter.storage(a.size.toLong() * 16L)
        val basic = BooleanArray(a.size)
        for (column in basis.basicVars) {
            if (column !in basic.indices || basic[column]) return false
            basic[column] = true
        }
        return basic.indices.all { basic[it] == (basis.status[it] == VarStatus.BASIC) }
    }

    private fun statusesMatch(coordinates: List<BigFraction>, basis: Basis?): Boolean {
        if (!validHeadings(basis)) return false
        for (j in coordinates.indices) {
            meter.step()
            val status = requireNotNull(basis).status[j]
            if (status != VarStatus.BASIC && endpoint(j, status) != coordinates[j]) return false
        }
        return true
    }

    private fun statusesMatch(seats: FixedPointSeats, basis: Basis?): Boolean {
        if (!validHeadings(basis)) return false
        // Keep the bound-status admission in the same order as the materialized check.
        for (j in 0 until seats.columns) {
            meter.step()
            if (checkNotNull(basis).status[j] != VarStatus.BASIC) meter.step()
        }
        return seats.matches
    }

    private fun endpoint(j: Int, status: VarStatus): BigFraction? {
        meter.step()
        val b = a.bounds[j]
        return when (status) {
            VarStatus.AT_LOWER -> b.lower?.number?.value
            VarStatus.AT_UPPER -> b.upper?.number?.value
            VarStatus.FIXED -> if (b.fixed) b.lower?.number?.value else null
            VarStatus.FREE -> if (b.lower == null && b.upper == null) BigFraction.ZERO else null
            VarStatus.BASIC -> null
        }
    }
}

internal fun reconstructCertificate(
    model: LpModel,
    primal: DoubleArray? = null,
    duals: DoubleArray? = null,
    basis: Basis? = null,
    ray: DoubleArray? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ReconstructionLimits = ReconstructionLimits(),
    claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    pointSideChecks: LpPointSideChecks? = null,
): ReconstructedCertificate = reconstructCandidates(
    model.n, model.m, primal?.size ?: 0, duals?.size ?: 0, ray?.size ?: 0,
    primal?.let { values -> { meter -> reconstructIeee(values, meter) } },
    duals?.let { values -> { meter -> reconstructIeee(values, meter) } },
    ray?.let { values -> { meter -> reconstructIeee(values, meter) } },
    basis, cancellation, limits,
    // A witness checks the complete current region and carries its authority identity. Only
    // a dual or ray cites the premises that establish individual rows and sides.
    capture = { ReconstructionAuthority(model, it, includePremises = duals != null || ray != null) },
    goal = if (claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION) {
        ReconstructionGoal.POINT
    } else ReconstructionGoal.ATTAINMENT,
    pointSideChecks = pointSideChecks.takeIf {
        model.exactState != null && claim == LpClaim.FEASIBLE_COMPLETION && duals == null && ray == null
    },
    validate = { meter ->
        for (vector in listOfNotNull(primal, duals, ray)) {
            meter.step(vector.size.toLong())
            if (vector.any { !it.isFinite() }) throw ReconstructionStop(ReconstructionDecline.NONFINITE)
        }
    },
)

internal fun reconstructRationalCertificate(
    model: LpModel,
    primal: List<BigFraction>? = null,
    duals: List<BigFraction>? = null,
    basis: Basis? = null,
    ray: List<BigFraction>? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ReconstructionLimits = ReconstructionLimits(),
): ReconstructedCertificate = reconstructCandidates(
    model.n, model.m, primal?.size ?: 0, duals?.size ?: 0, ray?.size ?: 0,
    primal?.let { values -> { meter -> values.map(meter::fraction) } },
    duals?.let { values -> { meter -> values.map(meter::fraction) } },
    ray?.let { values -> { meter -> values.map(meter::fraction) } },
    basis, cancellation, limits,
    capture = { ReconstructionAuthority(model, it, includePremises = duals != null || ray != null) },
)

private fun reconstructIeee(values: DoubleArray, meter: ReconstructionMeter): List<BigFraction> = values.map {
    meter.fraction(exactDouble(it))
}

private enum class ReconstructionGoal { ATTAINMENT, BOUND, POINT }

private fun repairBoundMultipliers(
    authority: ReconstructionAuthority,
    candidate: List<BigFraction>,
    meter: ReconstructionMeter,
): List<BigFraction> {
    var repaired: MutableList<BigFraction>? = null
    for (row in candidate.indices) {
        meter.step()
        val slack = authority.n + row
        val cost = authority.costs[slack]
        val sides = authority.bounds[slack]
        val multiplier = candidate[row]
        if ((sides.lower == null && multiplier < cost) || (sides.upper == null && multiplier > cost)) {
            val current = repaired ?: run {
                meter.storage(candidate.size.toLong() * 8L)
                candidate.toMutableList().also { repaired = it }
            }
            current[row] = cost
        }
    }
    return repaired ?: candidate
}

private fun reconstructCandidates(
    columns: Int,
    rows: Int,
    primalSize: Int,
    dualSize: Int,
    raySize: Int,
    primal: ((ReconstructionMeter) -> List<BigFraction>)?,
    duals: ((ReconstructionMeter) -> List<BigFraction>)?,
    ray: ((ReconstructionMeter) -> List<BigFraction>)?,
    basis: Basis?,
    cancellation: ExecutionControl,
    limits: ReconstructionLimits,
    capture: (ReconstructionMeter) -> ReconstructionAuthority,
    goal: ReconstructionGoal = ReconstructionGoal.ATTAINMENT,
    inputObserver: LpCertificationObserver? = null,
    preferBasis: Boolean = false,
    compactBound: Boolean = false,
    pointSideChecks: LpPointSideChecks? = null,
    validate: (ReconstructionMeter) -> Unit = {},
): ReconstructedCertificate {
    require(!compactBound || goal == ReconstructionGoal.BOUND)
    val meter = ReconstructionMeter(limits, cancellation)
    var run: ReconstructionRun? = null
    var decline: ReconstructionDecline? = null
    try {
        val inputTimer = inputObserver?.let { LpPhaseTimer(it, LpSolvePhase.BOUND_RECONSTRUCTION_INPUT) }
        var inputComplete = false
        val authority = try {
            meter.step()
            if ((primal != null && primalSize != columns) || (duals != null && dualSize != rows) ||
                (ray != null && raySize != rows)
            ) {
                throw ReconstructionStop(ReconstructionDecline.INVALID_INPUT)
            }
            validate(meter)
            capture(meter).also { inputComplete = true }
        } finally {
            inputTimer?.finish(if (inputComplete) "CAPTURED" else "DECLINED", meter.spentWork)
        }
        val current = ReconstructionRun(authority, meter, compactBound,
            compactPoint = goal == ReconstructionGoal.POINT && duals == null && ray == null,
            pointSideChecks = pointSideChecks)
        run = current
        meter.storage((primalSize.toLong() + dualSize + raySize) * 24L)
        val x = primal?.let { values ->
            values(meter).mapIndexed { j, value -> meter.fraction(value - authority.origins[j]) }
        }
        fun checkPoint() {
            if (x == null) return
            current.point(x, basis)
            if (goal != ReconstructionGoal.POINT || current.point == null) {
                current.seated(x, basis)?.takeIf { it != x }?.let { current.point(it, basis) }
            }
        }
        if (goal == ReconstructionGoal.POINT) checkPoint()
        val pointComplete = goal == ReconstructionGoal.POINT && current.point != null
        val y = if (pointComplete) null else duals?.invoke(meter)?.let {
            if (goal == ReconstructionGoal.BOUND) repairBoundMultipliers(authority, it, meter) else it
        }
        val rho = if (pointComplete) null else ray?.invoke(meter)
        if (goal != ReconstructionGoal.POINT) checkPoint()
        val basisFirst = preferBasis && y != null && basis != null && goal == ReconstructionGoal.BOUND &&
            limits.maxAttempts > 0
        if (y != null) {
            if (basisFirst) {
                meter.attempts++
                current.basisDual(y, requireNotNull(basis))?.let {
                    current.dual(it, ray = false, usesBasis = true, basis = basis)
                }
            }
            if (current.bound == null) current.dual(y, ray = false)
        }
        if (rho != null && current.point == null) {
            current.dual(rho, ray = true)
            if (current.conflict == null) current.dual(rho.map { meter.fraction(it.negated()) }, ray = true)
        }
        val remainingAttempts = limits.maxAttempts - if (basisFirst) 1 else 0
        if (!current.attained() && current.conflict == null &&
            (goal != ReconstructionGoal.POINT || current.point == null) &&
            (goal != ReconstructionGoal.BOUND || (current.bound == null && remainingAttempts > 0))
        ) {
            var violation = if (goal == ReconstructionGoal.BOUND) null else
                reconstructionViolation(authority, x, y ?: rho, ray = y == null && rho != null, meter)
            var correction = BigFraction.ofLong(2L)
            var previous: BigInt? = null
            var round = 0
            for (attempt in 0 until remainingAttempts) {
                val repairBasis = !basisFirst && goal == ReconstructionGoal.BOUND &&
                    y != null && basis != null && attempt == 0
                if (repairBasis) {
                    meter.attempts++
                    current.basisDual(requireNotNull(y), requireNotNull(basis))?.let {
                        current.dual(it, ray = false, usesBasis = true, basis = basis)
                    }
                    if (current.bound != null) break
                }
                val defect = violation ?: reconstructionViolation(authority, x, y ?: rho,
                    ray = y == null && rho != null, meter).also { violation = it }
                meter.phase = ReconstructionPhase.SCHEDULE
                val denominator = if (defect.isZero) {
                    RECONSTRUCTION_FLOOR
                } else {
                    reconstructionDenominator(
                        defect,
                        correction,
                        meter,
                    )
                }
                if (denominator == previous) break
                previous = denominator
                if (!repairBasis) meter.attempts++
                if (x != null) {
                    reconstructExactVector(x, denominator, meter)?.let { current.point(it, basis) }
                    if (goal != ReconstructionGoal.POINT || current.point == null) {
                        current.reconstructedSeated(x, basis, denominator)?.let { current.point(it, basis) }
                    }
                }
                if (y != null && (goal != ReconstructionGoal.POINT || current.point == null)) {
                    if (goal != ReconstructionGoal.BOUND || current.bound == null) {
                        val vector = reconstructExactVector(y, denominator, meter)
                            ?: if (goal == ReconstructionGoal.BOUND) {
                                reconstructRationalEntries(y, denominator, meter)
                            } else null
                        vector?.let {
                            val candidate = if (goal == ReconstructionGoal.BOUND) {
                                repairBoundMultipliers(authority, it, meter)
                            } else it
                            current.dual(candidate, ray = false)
                        }
                    }
                }
                if (rho != null && current.point == null) {
                    val vector = reconstructExactVector(rho, denominator, meter)
                        ?: reconstructRationalEntries(rho, denominator, meter)
                    vector?.let {
                        current.dual(it, ray = true)
                        if (current.conflict == null) {
                            current.dual(
                                it.map { value -> meter.fraction(value.negated()) },
                                ray = true,
                            )
                        }
                    }
                }
                if (current.attained() || current.conflict != null ||
                    (goal == ReconstructionGoal.BOUND && current.bound != null) ||
                    (goal == ReconstructionGoal.POINT && current.point != null)
                ) break
                val next = nextReconstructionRound(round)
                repeat(
                    next - round,
                ) {
                    correction = meter.fraction(
                        correction * BigFraction.of(bigIntOf(11), bigIntOf(10)),
                    )
                }
                round = next
            }
        }
        if (current.point == null && current.bound == null &&
            current.conflict == null
        ) {
            decline = ReconstructionDecline.CANDIDATE
        }
    } catch (stop: ReconstructionStop) {
        decline = stop.reason
    }
    if (decline == ReconstructionDecline.CANCELLED || cancellation()) {
        decline = ReconstructionDecline.CANCELLED
        run = null
    }
    if (decline == null) run?.retainPointSides()
    return ReconstructedCertificate(
        run?.point?.witness,
        run?.bound,
        run?.conflict,
        run?.conflictSupport,
        run?.statusesMatch ?: false,
        run?.complementary ?: false,
        meter.snapshot(decline),
        run?.pointRejection.takeIf { decline == ReconstructionDecline.CANDIDATE },
        boundUsesBasis = run?.boundUsesBasis == true,
    )
}

private fun reconstructRationalEntries(
    values: List<BigFraction>,
    denominator: BigInt,
    meter: ReconstructionMeter,
): List<BigFraction>? {
    meter.phase = ReconstructionPhase.VECTOR
    meter.storage(values.size.toLong() * 32L)
    val limit = if (denominator.magnitudeBitLength() > 63) Long.MAX_VALUE else denominator.toLongExact()
    return values.mapIndexed { row, value ->
        meter.step()
        val floating = value.toDouble()
        val part = reconstructRational(floating, maxDenominator = limit,
            tolerance = 1e-9 * maxOf(1.0, kotlin.math.abs(floating)), onStep = { meter.step() })
        if (part == null) {
            meter.entryRejection = ReconstructionEntryRejection(row, value)
            reconstructExactVector(listOf(value), denominator, meter)?.single() ?: return null
        } else {
            meter.fraction(BigFraction.of(bigIntOf(part.numerator), bigIntOf(part.denominator)))
        }
    }
}

private fun reconstructionViolation(
    a: ReconstructionAuthority,
    primal: List<BigFraction>?,
    multipliers: List<BigFraction>?,
    ray: Boolean,
    meter: ReconstructionMeter,
): BigFraction {
    meter.phase = ReconstructionPhase.VIOLATION
    meter.storage(a.size.toLong() * 32L)
    val x = primal?.toMutableList()
    if (x != null) {
        val slack = a.rhs.toMutableList()
        for (j in 0 until a.n) {
            for ((row, coefficient) in a.matrix[j]) {
                slack[row] = meter.fraction(slack[row] - meter.fraction(coefficient * x[j]))
            }
        }
        x.addAll(slack)
    }
    var violation = BigFraction.ZERO
    for (j in 0 until a.size) {
        meter.step()
        val bounds = a.bounds[j]
        if (x != null) {
            bounds.lower?.let { violation = larger(violation, meter.fraction(it.number.value - x[j])) }
            bounds.upper?.let { violation = larger(violation, meter.fraction(x[j] - it.number.value)) }
        }
        if (multipliers != null) {
            var reduced = if (ray) BigFraction.ZERO else a.costs[j]
            for ((row, coefficient) in a.matrix[j]) {
                reduced = meter.fraction(
                    reduced - meter.fraction(multipliers[row] * coefficient),
                )
            }
            if (!reduced.isZero) {
                val side = if (reduced.signum() > 0) bounds.lower else bounds.upper
                val defect = if (side == null) {
                    reduced
                } else if (x != null) {
                    meter.fraction(
                        reduced * meter.fraction(x[j] - side.number.value),
                    )
                } else {
                    BigFraction.ZERO
                }
                violation = larger(violation, if (defect.signum() < 0) defect.negated() else defect)
            }
        }
    }
    return violation
}

private fun larger(a: BigFraction, b: BigFraction): BigFraction = if (a >= b) a else b

internal fun verifyRationalCertificate(
    model: LpModel,
    sourcePrimal: List<BigFraction>? = null,
    duals: List<BigFraction>? = null,
    ray: List<BigFraction>? = null,
    basis: Basis? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ReconstructionLimits = ReconstructionLimits(),
): ReconstructedCertificate = verifyRationalCertificate(
    model.n, model.m, sourcePrimal, duals, ray, basis, cancellation, limits,
) { ReconstructionAuthority(model, it) }

internal fun verifyRationalCertificate(
    state: LpExactState,
    sourcePrimal: List<BigFraction>?,
    ray: List<BigFraction>?,
    cancellation: ExecutionControl,
    limits: ReconstructionLimits,
): ReconstructedCertificate = verifyRationalCertificate(
    state.model.n, state.model.m, sourcePrimal, null, ray, null, cancellation, limits,
) { ReconstructionAuthority(state, it) }

private inline fun verifyRationalCertificate(
    columns: Int,
    rows: Int,
    sourcePrimal: List<BigFraction>?,
    duals: List<BigFraction>?,
    ray: List<BigFraction>?,
    basis: Basis?,
    cancellation: ExecutionControl,
    limits: ReconstructionLimits,
    capture: (ReconstructionMeter) -> ReconstructionAuthority,
): ReconstructedCertificate {
    val meter = ReconstructionMeter(limits, cancellation)
    var run: ReconstructionRun? = null
    var decline: ReconstructionDecline? = null
    try {
        meter.step()
        if ((sourcePrimal != null && sourcePrimal.size != columns) || (duals != null && duals.size != rows) ||
            (ray != null && ray.size != rows)
        ) {
            throw ReconstructionStop(ReconstructionDecline.INVALID_INPUT)
        }
        val authority = capture(meter)
        val current = ReconstructionRun(authority, meter)
        run = current
        meter.storage(((sourcePrimal?.size ?: 0).toLong() + (duals?.size ?: 0) + (ray?.size ?: 0)) * 24L)
        sourcePrimal?.let { values ->
            current.point(
                values.mapIndexed { j, value -> meter.fraction(meter.fraction(value) - authority.origins[j]) },
                basis,
            )
        }
        duals?.let { current.dual(it.map { value -> meter.fraction(value) }, ray = false) }
        if (ray != null && current.point == null) {
            val candidate = ray.map { meter.fraction(it) }
            current.dual(candidate, ray = true)
            if (current.conflict == null) current.dual(candidate.map { meter.fraction(it.negated()) }, ray = true)
        }
        current.attained()
        if (current.point == null && current.bound == null &&
            current.conflict == null
        ) {
            decline = ReconstructionDecline.CANDIDATE
        }
    } catch (stop: ReconstructionStop) {
        decline = stop.reason
    }
    if (decline == ReconstructionDecline.CANCELLED || cancellation()) {
        decline = ReconstructionDecline.CANCELLED
        run = null
    }
    return ReconstructedCertificate(
        run?.point?.witness,
        run?.bound,
        run?.conflict,
        run?.conflictSupport,
        run?.statusesMatch ?: false,
        run?.complementary ?: false,
        meter.snapshot(decline),
        run?.pointRejection.takeIf { decline == ReconstructionDecline.CANDIDATE },
    )
}

internal fun certifyLpConflictOnly(
    model: LpModel,
    ray: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
): ReconstructedCertificate {
    val observation = observer?.takeUnless { it is LpClaimObservation }?.let {
        LpClaimObservation(LpClaim.CONTRADICTION, it)
    }
    val checked = certifyLpConflictOnlyWithin(model, ray, limits, cancellation, observation ?: observer, policy)
    observation?.finish(CertifiedLpResult(null, checked.bound, null, null, checked.conflict,
        false, { null }, reconstruction = checked.metrics))
    return checked
}

private fun certifyLpConflictOnlyWithin(
    model: LpModel,
    ray: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
): ReconstructedCertificate {
    val timer = LpPhaseTimer(observer, LpSolvePhase.CONFLICT_CERTIFICATE)
    val checked = reconstructCertificate(model, ray = ray, cancellation = cancellation, limits = limits)
    val metrics = checked.metrics
    val conflict = checked.conflict
    val accepted = policy.acceptNullable(LpCertifier.RATIONAL, conflict)
    if (conflict != null && accepted == null) (observer as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    observer?.observe(LpCertifier.RATIONAL, conflict != null, LpCertifierCost.Metered(metrics.work))
    timer.finish(metrics.decline?.name ?: if (accepted != null) "CONFLICT" else "REFUSED", metrics.work)
    return ReconstructedCertificate(null, null, accepted, checked.conflictSupport.takeIf { accepted != null },
        false, false, metrics)
}

internal fun certifyLpIntegerBoundOnly(
    model: LpModel,
    duals: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
): ReconstructedCertificate {
    val observation = observer?.takeUnless { it is LpClaimObservation }?.let {
        LpClaimObservation(LpClaim.BOUND, it)
    }
    val checked = certifyLpIntegerBoundWithin(model, duals, limits, cancellation, observation ?: observer, policy)
    observation?.finish(CertifiedLpResult(null, checked.bound, null, null, null,
        false, { null }, reconstruction = checked.metrics))
    return checked
}

private fun admitIntegerBoundInput(model: LpModel, duals: DoubleArray, meter: ReconstructionMeter) {
    meter.poll()
    meter.step()
    val source = model.exactState?.model ?: throw ReconstructionStop(ReconstructionDecline.INVALID_INPUT)
    meter.require(duals.size == model.m && model.finiteExactInput(), ReconstructionDecline.INVALID_INPUT)
    val limits = meter.limits
    meter.require(model.n.toLong() + model.m <= limits.maxCoordinates, ReconstructionDecline.DIMENSION)
    meter.require(limits.maxBits >= 128, ReconstructionDecline.BITS)
    var entries = model.m.toLong()
    for (column in 0 until model.n) {
        meter.step()
        meter.require(source.column(column).integral, ReconstructionDecline.INVALID_INPUT)
        entries += source.columnEntries(column).size
    }
    meter.require(entries <= limits.maxEntries, ReconstructionDecline.DIMENSION)
    val vectorEntries = model.numVars.toLong() + 2L * model.m
    meter.step(vectorEntries)
    val vectorBytes = vectorEntries * Long.SIZE_BYTES
    val scanBytes = model.numVars.toLong() * 64L + 512L
    meter.storage(vectorBytes + scanBytes)
}

private fun certifyLpIntegerBoundWithin(
    model: LpModel,
    duals: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
): ReconstructedCertificate {
    val timer = LpPhaseTimer(observer, LpSolvePhase.BOUND_CERTIFICATE)
    val meter = ReconstructionMeter(limits, cancellation)
    var bound: CertifiedLpBound? = null
    var decline: ReconstructionDecline? = null
    try {
        admitIntegerBoundInput(model, duals, meter)
        meter.phase = ReconstructionPhase.DUAL
        meter.dualChecks++
        val certificate = integerCertifyUnchecked(model, duals, DEFAULT_SCALE_BITS, scan = { meter.step(4L) })
        if (certificate == null) {
            decline = ReconstructionDecline.CANDIDATE
        } else {
            meter.step(4L)
            bound = CertifiedLpBound(meter.fraction(certificate.exactObjectiveBound()), certificate)
            meter.dualSuccesses++
        }
        meter.poll()
    } catch (stopped: ReconstructionStop) {
        bound = null
        decline = stopped.reason
    }
    val accepted = policy.acceptNullable(LpCertifier.INTEGER, bound)
    if (bound != null && accepted == null) (observer as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    val result = if (cancellation()) {
        decline = ReconstructionDecline.CANCELLED
        (observer as? LpClaimObservation)?.refuse("CANCELLED")
        null
    } else accepted
    val metrics = meter.snapshot(decline)
    observer?.observe(LpCertifier.INTEGER, bound != null, LpCertifierCost.Metered(metrics.work))
    timer.finish("INTEGER_${decline?.name ?: if (result != null) "BOUND" else "REFUSED"}", metrics.work)
    return ReconstructedCertificate(null, result, null, null, false, false, metrics)
}

// Dual evidence has its own admission and spending; exact-primal reconstruction is not a prerequisite.
internal fun certifyLpBoundOnly(
    model: LpModel,
    duals: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    basis: Basis? = null,
    preferBasis: Boolean = false,
): ReconstructedCertificate {
    val observation = observer?.takeUnless { it is LpClaimObservation }?.let {
        LpClaimObservation(LpClaim.BOUND, it)
    }
    val checked = certifyLpBoundOnlyWithin(
        model.n, model.m, duals, limits, cancellation, observation ?: observer, policy, basis, preferBasis,
    ) { ReconstructionAuthority(model, it) }
    observation?.finish(CertifiedLpResult(null, checked.bound, null, null, checked.conflict,
        false, { null }, reconstruction = checked.metrics))
    return checked
}

internal fun certifyLpProbeBound(
    state: LpExactState,
    duals: DoubleArray,
    basis: Basis,
    limits: ReconstructionLimits,
    policy: LpCertificationPolicy,
    cancellation: ExecutionControl,
    probeMatrix: ProbeReconstructionMatrix,
): ReconstructedCertificate = certifyLpBoundOnlyWithin(
    state.model.n, state.model.m, duals, limits, cancellation, null, policy, basis,
    preferBasis = true, compactBound = true,
) { ReconstructionAuthority(state, it, probeMatrix) }

private fun certifyLpBoundOnlyWithin(
    columns: Int,
    rows: Int,
    duals: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    basis: Basis? = null,
    preferBasis: Boolean,
    compactBound: Boolean = false,
    capture: (ReconstructionMeter) -> ReconstructionAuthority,
): ReconstructedCertificate {
    val timer = LpPhaseTimer(observer, LpSolvePhase.BOUND_CERTIFICATE)
    val checked = reconstructCandidates(
        columns, rows, 0, duals.size, 0, null,
        { meter -> reconstructIeee(duals, meter) }, null, basis, cancellation, limits,
        capture,
        goal = ReconstructionGoal.BOUND,
        inputObserver = observer,
        preferBasis = preferBasis,
        compactBound = compactBound,
        validate = { meter ->
            meter.poll()
            meter.step(duals.size.toLong())
            if (duals.any { !it.isFinite() }) throw ReconstructionStop(ReconstructionDecline.NONFINITE)
        },
    )
    val metrics = checked.metrics
    val bound = checked.bound
    val rational = policy.acceptNullable(LpCertifier.RATIONAL, bound)
    val accepted = if (checked.boundUsesBasis) policy.acceptNullable(LpCertifier.EXACT_BASIS, rational) else rational
    if (bound != null && accepted == null) (observer as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    observer?.observe(LpCertifier.RATIONAL, bound != null, LpCertifierCost.Metered(metrics.work - metrics.basisWork))
    if (metrics.basisWork > 0L) {
        observer?.observe(LpCertifier.EXACT_BASIS, bound != null && checked.boundUsesBasis,
            LpCertifierCost.Metered(metrics.basisWork))
    }
    timer.finish(metrics.decline?.name ?: if (accepted != null) "BOUND" else "REFUSED", metrics.work)
    return ReconstructedCertificate(null, accepted, null, null, false, false, metrics,
        boundUsesBasis = accepted != null && checked.boundUsesBasis)
}
