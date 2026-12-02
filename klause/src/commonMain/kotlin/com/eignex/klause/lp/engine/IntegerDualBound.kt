package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.log2
import kotlin.math.roundToLong

// Rounds the float duals [y] to integer multipliers at scale 2ᵏ and evaluates L(y) = y·rhs + Σⱼ min_{[lⱼ,uⱼ]} dⱼ·zⱼ
// exactly in [Int128]. The slack-form rows are equalities, so L(y) bounds the optimum for any y and rounding only
// weakens it: Neumaier and Shcherbina, "Safe bounds in linear and mixed-integer linear programming", Math. Program.
// 99, 2004, https://doi.org/10.1007/s10107-003-0433-3. Returns ⌈L⌉ only for a verified integer source objective
// lattice. Null (the caller keeps the node) on a non-finite or unrepresentable multiplier, an overflow, or a negative
// reduced cost on a column without a finite upper bound.
internal fun integerDualLowerBoundCeil(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = DEFAULT_SCALE_BITS,
    observer: LpCertificationObserver? = null,
): Long? = if (model.hasIntegralObjective()) {
    integerCertify(model, y, scaleBits, observer)?.objectiveBoundCeil(0L)
} else {
    null
}

// Certified over the scaled-integer rationalization: the certificate bounds s·(cᵀz + objConstant) and the scale
// divides out through ⌈⌈N / 2ᵏ⌉ / s⌉ = ⌈N / (2ᵏ·s)⌉, sound only for a verified integer source objective lattice.
// Scaling by s leaves the optimal duals unchanged, so the float duals need no rescaling. Null when the model, its
// objective constant included, does not rationalize or the certification overflows.
internal fun rationalizedDualLowerBoundCeil(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = DEFAULT_SCALE_BITS,
    observer: LpCertificationObserver? = null,
): Long? {
    val r = rationalizeToIntegerModel(
        model,
        outwardRealUppers = true,
        observer = observer,
        requireExactObjectiveConstant = true,
    ) ?: return null
    val scaled = integerCertify(r.model, y, scaleBits, observer)?.objectiveBoundCeil(0L) ?: return null
    return if (model.hasIntegralObjective()) ceilDivPositive(scaled, r.scale) else null
}

private fun ceilDivPositive(a: Long, d: Long): Long {
    val q = a / d
    return if (a % d > 0L) q + 1L else q
}

internal class RoundedDuals(val scaleBits: Int, val scale: Long, val mult: LongArray)

// Null when a dual is non-finite or its scaled value escapes the range where [roundToLong] is exact.
internal fun roundDuals(
    model: LpModel, y: DoubleArray, scaleBits: Int = DEFAULT_SCALE_BITS, inspect: (() -> Unit)? = null,
): RoundedDuals? = roundDualsWithin(model, y, scaleBits, inspect, null)

private fun roundDualsWithin(
    model: LpModel, y: DoubleArray, scaleBits: Int, inspect: (() -> Unit)?, skipZero: (() -> Unit)?,
): RoundedDuals? {
    val m = model.m
    if (y.size != m) return null
    val k = dualRoundingScaleBitsWithin(y, scaleBits, inspect, skipZero) ?: return null
    val scale = 1L shl k
    val scaleD = scale.toDouble()
    val mult = LongArray(m)
    for (i in 0 until m) {
        if (skipZero != null && y[i] == 0.0) {
            skipZero()
            continue
        }
        inspect?.invoke()
        val s = y[i] * scaleD
        if (!s.isFinite() || abs(s) >= MAX_EXACT_INT) return null
        mult[i] = s.roundToLong()
    }
    return RoundedDuals(k, scale, mult)
}

internal fun dualRoundingScaleBits(
    y: DoubleArray,
    scaleBits: Int = DEFAULT_SCALE_BITS,
    inspect: (() -> Unit)? = null,
): Int? = dualRoundingScaleBitsWithin(y, scaleBits, inspect, null)

private fun dualRoundingScaleBitsWithin(
    y: DoubleArray, scaleBits: Int, inspect: (() -> Unit)?, skipZero: (() -> Unit)?,
): Int? {
    var maxY = 0.0
    for (yi in y) {
        if (skipZero != null && yi == 0.0) {
            skipZero()
            continue
        }
        inspect?.invoke()
        if (!yi.isFinite()) return null
        val a = abs(yi)
        if (a > maxY) maxY = a
    }
    val k = chooseScale(maxY, scaleBits)
    val scaled = maxY * (1L shl k).toDouble()
    return k.takeIf { scaled.isFinite() && scaled < MAX_EXACT_INT }
}

// Every quantity is a valid deduction for any integer multipliers, so rounding the duals only weakens it.
internal class IntegerCertificate(
    model: LpModel,
    private val scaleBits: Int,
    private val scale: Long,
    // 2ᵏ·yᵢ.
    private val mult: LongArray,
    // Dⱼ = 2ᵏ·cⱼ − Σᵢ multᵢ·Aᵢⱼ; rounded multipliers can leave it nonzero even on a float-basic column.
    private val reduced: LongArray,
    // N = 2ᵏ·objective, including model.objConstant.
    private val numerator: Int128,
) : LpDeductionCertificate {
    // Row weights and endpoint support cannot be reinterpreted after a pop or an objective edit.
    private val authority = model.exactState
    private val integerModel = model.takeIf { authority == null }
    private val integerSnapshot = integerModel?.let(LpCapturedModel::snapshotIntegerAuthority)
    val authorityStorageUnits: Long = integerSnapshot?.integerAuthorityUnits ?: 0L

    override fun belongsTo(model: LpModel, observer: LpCertificationObserver?): Boolean {
        if (model.m != mult.size || model.numVars != reduced.size) return false
        if (authority != null) return model.exactState === authority
        if (model !== integerModel) return false
        val matches = requireNotNull(integerSnapshot).matchesIntegerAuthority(model)
        observer?.observe(LpCertifier.INTEGER, matches, LpCertifierCost.Metered(authorityStorageUnits))
        return matches
    }

    override fun exactReducedCost(col: Int): BigFraction = BigFraction.of(bigIntOf(reduced[col]), bigIntOf(scale))

    override fun exactObjectiveBound(): BigFraction = BigFraction.of(
        (bigIntOf(numerator.hi) shl 64) + bigIntOf(numerator.lo.toULong()),
        BIG_ONE shl scaleBits,
    )

    // The objective is objectiveNumerator / 2ᵏ.
    val objectiveScaleBits: Int get() = scaleBits

    fun objectiveNumerator(): Int128 = numerator.copy()

    override fun exactMultipliers(): List<BigFraction> = mult.indices.map(::exactMultiplier)

    override fun exactMultiplier(row: Int): BigFraction = BigFraction.of(bigIntOf(mult[row]), bigIntOf(scale))

    override fun dualNonzeroRow(row: Int): Boolean = mult[row] != 0L

    override fun reducedCostSign(col: Int): Int = reduced[col].let {
        if (it > 0L) {
            1
        } else if (it < 0L) {
            -1
        } else {
            0
        }
    }

    override fun objectiveBoundCeil(extraConstant: Long): Long? {
        val n = numerator.copy()
        n.addProduct(extraConstant, scale)
        return n.ceilDivPow2(scaleBits)
    }

    // G = improvingMax·2ᵏ − (N + sourceConstant·2ᵏ).
    private fun gapNumerator(improvingMax: Long, sourceConstant: Long): Int128 {
        val g = Int128()
        g.addProduct(improvingMax, scale)
        g.subtract(numerator)
        val constant = Int128()
        constant.addProduct(sourceConstant, scale)
        g.subtract(constant)
        return g
    }

    override fun improvingGapNonNegative(improvingMax: Long, sourceConstant: Long): Boolean =
        gapNumerator(improvingMax, sourceConstant).isNonNegative()

    override fun rationalFixingWork(col: Int, cutoff: BigFraction): Long =
        if (ExactLpNumber.of(cutoff).exactLong() != null) 0L else super.rationalFixingWork(col, cutoff)

    override fun permitsMovement(col: Int, steps: Long, cutoff: Long, sourceConstant: Long): Boolean {
        val reducedCost = reduced[col]
        if (steps < 0L || reducedCost == Long.MIN_VALUE) return false
        val gap = gapNumerator(cutoff, sourceConstant)
        if (!gap.isNonNegative()) return false
        val movement = Int128().also {
            it.addProduct(if (reducedCost < 0L) -reducedCost else reducedCost, steps)
        }
        gap.subtract(movement)
        return gap.isNonNegative()
    }

    override fun fixStepsForGap(col: Int, gap: BigFraction): Long? =
        if (authority?.model?.column(col)?.integral == false) null else super.fixStepsForGap(col, gap)

    override fun fixStepsAtCutoff(col: Int, cutoff: BigFraction, sourceConstant: Long): Long? {
        if (authority?.model?.column(col)?.integral == false) return null
        val integer = ExactLpNumber.of(cutoff).exactLong()
        return if (integer != null) {
            fixSteps(col, integer, sourceConstant)
        } else {
            super.fixStepsAtCutoff(col, cutoff, sourceConstant)
        }
    }

    // ⌊(improvingMax − sourceConstant − objective) / |rcⱼ|⌋. Sound for any duals: sourceObjective = sourceConstant +
    // y·rhs + Σₖ rcₖzₖ with every other box term ≥ 0. Null on a zero reduced cost or overflow, skipping the fix.
    override fun fixSteps(col: Int, improvingMax: Long, sourceConstant: Long): Long? {
        if (authority?.model?.column(col)?.integral == false) return null
        val dj = reduced[col]
        if (dj == 0L || dj == Long.MIN_VALUE) return null
        return gapNumerator(improvingMax, sourceConstant).floorDivPositive(if (dj < 0L) -dj else dj)
    }
}

// Null (the caller keeps the node) on a non-finite or unrepresentable multiplier, an overflow, or a negative
// reduced cost on a column without a finite upper bound.
internal fun integerCertify(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = DEFAULT_SCALE_BITS,
    observer: LpCertificationObserver? = null,
): IntegerCertificate? = integerCertifyUnchecked(model, y, scaleBits).also { certificate ->
    observer?.let {
        val arithmetic = LpScanCount(model).apply { scan() }.cost()
        it.observe(LpCertifier.INTEGER, certificate != null,
            LpCertifierCost.Metered(arithmetic.work + (certificate?.authorityStorageUnits ?: 0L)))
    }
}

internal class IntegerCheckpointTrace {
    var paidWork = 0L
    var roundingStart = 0L
    var repairStart = 0L
    var rhsStart = 0L
    var columnsStart = 0L
    var resultStart = 0L
    var readRhsRows = 0L
    var nonzeroRhsMultipliers = 0L
}

internal fun integerCertifyUnchecked(
    model: LpModel, y: DoubleArray, scaleBits: Int, allowMixed: Boolean = false,
    scan: (() -> Unit)? = null,
): IntegerCertificate? {
    val integers = IntegerLpView.create(model) ?: return null
    val rd = roundDuals(model, y, scaleBits, scan) ?: return null
    val m = model.m
    val n = model.n
    val scale = rd.scale
    val mult = repairedMultipliers(integers, rd.mult, scale, scan) ?: return null
    val acc = Int128() // N = 2ᵏ · (objective − objConstant), accumulated exactly
    for (i in 0 until m) {
        scan?.invoke()
        acc.addProduct(mult[i], integers.rhs(i) ?: return null)
    }
    val reduced = LongArray(model.numVars)
    val dAcc = Int128() // scaled reduced cost Dⱼ = 2ᵏ·cⱼ − Σᵢ mᵢ·Aᵢⱼ, reused per column
    val dot = Int128()
    for (j in 0 until model.numVars) {
        scan?.invoke()
        if (!allowMixed && !integers.integralColumn(j)) return null
        dAcc.clear()
        dot.clear()
        dAcc.addProduct(integers.cost(j) ?: return null, scale)
        if (j >= n) {
            dot.addLong(mult[j - n]) // slack column j is the unit vector e_{j−n}
        } else {
            if (!integers.forEachCoefficient(j) { i, a ->
                    scan?.invoke()
                    dot.addProduct(mult[i], a)
                }) return null
        }
        dAcc.subtract(dot)
        if (!dAcc.fitsLong()) return null // reduced cost too large to evaluate ⇒ keep node (sound)
        val dj = dAcc.toLong()
        reduced[j] = dj
        if (dj > 0L) acc.addProduct(dj, integers.lower(j) ?: return null)
        if (dj < 0L) {
            acc.addProduct(dj, integers.upper(j) ?: return null)
        }
    }
    // Re-add the lower-bound-shift constant the relaxation folded out (`c·lo`), scaled by 2ᵏ.
    acc.addProduct(integers.constant() ?: return null, scale)
    if (acc.overflow) return null
    return IntegerCertificate(model, rd.scaleBits, scale, mult, reduced, acc)
}

internal fun integerCertifySparseCheckpoint(
    model: LpModel, duals: DoubleArray, scaleBits: Int, trace: IntegerCheckpointTrace,
    inspect: () -> Unit, skipZero: () -> Unit,
): IntegerCertificate? {
    val source = model.exactState?.model ?: return null
    val integers = IntegerLpView.create(model) ?: return null
    trace.roundingStart = trace.paidWork
    val rounded = roundDualsWithin(model, duals, scaleBits, inspect, skipZero) ?: return null
    val scale = rounded.scale
    trace.repairStart = trace.paidWork
    val mult = repairedMultipliers(integers, rounded.mult, scale, inspect, skipZero) ?: return null
    trace.rhsStart = trace.paidWork
    val bound = Int128()
    for (row in 0 until model.m) {
        val weight = mult[row]
        if (weight == 0L) skipZero() else {
            inspect()
            bound.addProduct(weight, integers.rhs(row) ?: return null)
            trace.nonzeroRhsMultipliers++
        }
        trace.readRhsRows++
    }
    trace.columnsStart = trace.paidWork
    val reduced = LongArray(model.numVars)
    val dot = Int128()
    val scaled = Int128()
    for (column in 0 until model.numVars) {
        val cost = integers.cost(column) ?: return null
        dot.clear()
        if (column < model.n) {
            for (entry in source.columnEntries(column)) {
                val weight = mult[entry.row]
                if (weight == 0L) skipZero() else {
                    inspect()
                    dot.addProduct(weight, entry.number.exactLong() ?: return null)
                }
            }
        } else {
            val weight = mult[column - model.n]
            if (weight != 0L) dot.addLong(weight)
        }
        if (cost == 0L && dot.hi == 0L && dot.lo == 0L && !dot.overflow) {
            skipZero()
            continue
        }
        inspect()
        scaled.clear()
        scaled.addProduct(cost, scale)
        scaled.subtract(dot)
        if (!scaled.fitsLong()) return null
        val difference = scaled.toLong()
        reduced[column] = difference
        if (difference > 0L) bound.addProduct(difference, integers.lower(column) ?: return null)
        if (difference < 0L) bound.addProduct(difference, integers.upper(column) ?: return null)
    }
    trace.resultStart = trace.paidWork
    bound.addProduct(integers.constant() ?: return null, scale)
    if (bound.overflow) return null
    return IntegerCertificate(model, rounded.scaleBits, scale, mult, reduced, bound)
}

// Each logical is a unit column, so its reduced cost is scaledCost − multiplier. Moving a multiplier to scaledCost
// makes a free logical harmless, and repairs a one-sided logical only when its reduced cost points toward an absent
// endpoint. The complete Lagrangian is evaluated with the repaired vector; no tolerance or feasibility claim is
// involved.
private fun repairedMultipliers(
    model: IntegerLpView, mult: LongArray, scale: Long, scan: (() -> Unit)? = null,
    skipZero: (() -> Unit)? = null,
): LongArray? {
    var repaired: LongArray? = null
    for (i in 0 until model.m) {
        val slack = model.n + i
        if (skipZero != null && mult[i] == 0L && model.cost(slack) == 0L) {
            skipZero()
            continue
        }
        scan?.invoke()
        val lower = model.hasLower(slack)
        val upper = model.hasUpper(slack)
        if (lower && upper) continue
        val scaled = Int128()
        scaled.addProduct(model.cost(slack) ?: return null, scale)
        if (!scaled.fitsLong()) continue // the moved multiplier is not expressible; leave it to decline
        val target = scaled.toLong()
        // Compares rather than subtracts, so `target − mult[i]` cannot overflow.
        if ((lower && target >= mult[i]) || (upper && target <= mult[i]) || target == mult[i]) continue
        val fix = repaired ?: mult.copyOf().also { repaired = it }
        fix[i] = target
    }
    return repaired ?: mult
}

internal class IntegerLpView private constructor(private val model: LpModel) {
    private val source = model.exactState?.model
    val n: Int get() = model.n
    val m: Int get() = model.m

    fun integralColumn(column: Int): Boolean = source == null || column >= n || source.column(column).integral
    fun rhs(row: Int): Long? = if (source == null) model.rhs[row] else source.rhs(row).exactLong()
    fun cost(column: Int): Long? = if (source == null) model.cost[column] else source.objective.cost(column).exactLong()
    fun constant(): Long? = if (source == null) model.objConstant else source.objective.constant.exactLong()
    fun origin(column: Int): Long? = if (source == null) {
        model.loShift[column]
    } else {
        source.column(column).origin.exactLong()
    }

    fun hasLower(column: Int): Boolean = if (source == null) {
        column >= n || !model.probeClampedLo[column]
    } else {
        source.column(column).bounds.lower != null
    }

    fun hasUpper(column: Int): Boolean = if (source == null) {
        model.hasUpper[column] && (column >= n || !model.probeClampedHi[column])
    } else {
        source.column(column).bounds.upper != null
    }

    // The Lagrangian uses each interval's infimum/supremum; strictness affects attainability only.
    fun lower(column: Int): Long? = if (source == null) {
        if (hasLower(column)) 0L else null
    } else {
        source.column(column).bounds.lower?.number?.exactLong()
    }

    fun upper(column: Int): Long? = if (source == null) {
        if (hasUpper(column)) model.upper[column] else null
    } else {
        source.column(column).bounds.upper?.number?.exactLong()
    }

    inline fun forEachCoefficient(column: Int, action: (Int, Long) -> Unit): Boolean {
        val exact = source
        if (exact == null) {
            model.forEachInColumn(column, action)
        } else {
            for (entry in exact.columnEntries(column)) {
                val integer = entry.number.exactLong() ?: return false
                action(entry.row, integer)
            }
        }
        return true
    }

    companion object {
        fun create(model: LpModel, requireObjectiveUnits: Boolean = true): IntegerLpView? {
            if (!model.finiteExactInput()) return null
            val source = model.exactState?.model
            if (source == null && model.hasContinuous) return null
            if (requireObjectiveUnits && source != null && (source.objective.scale.value != BigFraction.ONE ||
                    !source.objective.externalConstant.value.isZero)
            ) {
                return null
            }
            return IntegerLpView(model)
        }
    }
}

internal enum class FarkasRoute { RECONSTRUCTED, EXACT_BASIS, ROUNDED, NONE }

// [ray] is the float ρ = B⁻ᵀeᵣ from [RevisedSimplex.infeasibleRay]. It is tried through rational reconstruction, an
// exact basis solve of [basis] at [basisRow], then rounding; each candidate and its negation must pass the exact
// Farkas condition, so a float-misled ray fails and the node is kept. Null when no route certifies or on cancellation.
internal fun integerFarkasRay(
    model: LpModel,
    ray: DoubleArray,
    scaleBits: Int = DEFAULT_SCALE_BITS,
    basis: Basis? = null,
    basisRow: Int = -1,
    onRoute: ((FarkasRoute) -> Unit)? = null,
    observer: LpCertificationObserver? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    scans: LpScanCount? = null,
): LongArray? {
    fun certifies(rho: LongArray): Boolean {
        scans?.scan()
        return farkasCertifies(model, rho)
    }
    if (cancellation()) {
        onRoute?.invoke(FarkasRoute.NONE)
        return null
    }
    if (ray.size != model.m || !model.finiteExactInput()) {
        onRoute?.invoke(FarkasRoute.NONE)
        return null
    }
    if (model.doubleView != null && model.exactState == null) {
        // A real model is certified over its scaled-integer rationalization; scaling by a positive 2ᵏ preserves
        // feasibility, so an infeasibility proof carries back exactly.
        scans?.scan()
        val integral = rationalizeToIntegerModel(
            model,
            outwardRealUppers = true,
            observer = observer,
        )?.model
        if (integral != null) {
            var route = FarkasRoute.NONE
            val certified = integerFarkasRay(
                integral,
                ray,
                scaleBits,
                onRoute = { route = it },
                observer = observer,
                cancellation = cancellation,
                scans = scans,
            )
                ?.takeIf {
                    scans?.scan()
                    sourceFarkasValid(model, it)
                }
            if (certified != null) {
                onRoute?.invoke(route)
                return certified
            }
        }
    }
    // Reconstruction first: the ray's entries are ratios of minors of B, so they are small rationals, and
    // recovering them exactly annihilates the open columns the same way a basis solve does, without the basis
    // and with no bound on the dimension.
    reconstructIntegerVector(ray)?.let { exact ->
        if (certifies(exact)) {
            onRoute?.invoke(FarkasRoute.RECONSTRUCTED)
            return exact
        }
        val negated = LongArray(exact.size) { if (exact[it] == Long.MIN_VALUE) return@let else -exact[it] }
        if (certifies(negated)) {
            onRoute?.invoke(FarkasRoute.RECONSTRUCTED)
            return negated
        }
    }
    if (basis != null) {
        val checked = verifyExactBasis(model, basis, rayRow = basisRow, cancellation = cancellation)
        observer?.observeBasisVerification(checked.metrics)
        val certified = checked.integerRay
        observer?.observe(LpCertifier.EXACT_FARKAS, certified != null, LpCertifierCost.Reported)
        if (certified != null) {
            onRoute?.invoke(FarkasRoute.EXACT_BASIS)
            return certified
        }
    }
    val rd = roundDuals(model, ray, scaleBits) ?: run {
        onRoute?.invoke(FarkasRoute.NONE)
        return null
    }
    if (certifies(rd.mult)) {
        onRoute?.invoke(FarkasRoute.ROUNDED)
        return rd.mult
    }
    val neg = LongArray(rd.mult.size) { -rd.mult[it] }
    if (certifies(neg)) {
        onRoute?.invoke(FarkasRoute.ROUNDED)
        return neg
    }
    onRoute?.invoke(FarkasRoute.NONE)
    return null
}

// ρ·rhs > Σⱼ max(0, ρ·Aⱼ)·uⱼ, exactly. A column with ρ·Aⱼ > 0 and no finite upper bound, or an overflow, fails it.
private fun farkasCertifies(model: LpModel, rho: LongArray): Boolean {
    if (model.hasContinuous) return sourceFarkasValid(model, rho)
    val lhs = Int128()
    for (i in 0 until model.m) lhs.addProduct(rho[i], model.rhs[i])
    val boxMax = Int128()
    val ajAcc = Int128()
    for (j in 0 until model.numVars) {
        ajAcc.clear()
        if (j >= model.n) {
            ajAcc.addProduct(rho[j - model.n], 1L)
        } else {
            model.forEachInColumn(j) { i, a -> ajAcc.addProduct(rho[i], a) }
        }
        if (!ajAcc.fitsLong()) return false
        val aj = ajAcc.toLong()
        if (aj < 0L && j < model.n && model.probeClampedLo[j]) return false
        if (aj > 0L) {
            // A probe-clamped side stands in for `+∞`: its `upper` is an artefact of the encoding, not a bound
            // of the model, so it counts as unbounded.
            if (!model.hasUpper[j] || (j < model.n && model.probeClampedHi[j])) return false
            boxMax.addProduct(aj, model.upper[j])
        }
    }
    val diff = lhs.copy() // ρ·rhs − Σ max(0, ρ·Aⱼ)·uⱼ
    diff.subtract(boxMax)
    return diff.isNonNegative() && !(diff.hi == 0L && diff.lo == 0L) // strictly > 0
}

// Caps [scaleBits] so maxY·2ᵏ stays exactly representable and within [Int128.ceilDivPow2]'s shift range.
private fun chooseScale(maxY: Double, scaleBits: Int): Int {
    if (maxY <= 0.0) return scaleBits.coerceIn(0, MAX_SCALE_BITS)
    val headroom = MULTIPLIER_BITS - ceil(log2(maxY)).toInt()
    return scaleBits.coerceAtMost(headroom).coerceIn(0, MAX_SCALE_BITS)
}

// Farkas and feasibility certificates never read the objective, so they tolerate an inexact objective constant;
// an objective-bound certificate must decline without [objConstantExact].
internal class RationalizedLp(val model: LpModel, val scale: Long, val objConstantExact: Boolean)

// Dyadically scales the exact binary data of an [LpDoubleView]; null outside the bounded Long scaling budget. Parsed
// rational authority belongs to [ExactLpModel] and cannot be recovered here. Logical coordinates scale with the rows,
// so their costs stay and their finite sides scale with the RHS. Real structural uppers round outward for bounds and
// refutations and inward for point candidates, which still need an authoritative point check.
internal fun rationalizeToIntegerModel(
    model: LpModel,
    outwardRealUppers: Boolean,
    observer: LpCertificationObserver? = null,
    requireExactObjectiveConstant: Boolean = false,
): RationalizedLp? {
    val rationalized = rationalizeToIntegerModelUnchecked(model, outwardRealUppers)
    val accepted = rationalized != null && (!requireExactObjectiveConstant || rationalized.objConstantExact)
    if (model.doubleView != null) observer?.observeExactInput(accepted)
    return if (accepted) rationalized else null
}

private fun rationalizeToIntegerModelUnchecked(model: LpModel, outwardRealUppers: Boolean): RationalizedLp? {
    if (model.exactState != null) return null
    if (!model.finiteExactInput()) return null
    val dv = model.doubleView ?: return RationalizedLp(model, 1L, objConstantExact = true)
    val n = model.n
    val numVars = model.numVars
    // The exact shifted values, not the view's binary64 roundings of them, are the model being certified.
    val rhs = List(model.m) { dv.exactRhs(it) }
    val logicalUppers = List(model.m) { if (dv.hasUpper[n + it]) dv.exactUpper(n + it) else BigFraction.ZERO }
    val exactObjConstant = dv.exactObjConstant()
    val bits = commonScale(model, rhs, logicalUppers, exactObjConstant) ?: return null
    val s = (1L shl bits).toDouble()
    val upper = LongArray(numVars)
    for (j in 0 until numVars) {
        if (!dv.hasUpper[j]) continue
        if (j >= n) {
            upper[j] = scaledInteger(logicalUppers[j - n], bits) ?: return null
        } else {
            val u = dv.integerUpper(j, outwardRealUppers)
            if (u == null || u < 0L) return null
            upper[j] = u
        }
    }
    val objConstant = scaledInteger(exactObjConstant, bits)
    return RationalizedLp(
        LpModel(
            n = n,
            m = model.m,
            csc = Csc(
                dv.colPtr.copyOf(),
                dv.rowIdx.copyOf(),
                LongArray(dv.colVal.size) { checkNotNull(scaledInteger(dv.colVal[it], s)) },
            ),
            rhs = LongArray(model.m) { checkNotNull(scaledInteger(rhs[it], bits)) },
            cost = LongArray(numVars) { checkNotNull(scaledInteger(dv.cost[it], if (it < n) s else 1.0)) },
            upper = upper,
            hasUpper = dv.hasUpper.copyOf(),
            loShift = LongArray(n),
            objConstant = objConstant ?: 0L,
            sense = model.sense,
            tag = model.tag.copyOf(),
            rowGlobal = model.rowGlobal.copyOf(),
            rowStrict = model.rowStrict.copyOf(),
            rowPremises = model.rowPremises.copyOf(),
            probeClampedLo = model.probeClampedLo.copyOf(),
            probeClampedHi = model.probeClampedHi.copyOf(),
        ),
        1L shl bits,
        objConstant != null,
    )
}

private fun commonScale(
    model: LpModel,
    rhs: List<BigFraction>,
    logicalUppers: List<BigFraction>,
    objConstant: BigFraction,
): Int? {
    val dv = checkNotNull(model.doubleView)
    // Implicit logical columns absorb the row scale, so fractional logical costs cannot enter this route.
    if ((model.n until model.numVars).any { scaledInteger(dv.cost[it], 1.0) == null }) return null
    var exactRange = 0..MAX_SCALE_BITS
    for (value in rhs) exactRange = exactRange.meet(scaleRange(value))
    for (value in logicalUppers) exactRange = exactRange.meet(scaleRange(value))
    val objectiveRange = scaleRange(objConstant)
    var fallback: Int? = null
    for (k in exactRange) {
        val s = (1L shl k).toDouble()
        if (dv.colVal.all { scaledInteger(it, s) != null } &&
            (0 until model.n).all { scaledInteger(dv.cost[it], s) != null }
        ) {
            if (fallback == null) fallback = k
            if (k in objectiveRange) return k
        }
    }
    return fallback
}

private fun scaledInteger(value: Double, scale: Double): Long? {
    val scaled = value * scale
    // Multiplication by an in-range power of two is exact; an integral result cannot have underflowed.
    if (!scaled.isFinite() || scaled != floor(scaled) || abs(scaled) >= MAX_EXACT_INT) return null
    if (value != 0.0 && scaled == 0.0) return null
    return scaled.toLong()
}

private fun scaledInteger(value: BigFraction, bits: Int): Long? {
    if (bits !in scaleRange(value)) return null
    return (value.num * (BIG_ONE shl bits) / value.den).toLongExact()
}

// The exponents k at which value·2ᵏ is an integer below MAX_EXACT_INT in magnitude: from the power of two in the
// denominator up to the headroom the numerator leaves. A denominator with an odd factor admits none.
private fun scaleRange(value: BigFraction): IntRange {
    if (value.isZero) return 0..MAX_SCALE_BITS
    val need = value.den.magnitudeBitLength() - 1
    if (value.den != BIG_ONE shl need) return IntRange.EMPTY
    return need..(EXACT_INT_BITS + need - value.num.abs().magnitudeBitLength())
}

private fun IntRange.meet(other: IntRange): IntRange = maxOf(first, other.first)..minOf(last, other.last)

// Fine enough to keep rounding loss negligible; [chooseScale] caps it.
internal const val DEFAULT_SCALE_BITS = 40

// Must satisfy [Int128.ceilDivPow2]'s 0..62 and `1L shl k`.
private const val MAX_SCALE_BITS = 40

// Scaled multipliers stay below 2⁵² so they remain exact Doubles.
private const val MULTIPLIER_BITS = 52

// 2⁵³: integers below it round-trip exactly through Double.
private const val MAX_EXACT_INT: Double = 9.007199254740992E15

private const val EXACT_INT_BITS = 53
