package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.numeric.ceilDivLong
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.math.floor

// Rounds the float duals `y` to integer multipliers at scale 2ᵏ and evaluates L(y) = y·rhs + Σⱼ min_{[lⱼ,uⱼ]} dⱼ·zⱼ
// exactly in `Int128`. The slack-form rows are equalities, so L(y) bounds the optimum for any y and rounding only
// weakens it: Neumaier and Shcherbina, "Safe bounds in linear and mixed-integer linear programming", Math. Program.
// 99, 2004, https://doi.org/10.1007/s10107-003-0433-3. Returns ⌈L⌉ only for a verified integer source objective
// lattice. Null (the caller keeps the node) on a non-finite or unrepresentable multiplier, an overflow, or a negative
// reduced cost on a column without a finite upper bound.
@InternalKlauseApi
fun integerDualLowerBoundCeil(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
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
@InternalKlauseApi
fun rationalizedDualLowerBoundCeil(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
    observer: LpCertificationObserver? = null,
): Long? {
    val r = rationalizeToIntegerModel(
        model,
        outwardRealUppers = true,
        observer = observer,
        requireExactObjectiveConstant = true,
    ) ?: return null
    val scaled = integerCertify(r.model, y, scaleBits, observer)?.objectiveBoundCeil(0L) ?: return null
    return if (model.hasIntegralObjective()) ceilDivLong(scaled, r.scale) else null
}

private class IntegerAuthority(model: LpModel) {
    init {
        require(model.doubleView == null && model.exactState == null)
    }

    private val colPtr = model.csc.colPtr.copyOf()
    private val rowIdx = model.csc.rowIdx.copyOf()
    private val colVal = model.csc.colVal.copyOf()
    private val rhs = model.rhs.copyOf()
    private val cost = model.cost.copyOf()
    private val lower = model.lower.copyOf()
    private val hasLower = model.hasLower.copyOf()
    private val upper = model.upper.copyOf()
    private val hasUpper = model.hasUpper.copyOf()
    private val loShift = model.loShift.copyOf()
    private val tag = model.tag.copyOf()
    private val rowGlobal = model.rowGlobal.copyOf()
    private val rowStrict = model.rowStrict.copyOf()
    private val rowPremises = Array(model.m) { model.rowPremises[it]?.snapshot() }
    private val flippedRhs = model.flippedRhs.copyOf()

    val storageUnits: Long = colPtr.size.toLong() + rowIdx.size + colVal.size + rhs.size + cost.size +
        lower.size + hasLower.size + upper.size + hasUpper.size + loShift.size + tag.size + rowGlobal.size +
        rowStrict.size + rowPremises.size + flippedRhs.size + model.colContinuous.size + 2L +
        rowPremises.sumOf { (it?.vars?.size ?: 0).toLong() * 3L + (it?.boolLits?.size ?: 0) }

    // Integer Lagrangian data remains valid after an integrality flag changes; deductions check their own lattice.
    fun matches(model: LpModel): Boolean =
        matchesIntegerMatrix(model) && matchesIntegerVectors(model) && matchesIntegerSources(model)

    private fun matchesIntegerMatrix(model: LpModel): Boolean = colPtr.contentEquals(model.csc.colPtr) &&
        rowIdx.contentEquals(model.csc.rowIdx) && colVal.contentEquals(model.csc.colVal)

    private fun matchesIntegerVectors(model: LpModel): Boolean =
        rhs.contentEquals(model.rhs) && cost.contentEquals(model.cost) &&
            lower.contentEquals(model.lower) && hasLower.contentEquals(model.hasLower) &&
            upper.contentEquals(model.upper) && hasUpper.contentEquals(model.hasUpper) &&
            loShift.contentEquals(model.loShift) && flippedRhs.contentEquals(model.flippedRhs)

    private fun matchesIntegerSources(model: LpModel): Boolean =
        tag.contentEquals(model.tag) && rowGlobal.contentEquals(model.rowGlobal) &&
            rowStrict.contentEquals(model.rowStrict) &&
            rowPremises.size == model.rowPremises.size && rowPremises.indices.all { row ->
                val before = rowPremises[row]
                val after = model.rowPremises[row]
                if (before == null) after == null else after != null && before.matches(after)
            }
}

// Every quantity is a valid deduction for any integer multipliers, so rounding the duals only weakens it.
@InternalKlauseApi
class IntegerCertificate(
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
    private val integerSnapshot = integerModel?.let(::IntegerAuthority)
    val authorityStorageUnits: Long = integerSnapshot?.storageUnits ?: 0L

    override fun belongsTo(model: LpModel, observer: LpSolveObserver?): Boolean {
        if (model.m != mult.size || model.numVars != reduced.size) return false
        if (authority != null) return model.exactState === authority
        if (model !== integerModel) return false
        val matches = requireNotNull(integerSnapshot).matches(model)
        observer?.observe(LpCertifier.INTEGER, matches, LpCertifierCost.Metered(authorityStorageUnits))
        return matches
    }

    override fun exactReducedCost(col: Int): BigFraction = BigFraction.of(reduced[col], scale)

    override fun exactObjectiveBound(): BigFraction = BigFraction.of(
        (bigIntOf(numerator.hi) shl 64) + bigIntOf(numerator.lo.toULong()),
        BIG_ONE shl scaleBits,
    )

    // The objective is objectiveNumerator / 2ᵏ.
    val objectiveScaleBits: Int get() = scaleBits

    fun objectiveNumerator(): Int128 = numerator.copy()

    override fun exactMultipliers(): List<BigFraction> = mult.indices.map(::exactMultiplier)

    override fun exactMultiplier(row: Int): BigFraction = BigFraction.of(mult[row], scale)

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
@InternalKlauseApi
fun integerCertify(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
    observer: LpCertificationObserver? = null,
): IntegerCertificate? = integerCertifyUnchecked(model, y, scaleBits).also { certificate ->
    observer?.let {
        val arithmetic = LpScanCount(model).apply { scan() }.cost()
        it.observe(LpCertifier.INTEGER, certificate != null,
            LpCertifierCost.Metered(arithmetic.work + (certificate?.authorityStorageUnits ?: 0L)))
    }
}

@InternalKlauseApi
fun integerCertifyUnchecked(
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

// Each logical is a unit column, so its reduced cost is scaledCost − multiplier. Moving a multiplier to scaledCost
// makes a free logical harmless, and repairs a one-sided logical only when its reduced cost points toward an absent
// endpoint. The complete Lagrangian is evaluated with the repaired vector; no tolerance or feasibility claim is
// involved.
private fun repairedMultipliers(
    model: IntegerLpView, mult: LongArray, scale: Long, scan: (() -> Unit)? = null,
): LongArray? {
    var repaired: LongArray? = null
    for (i in 0 until model.m) {
        scan?.invoke()
        val slack = model.n + i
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

@InternalKlauseApi
enum class FarkasRoute { RECONSTRUCTED, ROUNDED, NONE }

// `ray` is the float ρ = B⁻ᵀeᵣ from `RevisedSimplex.infeasibleRay`. It is tried through rational reconstruction,
// then rounding; each candidate and its negation must pass the exact Farkas condition, so a float-misled ray fails
// and the node is kept. Null when no route certifies or on cancellation.
@InternalKlauseApi
fun integerFarkasRay(
    model: LpModel,
    ray: DoubleArray,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
    onRoute: ((FarkasRoute) -> Unit)? = null,
    observer: LpCertificationObserver? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    scans: LpScanCount? = null,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): LongArray? {
    fun certifies(rho: LongArray): Boolean {
        scans?.scan()
        return farkasCertifies(model, rho)
    }

    // The candidate or its negation, whichever refutes.
    fun signed(rho: LongArray, route: FarkasRoute): LongArray? {
        val refuting = when {
            certifies(rho) -> rho
            rho.any { it == Long.MIN_VALUE } -> null
            else -> LongArray(rho.size) { -rho[it] }.takeIf { certifies(it) }
        }
        if (refuting != null) onRoute?.invoke(route)
        return refuting
    }
    if (cancellation() || ray.size != model.m || !model.finiteExactInput()) {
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
                tuning = tuning,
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
    reconstructIntegerVector(
        ray,
        maxDenominator = tuning.reconstructionMaxDenominator,
        maxTerms = tuning.reconstructionMaxTerms,
    )?.let { exact -> signed(exact, FarkasRoute.RECONSTRUCTED) }?.let { return it }
    roundDuals(model, ray, scaleBits)?.let { signed(it.mult, FarkasRoute.ROUNDED) }?.let { return it }
    onRoute?.invoke(FarkasRoute.NONE)
    return null
}

// ρ·rhs > Σⱼ sup_{[lⱼ,uⱼ]} (ρ·Aⱼ)·xⱼ, exactly.
// A column with ρ·Aⱼ pointing toward an open side, or an overflow, fails it.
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
        if (aj < 0L) {
            if (!model.hasLower[j]) return false
            boxMax.addProduct(aj, model.lower[j])
        } else if (aj > 0L) {
            if (!model.hasUpper[j]) return false
            boxMax.addProduct(aj, model.upper[j])
        }
    }
    if (lhs.overflow || boxMax.overflow) return false
    val diff = lhs.copy() // ρ·rhs − Σⱼ sup_{[lⱼ,uⱼ]} (ρ·Aⱼ)·xⱼ
    diff.subtract(boxMax)
    return !diff.overflow && diff.isNonNegative() && !(diff.hi == 0L && diff.lo == 0L) // strictly > 0
}

// Farkas and feasibility certificates never read the objective, so they tolerate an inexact objective constant;
// an objective-bound certificate must decline without `objConstantExact`.
@InternalKlauseApi
class RationalizedLp(val model: LpModel, val scale: Long, val objConstantExact: Boolean)

// Dyadically scales the exact binary data of an `LpDoubleView`; null outside the bounded Long scaling budget. Parsed
// rational authority belongs to `ExactLpModel` and cannot be recovered here. Logical coordinates scale with the rows,
// so their costs stay and their finite sides scale with the RHS. Real structural uppers round outward for bounds and
// refutations and inward for point candidates, which still need an authoritative point check.
@InternalKlauseApi
fun rationalizeToIntegerModel(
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
    // The exact values, not the view's binary64 roundings of them, are the model being certified.
    val rhs = List(model.m) { dv.exactRhs(it) }
    val logicalLowers = List(model.m) { if (dv.hasLower[n + it]) dv.exactLower(n + it) else BigFraction.ZERO }
    val logicalUppers = List(model.m) { if (dv.hasUpper[n + it]) dv.exactUpper(n + it) else BigFraction.ZERO }
    val exactObjConstant = dv.exactObjConstant()
    val bits = commonScale(model, rhs, logicalLowers, logicalUppers, exactObjConstant) ?: return null
    val s = (1L shl bits).toDouble()
    val lower = LongArray(numVars)
    val upper = LongArray(numVars)
    for (j in 0 until numVars) {
        if (dv.hasLower[j]) {
            if (j >= n) {
                lower[j] = scaledInteger(logicalLowers[j - n], bits) ?: return null
            } else {
                lower[j] = dv.integerLower(j, outwardRealUppers) ?: return null
            }
        }
        if (dv.hasUpper[j]) {
            if (j >= n) {
                upper[j] = scaledInteger(logicalUppers[j - n], bits) ?: return null
            } else {
                upper[j] = dv.integerUpper(j, outwardRealUppers) ?: return null
            }
        }
        if (dv.hasLower[j] && dv.hasUpper[j] && lower[j] > upper[j]) return null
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
            lower = lower,
            hasLower = dv.hasLower.copyOf(),
            rowGlobal = model.rowGlobal.copyOf(),
            rowStrict = model.rowStrict.copyOf(),
            rowPremises = model.rowPremises.copyOf(),
        ),
        1L shl bits,
        objConstant != null,
    )
}

private fun commonScale(
    model: LpModel,
    rhs: List<BigFraction>,
    logicalLowers: List<BigFraction>,
    logicalUppers: List<BigFraction>,
    objConstant: BigFraction,
): Int? {
    val dv = checkNotNull(model.doubleView)
    // Implicit logical columns absorb the row scale, so fractional logical costs cannot enter this route.
    if ((model.n until model.numVars).any { scaledInteger(dv.cost[it], 1.0) == null }) return null
    var exactRange = 0..MAX_DUAL_SCALE_BITS
    for (value in rhs) exactRange = exactRange.meet(scaleRange(value))
    for (value in logicalLowers) exactRange = exactRange.meet(scaleRange(value))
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
    if (!scaled.isFinite() || scaled != floor(scaled) || abs(scaled) >= MAX_EXACT_INTEGER_DOUBLE) return null
    if (value != 0.0 && scaled == 0.0) return null
    return scaled.toLong()
}

private fun scaledInteger(value: BigFraction, bits: Int): Long? {
    if (bits !in scaleRange(value)) return null
    return (value.num * (BIG_ONE shl bits) / value.den).toLongExact()
}

// The exponents k at which value·2ᵏ is an integer below MAX_EXACT_INTEGER_DOUBLE in magnitude: from the power of two in
// the denominator up to the headroom the numerator leaves. A denominator with an odd factor admits none.
private fun scaleRange(value: BigFraction): IntRange {
    if (value.isZero) return 0..MAX_DUAL_SCALE_BITS
    val need = value.denominatorBitLength() - 1
    val denominator = value.denominatorLongOrNull()
    if (denominator != null) {
        if ((denominator and (denominator - 1L)) != 0L) return IntRange.EMPTY
    } else if (value.den != BIG_ONE shl need) {
        return IntRange.EMPTY
    }
    return need..(EXACT_INT_BITS + need - value.numeratorBitLength())
}

private fun IntRange.meet(other: IntRange): IntRange = maxOf(first, other.first)..minOf(last, other.last)

private const val EXACT_INT_BITS = 53
