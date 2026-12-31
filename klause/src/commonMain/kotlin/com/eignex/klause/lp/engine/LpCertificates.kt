package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ExactSimplexBound
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.shl

internal fun certifyLpBound(
    model: LpModel,
    duals: DoubleArray,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    cancellation: ExecutionControl = ExecutionControl.Never,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    onMissingBound: ((column: Int, upper: Boolean, multipliers: List<BigFraction>) -> Unit)? = null,
): CertifiedLpBound? {
    if (cancellation() || duals.size != model.m || !model.finiteExactInput(cancellation)) return null
    if (!model.hasContinuous) {
        val certificate = policy.acceptNullable(
            LpCertifier.INTEGER,
            integerCertify(model, duals, tuning.defaultDualScaleBits, observer = observer),
        )
            ?: return null
        return CertifiedLpBound(certificate.exactObjectiveBound(), certificate)
    }
    // The same integer-multiplier Lagrangian, evaluated against exact IEEE input without decimal guessing.
    val bound = rationalLpBound(model, duals, cancellation, tuning.defaultDualScaleBits, onMissingBound)
    observer?.observe(LpCertifier.INTEGER, bound != null, LpScanCount(model).apply { scan() }.cost())
    return policy.acceptNullable(LpCertifier.INTEGER, bound)
}

private fun rationalLpBound(
    model: LpModel,
    duals: DoubleArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
    onMissingBound: ((column: Int, upper: Boolean, multipliers: List<BigFraction>) -> Unit)? = null,
): CertifiedLpBound? {
    if (duals.size != model.m || cancellation()) return null
    val rounded = roundDuals(model, duals, scaleBits) ?: return null
    val y = List(model.m) { row ->
        val weight = rounded.mult[row]
        if (weight == 0L) BigFraction.ZERO else BigFraction.of(weight, rounded.scale)
    }
    return certifiedLagrangian(
        model,
        y,
        cancellation,
        onMissingBound?.let { report -> { column, upper -> report(column, upper, y) } },
    )
}

// Rounded duals certify a bound just short of the optimum, or none when a free column stays uncancelled. When the float
// objective reaches the value the consumer needs, exact duals over the same support can close the difference.
@Suppress("LongParameterList")
internal fun certifyLpBoundAtTarget(
    model: LpModel,
    result: FloatLpResult,
    rounded: CertifiedLpBound?,
    target: BigFraction?,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    onDeclined: ((missingColumn: Int, missingUpper: Boolean, multipliers: List<BigFraction>?) -> Unit)? = null,
): CertifiedLpBound? {
    if (target == null || !result.optimal || !model.hasContinuous || cancellation()) return rounded
    if (rounded != null && rounded.value >= target) return rounded
    val objective = BigFraction.ofDouble(result.objective)?.let(model::sourceObjective) ?: return rounded
    if (objective.toDouble() < target.toDouble() - boundTargetTolerance()) return rounded
    val meter = ReconstructionMeter(limits, cancellation)
    val scans = LpScanCount(model)
    var budgetStopped = false
    var missingColumn = -1
    var missingUpper = false
    val solved = dualSupportMultipliers(model, result.duals, meter, tuning) { budgetStopped = true }
    val bound = solved?.let { y ->
        scans.scan(exactBits(y))
        certifiedLagrangian(model, y, cancellation) { column, upper ->
            missingColumn = column
            missingUpper = upper
        }
    }
    if (bound == null && !budgetStopped && !cancellation() &&
        (solved == null || missingColumn >= 0)
    ) {
        onDeclined?.invoke(missingColumn, missingUpper, solved)
    }
    val scanned = scans.cost()
    observer?.observe(
        LpCertifier.RATIONAL,
        bound != null,
        scanned.copy(work = saturatedAdd(scanned.work, meter.spentWork)),
    )
    val accepted = policy.acceptNullable(LpCertifier.RATIONAL, bound) ?: return rounded
    return if (rounded == null || accepted.value > rounded.value) accepted else rounded
}

private fun certifiedLagrangian(
    model: LpModel,
    multipliers: List<BigFraction>,
    cancellation: ExecutionControl,
    onMissingBound: ((column: Int, upper: Boolean) -> Unit)? = null,
): CertifiedLpBound? {
    var support: LpExactSupport? = null
    val value = exactLagrangian(model, multipliers, cancellation, { support = it }, onMissingBound) ?: return null
    return CertifiedLpBound(value, support = support, dualMultipliers = multipliers)
}

internal fun LpModel.exactConflictSupport(conflict: BigRationalConflict): LpExactSupport? {
    val state = exactState ?: return null
    val y = MutableList(m) { BigFraction.ZERO }
    for (i in conflict.rows.indices) y[conflict.rows[i]] -= conflict.multipliers[i]
    val sides = ArrayList<LpExactCitedSide>()
    for (j in 0 until numVars) {
        var coefficient = BigFraction.ZERO
        forEachRationalColumn(j) { row, a -> coefficient += y[row] * a }
        if (coefficient.isZero) continue
        val upper = coefficient.signum() > 0
        val side = if (upper) exactBounds(j).upper else exactBounds(j).lower
        if (side != null) sides += state.cite(j, upper, side)
    }
    return state.support(y, sides)
}

private fun LpExactState.support(y: List<BigFraction>, sides: List<LpExactCitedSide>): LpExactSupport {
    val n = model.n
    val rows = (
        y.indices.filter {
            !y[it].isZero
        } + sides.filter { it.column >= n }.map { it.column - n }
        ).distinct().sorted()
    return LpExactSupport(this, rows.map { it to model.row(it) }, sides)
}

private fun LpModel.objectiveMultipliers(multipliers: List<BigFraction>): List<BigFraction> {
    var repaired: MutableList<BigFraction>? = null
    for (row in 0 until m) {
        val slack = slackCol(row)
        val candidate = multipliers[row]
        val cost = exactCost(slack)
        if ((!hasFiniteLower(slack) && candidate < cost) || (!hasFiniteUpper(slack) && candidate > cost)) {
            val target = repaired ?: multipliers.toMutableList().also { repaired = it }
            target[row] = cost
        }
    }
    return repaired ?: multipliers
}

internal fun exactLagrangian(
    model: LpModel,
    multipliers: List<BigFraction>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    onSupport: ((LpExactSupport) -> Unit)? = null,
    onMissingBound: ((column: Int, upper: Boolean) -> Unit)? = null,
): BigFraction? {
    if (cancellation() || multipliers.size != model.m || !model.finiteExactInput(cancellation)) return null
    val stride = PollStride()
    val y = model.objectiveMultipliers(multipliers)
    val allZero = y.all { it.isZero }
    val state = model.exactState
    val sides = if (onSupport != null && state != null) ArrayList<LpExactCitedSide>() else null
    var value = model.exactConstant()
    for (j in 0 until model.numVars) {
        if (stride.due() && cancellation()) return null
        var reduced = model.exactCost(j)
        var stopped = false
        if (!allZero) {
            model.forEachRationalColumn(j) { row, a ->
                if (stride.due() && cancellation()) stopped = true
                if (!stopped) {
                    val weight = y[row]
                    if (!weight.isZero) reduced -= weight * a
                }
            }
        }
        if (stopped) return null
        val sign = reduced.signum()
        if (sign == 0) continue
        val upper = sign < 0
        val bounds = model.exactBounds(j)
        val side = (if (upper) bounds.upper else bounds.lower) ?: run {
            onMissingBound?.invoke(j, upper)
            return null
        }
        // Even a zero endpoint justifies the bound when the reduced cost is nonzero.
        if (state != null) sides?.add(state.cite(j, upper, side))
        if (!side.number.value.isZero) value += reduced * side.number.value
    }
    if (!allZero) {
        for (i in 0 until model.m) {
            if (stride.due() && cancellation()) return null
            val weight = y[i]
            if (!weight.isZero) value += weight * model.exactRhs(i)
        }
    }
    if (cancellation()) return null
    if (sides != null && state != null) onSupport?.invoke(state.support(y, sides))
    return model.sourceObjective(value)
}

internal fun certifyLpFarkas(
    model: LpModel,
    candidate: DoubleArray,
    onRoute: ((FarkasRoute) -> Unit)? = null,
    observer: LpCertificationObserver? = null,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): LongArray? {
    return observeLpClaim(LpClaim.CONTRADICTION, observer) { observation ->
        var route = FarkasRoute.NONE
        val scans = LpScanCount(model)
        val mechanismObserver = observation?.let { target ->
            object : LpCertificationObserver by target {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (certifier != LpCertifier.EXACT_FARKAS) target.observe(certifier, success, cost)
                }
            }
        }
        val ray = integerFarkasRay(
            model,
            candidate,
            scaleBits = tuning.defaultDualScaleBits,
            onRoute = { route = it },
            observer = mechanismObserver,
            scans = scans,
            tuning = tuning,
        )?.takeIf {
            scans.scan()
            sourceFarkasValid(model, it)
        }
        observation?.observe(LpCertifier.EXACT_FARKAS, ray != null, scans.cost())
        onRoute?.invoke(if (ray != null) route else FarkasRoute.NONE)
        return@observeLpClaim ray
    }
}

internal class CheckedStateFarkas(
    val conflict: BigRationalConflict,
    private val state: LpExactState,
) {
    fun support(): LpExactSupport = LpExactSupport(
        state,
        // Each logical column is a unit column, so its cited row is already in the multiplier support.
        conflict.rows.map { it to state.model.row(it) },
        conflict.bounds.map { cited ->
            val bounds = state.model.effectiveBounds(cited.column)
            state.cite(cited.column, cited.upper, requireNotNull(if (cited.upper) bounds.upper else bounds.lower))
        },
    )
}

internal fun exactStateConflict(
    model: LpModel,
    candidate: DoubleArray,
    scans: LpScanCount,
    meter: ReconstructionMeter = ReconstructionMeter(),
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): CheckedStateFarkas? {
    val state = model.exactState ?: return null
    if (!model.finiteExactInput() || candidate.size != model.m || candidate.any { !it.isFinite() }) return null
    val candidates = listOfNotNull(
        reconstructIntegerVector(
            candidate,
            maxDenominator = tuning.reconstructionMaxDenominator,
            maxTerms = tuning.reconstructionMaxTerms,
        ),
        roundDuals(model, candidate, tuning.defaultDualScaleBits)?.mult,
    )
    for (integers in candidates) {
        checkedStateFarkas(model, state, integers.map(BigFraction::ofLong), scans)?.let { return it }
    }
    val multipliers = farkasSupportMultipliers(model, candidate, meter, tuning) ?: return null
    return checkedStateFarkas(model, state, multipliers, scans)
}

private fun checkedStateFarkas(
    model: LpModel,
    state: LpExactState,
    multipliers: List<BigFraction>,
    scans: LpScanCount,
): CheckedStateFarkas? {
    val operandBits = exactBits(multipliers)
    for (sign in listOf(BigFraction.ONE, BigFraction.MINUS_ONE)) {
        val y = multipliers.map { it * sign }
        // Reserve a full-model scan for the dense candidate as well as its exact bound-side check.
        scans.scan(operandBits)
        val rows = IntArrayList()
        var rhs = BigFraction.ZERO
        for (row in y.indices) {
            val multiplier = y[row]
            if (multiplier.isZero) continue
            rows.add(row)
            rhs += multiplier * model.exactRhs(row)
        }
        val sides = ArrayList<ExactSimplexBound>()
        scans.scan(operandBits)
        if (model.contradictsExactBox(rhs, { model.combination(it, y) }) { column, upper ->
                sides += ExactSimplexBound(column, upper)
                true
            }
        ) {
            val conflict = BigRationalConflict(rows.toIntArray(), List(rows.size) { y[rows[it]] }, sides)
            return CheckedStateFarkas(conflict, state)
        }
    }
    return null
}

internal fun sourceFarkasValid(model: LpModel, ray: LongArray): Boolean {
    if (ray.size != model.m || !model.finiteExactInput()) return false
    var rhs = BigFraction.ZERO
    for (i in 0 until model.m) if (ray[i] != 0L) rhs -= BigFraction.ofLong(ray[i]) * model.exactRhs(i)
    val accumulator = Int128()
    return model.contradictsExactBox(rhs, {
        model.integerRayColumnCombination(it, ray, accumulator).negated()
    }) { _, _ -> true }
}

internal fun checkedLpConflict(model: LpModel, conflict: BigRationalConflict): Boolean {
    if (!model.finiteExactInput() || conflict.rows.size != conflict.multipliers.size) return false
    val multipliers = MutableList(model.m) { BigFraction.ZERO }
    var rhs = BigFraction.ZERO
    for (entry in conflict.rows.indices) {
        val row = conflict.rows[entry]
        if (row !in 0 until model.m) return false
        val multiplier = conflict.multipliers[entry]
        multipliers[row] += multiplier
        rhs += multiplier * model.exactRhs(row)
    }
    val lowerCited = BooleanArray(model.numVars)
    val upperCited = BooleanArray(model.numVars)
    for (bound in conflict.bounds) {
        if (bound.column !in 0 until model.numVars) return false
        if (bound.upper) upperCited[bound.column] = true else lowerCited[bound.column] = true
    }
    return model.contradictsExactBox(rhs, { model.combination(it, multipliers) }) { column, upper ->
        if (upper) upperCited[column] else lowerCited[column]
    }
}

private fun LpModel.combination(column: Int, multipliers: List<BigFraction>): BigFraction {
    var sum = BigFraction.ZERO
    forEachRationalColumn(column) { row, a ->
        val multiplier = multipliers[row]
        if (!multiplier.isZero) sum += multiplier * a
    }
    return sum
}

// Whether `rhs` lies below every Σⱼ `combination`(j)·zⱼ over the box, each side it reads accepted by `cite`.
private inline fun LpModel.contradictsExactBox(
    rhs: BigFraction,
    combination: (column: Int) -> BigFraction,
    cite: (column: Int, upper: Boolean) -> Boolean,
): Boolean {
    var minimum = BigFraction.ZERO
    var strict = false
    for (j in 0 until numVars) {
        val coefficient = combination(j)
        val sign = coefficient.signum()
        if (sign == 0) continue
        val upper = sign < 0
        val bounds = exactBounds(j)
        val side = (if (upper) bounds.upper else bounds.lower) ?: return false
        if (!cite(j, upper)) return false
        minimum += coefficient * side.number.value
        strict = strict || side.strict
    }
    return rhs < minimum || (rhs == minimum && strict)
}

internal fun checkedLpWitness(
    model: LpModel,
    primal: List<BigFraction>,
    meter: RefinementMeter? = null,
): ExactLpWitness? {
    if (primal.size != model.n) return null
    meter?.charge(model.n.toLong() + model.m, 16L * (model.n.toLong() + model.m))
    if (!model.finiteExactInput()) return null
    fun add(a: BigFraction, b: BigFraction): BigFraction = meter?.pointAdd(a, b) ?: a + b
    fun multiply(a: BigFraction, b: BigFraction): BigFraction = meter?.pointMultiply(a, b) ?: a * b
    fun subtract(a: BigFraction, b: BigFraction): BigFraction =
        if (b.isZero) a else add(a, meter?.number(b.negated()) ?: b.negated())
    val shifted = primal.mapIndexed { j, value -> subtract(value, model.exactShift(j)) }
    for (j in shifted.indices) {
        meter?.charge()
        if (!model.withinExactBounds(j, shifted[j], meter)) return null
    }
    val activity = MutableList(model.m) { BigFraction.ZERO }
    for (j in 0 until model.n) {
        model.forEachRationalColumn(j) { row, a ->
            meter?.charge()
            activity[row] = add(activity[row], multiply(a, shifted[j]))
        }
    }
    var objective = model.exactConstant()
    for (j in 0 until model.n) {
        meter?.charge()
        objective = add(objective, multiply(model.exactCost(j), shifted[j]))
    }
    for (row in 0 until model.m) {
        meter?.charge()
        val slack = subtract(model.exactRhs(row), activity[row])
        val column = model.slackCol(row)
        if (!model.withinExactBounds(column, slack, meter) ||
            (model.exactRowStrict(row) && slack.isZero)
        ) {
            return null
        }
        objective = add(objective, multiply(model.exactCost(column), slack))
    }
    val source = model.exactState?.model?.objective
    val sourceObjective = if (meter != null && source != null) {
        add(
            multiply(objective, meter.number(meter.number(source.scale.value).reciprocal())),
            source.externalConstant.value,
        )
    } else {
        model.sourceObjective(objective)
    }
    meter?.charge(model.n.toLong(), model.n.toLong() * 8L)
    return ExactLpWitness(primal.toList(), sourceObjective,
        checkedState = model.exactState.takeIf { meter != null },
        checkedBits = meter?.maxBits ?: Int.MAX_VALUE)
}

internal fun checkedLpUnboundedness(
    model: LpModel,
    witness: ExactLpWitness,
    direction: DoubleArray,
): ExactLpUnboundedness? {
    if (direction.size != model.n || direction.any { !it.isFinite() }) return null
    val point = checkedLpWitness(model, witness.primal) ?: return null
    val state = model.exactState
    if (state != null && point.primal.indices.any {
            state.model.column(it).integral && !point.primal[it].isInteger
        }
    ) {
        return null
    }
    val ray = direction.map { checkNotNull(BigFraction.ofDouble(it)) }
    if (state != null && ray.indices.any {
            state.model.column(
                it,
            ).integral && !ray[it].isInteger
        }
    ) {
        return null
    }
    val slackRay = MutableList(model.m) { BigFraction.ZERO }
    var improvement = BigFraction.ZERO
    for (j in 0 until model.n) {
        if (model.hasFiniteLower(j) && ray[j].signum() < 0) return null
        if (model.hasFiniteUpper(j) && ray[j].signum() > 0) return null
        model.forEachRationalColumn(j) { row, a -> slackRay[row] -= a * ray[j] }
        improvement += model.exactCost(j) * ray[j]
    }
    for (row in 0 until model.m) {
        if (model.hasFiniteLower(model.slackCol(row)) && slackRay[row].signum() < 0) return null
        if (model.hasFiniteUpper(model.slackCol(row)) && slackRay[row].signum() > 0) return null
        improvement += model.exactCost(model.slackCol(row)) * slackRay[row]
    }
    if (state != null) {
        for (row in slackRay.indices) {
            if (!state.model.column(model.n + row).integral) continue
            if (!slackRay[row].isInteger) return null
            var slackPoint = model.exactRhs(row)
            for (j in point.primal.indices) {
                model.forEachRationalColumn(j) { i, a ->
                    if (i == row) slackPoint -= a * (point.primal[j] - model.exactShift(j))
                }
            }
            if (!slackPoint.isInteger) return null
        }
    }
    return if (improvement.signum() < 0) ExactLpUnboundedness(point, ray) else null
}

internal fun LpModel.exactShift(j: Int): BigFraction = exactState?.model?.column(j)?.origin?.value
    ?: doubleView?.let { exactDouble(it.loShift[j]) }
    ?: BigFraction.ofLong(loShift[j])

internal fun LpModel.exactCost(j: Int): BigFraction = exactState?.model?.objective?.cost(j)?.value
    ?: doubleView?.let { exactDouble(it.cost[j]) }
    ?: BigFraction.ofLong(cost[j])

internal fun LpModel.exactUpper(j: Int): BigFraction = exactState?.model?.column(j)?.bounds?.upper?.number?.value
    ?: doubleView?.exactUpper(j)
    ?: BigFraction.ofLong(upper[j])

internal fun LpModel.exactRhs(i: Int): BigFraction = exactState?.model?.rhs(i)?.value
    ?: doubleView?.exactRhs(i)
    ?: BigFraction.ofLong(rhs[i])

internal fun LpModel.exactConstant(): BigFraction = exactState?.model?.objective?.constant?.value
    ?: doubleView?.exactObjConstant()
    ?: BigFraction.ofLong(objConstant)

internal fun LpModel.exactLower(j: Int): BigFraction = exactState?.model?.column(j)?.bounds?.lower?.number?.value
    ?: doubleView?.exactLower(j)
    ?: BigFraction.ofLong(lower[j])

internal fun LpModel.exactBounds(j: Int): ExactLpBounds {
    exactState?.model?.let { return it.effectiveBounds(j) }
    val bounds = ExactLpBounds(
        if (hasFiniteLower(j)) ExactLpSide(ExactLpNumber.of(exactLower(j))) else null,
        if (hasFiniteUpper(j)) ExactLpSide(ExactLpNumber.of(exactUpper(j))) else null,
    )
    return if (j >= n && exactRowStrict(j - n) && bounds.lower?.number?.value?.isZero == true) {
        bounds.copy(lower = bounds.lower.copy(strict = true))
    } else {
        bounds
    }
}

internal fun ExactLpModel.effectiveBounds(column: Int): ExactLpBounds {
    val bounds = column(column).bounds
    if (column < n || !row(column - n).strict) return bounds
    val lower = bounds.lower ?: return bounds
    return if (lower.number.value.isZero) bounds.copy(lower = lower.copy(strict = true)) else bounds
}

private fun LpModel.exactRowStrict(row: Int): Boolean = exactState?.model?.row(row)?.strict ?: rowStrict[row]

internal fun LpModel.withinExactBounds(j: Int, value: BigFraction, meter: RefinementMeter? = null): Boolean {
    val bounds = exactBounds(j)
    meter?.pointVisit(value)
    bounds.lower?.let {
        if ((meter?.pointCompare(value, it.number.value) ?: value.compareTo(it.number.value)) < 0 ||
            (it.strict && value == it.number.value)
        ) {
            return false
        }
    }
    bounds.upper?.let {
        if ((meter?.pointCompare(value, it.number.value) ?: value.compareTo(it.number.value)) > 0 ||
            (it.strict && value == it.number.value)
        ) {
            return false
        }
    }
    return true
}

internal fun LpModel.sourceObjective(value: BigFraction): BigFraction = exactState?.model?.objective?.let {
    value * it.scale.value.reciprocal() + it.externalConstant.value
} ?: value

internal fun LpModel.finiteExactInput(cancellation: ExecutionControl = ExecutionControl.Never): Boolean {
    if (cancellation()) return false
    val stride = if (cancellation === ExecutionControl.Never) null else PollStride()
    if (exactState != null) return exactState.model.n == n && exactState.model.m == m
    if (n < 0 || m < 0 || n > Int.MAX_VALUE - m) return false
    if (colContinuous.size != n ||
        rowStrict.size != m || rowGlobal.size != m || rowPremises.size != m || tag.size != n || flippedRhs.size != m
    ) {
        return false
    }
    if (rowPremises.any {
            it != null && (
                it.vars.size != it.isUpper.size || it.vars.size != it.thresholds.size ||
                    it.vars.any { variable -> variable < 0 } || it.boolLits.any { literal -> literal < 0 }
                )
        }
    ) {
        return false
    }
    val dv = doubleView
    val pointers = dv?.colPtr ?: csc.colPtr
    val rows = dv?.rowIdx ?: csc.rowIdx
    val count = dv?.colVal?.size ?: csc.colVal.size
    if (pointers.size != n + 1 || pointers[0] != 0 || pointers[n] != count || rows.size != count) return false
    for (j in 0 until n) {
        if (stride?.due() == true && cancellation()) return false
        if (pointers[j] > pointers[j + 1] || pointers[j] < 0 || pointers[j + 1] > count) return false
        var previous = -1
        for (entry in pointers[j] until pointers[j + 1]) {
            if (stride?.due() == true && cancellation()) return false
            if (rows[entry] !in 0 until m || rows[entry] <= previous) return false
            previous = rows[entry]
        }
    }
    if (dv == null) {
        return rhs.size == m && cost.size == numVars && lower.size == numVars && hasLower.size == numVars &&
            upper.size == numVars && hasUpper.size == numVars && loShift.size == n &&
            (0 until numVars).all { !(hasLower[it] && hasUpper[it]) || lower[it] <= upper[it] }
    }
    if (dv.inexactCoefficients) return false
    return dv.rhs.size == m && dv.cost.size == numVars && dv.lower.size == numVars && dv.hasLower.size == numVars &&
        dv.upper.size == numVars && dv.hasUpper.size == numVars && dv.loShift.size == n &&
        dv.colVal.all { it.isFinite() } && dv.rhs.all { it.isFinite() } && dv.cost.all { it.isFinite() } &&
        dv.loShift.all { it.isFinite() } && dv.objConstant.isFinite() &&
        dv.lower.indices.all { !dv.hasLower[it] || dv.lower[it].isFinite() } &&
        dv.upper.indices.all { !dv.hasUpper[it] || dv.upper[it].isFinite() } &&
        (0 until numVars).all { !(dv.hasLower[it] && dv.hasUpper[it]) || dv.lower[it] <= dv.upper[it] }
}

internal fun exactDouble(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))

internal fun LpModel.integerRayColumnCombination(column: Int, ray: LongArray, accumulator: Int128): BigFraction {
    if (column >= n) return BigFraction.ofLong(ray[column - n])
    val source = exactState?.model
    if (source != null) {
        val entries = source.columnEntries(column)
        accumulator.clear()
        for (index in entries.indices) {
            val entry = entries[index]
            val weight = ray[entry.row]
            if (weight == 0L) continue
            val value = entry.number.exactLong() ?: return rationalRayColumnCombination(column, ray)
            accumulator.addProduct(weight, value)
            if (accumulator.overflow) return rationalRayColumnCombination(column, ray)
        }
        if (accumulator.fitsLong()) return BigFraction.ofLong(accumulator.toLong())
        return BigFraction.ofInteger((bigIntOf(accumulator.hi) shl 64) + bigIntOf(accumulator.lo.toULong()))
    }
    return rationalRayColumnCombination(column, ray)
}

private fun LpModel.rationalRayColumnCombination(column: Int, ray: LongArray): BigFraction {
    var result = BigFraction.ZERO
    forEachRationalColumn(column) { row, coefficient ->
        if (ray[row] != 0L) result += BigFraction.ofLong(ray[row]) * coefficient
    }
    return result
}

internal inline fun ExactLpModel.forEachRationalColumn(j: Int, action: (Int, BigFraction) -> Unit) {
    if (j >= n) action(j - n, BigFraction.ONE)
    else for (entry in columnEntries(j)) action(entry.row, entry.number.value)
}

internal inline fun LpModel.forEachRationalColumn(j: Int, action: (Int, BigFraction) -> Unit) {
    if (j >= n) {
        action(j - n, BigFraction.ONE)
    } else {
        val source = exactState?.model
        if (source != null) {
            source.forEachRationalColumn(j, action)
            return
        }
        val dv = doubleView
        if (dv == null) {
            forEachInColumn(j) { row, a -> action(row, BigFraction.ofLong(a)) }
        } else {
            for (p in dv.colPtr[j] until dv.colPtr[j + 1]) action(dv.rowIdx[p], exactDouble(dv.colVal[p]))
        }
    }
}

internal fun LpModel.hasIntegralObjective(): Boolean {
    if (!finiteExactInput()) return false
    exactState?.model?.let { source ->
        val scale = source.objective.scale.value.reciprocal()
        var constant = source.objective.constant.value * scale + source.objective.externalConstant.value
        for (j in 0 until numVars) {
            val c = source.objective.cost(j).value * scale
            if (c.isZero) continue
            if (j >= n || !source.column(j).integral || !c.isInteger) return false
            constant -= c * source.column(j).origin.value
        }
        return constant.isInteger
    }
    if (doubleView == null) return cost.indices.all { cost[it] == 0L || (it < n && !colContinuous[it]) }
    var sourceConstant = exactConstant()
    for (j in 0 until numVars) {
        val c = exactCost(j)
        if (c.isZero) continue
        if (j >= n || colContinuous[j] || !c.isInteger) return false
        sourceConstant -= c * exactShift(j)
    }
    return sourceConstant.isInteger
}

// A bounded value snapshot prevents sibling, objective and premise changes from reusing counters.
internal class LpCounterResults {
    private var state: LpExactState? = null
    private var key: ByteArray? = null
    private var evidence: CertifiedLpResult? = null
    private var acceptedBy: LpCertificationPolicy? = null
    var storageDeclined: Boolean = false
        private set

    fun declineStorage() {
        storageDeclined = true
        state = null
        key = null
        evidence = null
        acceptedBy = null
    }

    fun read(model: LpModel, policy: LpCertificationPolicy): CertifiedLpResult? {
        val exact = model.exactState
        if (exact != null && state === exact && acceptedBy === policy &&
            policy === ProductionLpCertificationPolicy
        )
            return evidence
        val current = if (exact == null) keyOf(model) else null
        if (policy !== ProductionLpCertificationPolicy || current == null ||
            key?.contentEquals(current) != true || acceptedBy !== policy || state !== model.exactState
        ) {
            state = null
            key = null
            evidence = null
            acceptedBy = null
            return null
        }
        return evidence
    }

    fun remember(model: LpModel, result: CertifiedLpResult, policy: LpCertificationPolicy) {
        if (policy !== ProductionLpCertificationPolicy || (result.witness == null && result.bound == null)) return
        val exact = model.exactState
        val current = if (exact == null) keyOf(model) else null
        if ((exact == null && current == null) || (exact != null && !admitsPackage(model, result))) {
            declineStorage()
            return
        }
        storageDeclined = false
        state = model.exactState
        key = current
        // No float vectors, lazy model views, candidate rejections or infeasibility claims are cached.
        evidence = CertifiedLpResult(null, result.bound, result.witness, null, null, false, { null })
        acceptedBy = policy
    }

    private fun keyOf(model: LpModel): ByteArray? = exactLpStateKey(model).also { storageDeclined = it == null }

    private fun admitsPackage(model: LpModel, result: CertifiedLpResult): Boolean {
        // Immutable state identity already covers all source rows, premises, bounds and objective authority.
        // Reserve the retained vectors and support separately from that shared authority.
        val units = model.m.toLong() * 2L + model.numVars.toLong() * 4L + (result.witness?.primal?.size ?: 0)
        if (units > MAX_EXACT_STATE_KEY_VALUES) return false
        var bytes = units * 8L
        fun admits(value: BigFraction): Boolean {
            bytes += (value.numeratorBitLength().toLong() + value.denominatorBitLength() + 7L) / 8L
            return bytes <= 64L * 1024L
        }
        if (result.witness?.let { point -> !admits(point.objective) || point.primal.any { !admits(it) } } == true) {
            return false
        }
        return result.bound?.let { bound ->
            admits(bound.value) && bound.dualMultipliers?.all(::admits) != false
        } != false
    }
}

internal fun exactLpStateKey(model: LpModel): ByteArray? {
    model.exactState?.let { return LpExactCapture.stateKey(it) }
    var size = model.n.toLong() * 16 + model.m.toLong() * 16 + model.csc.colVal.size.toLong() * 3
    model.doubleView?.let { size += it.colVal.size.toLong() * 3 }
    for (premises in model.rowPremises) {
        if (premises != null) {
            size += premises.vars.size.toLong() * 3 + premises.boolLits.size
        }
    }
    if (size > MAX_EXACT_STATE_KEY_VALUES) return null
    val captured = LpCapturedModel.captureOrNull(model) ?: return null
    return CaptureWriter().apply { model(captured) }.toByteArray()
}

internal fun exactLpStateKey(model: ExactLpModel): ByteArray? {
    if (model.keySize > MAX_EXACT_STATE_KEY_VALUES) return null
    val state = LpExactState(model)
    if (state.toWorkingModel() == null) return null
    return LpExactCapture.stateKey(state)
}
