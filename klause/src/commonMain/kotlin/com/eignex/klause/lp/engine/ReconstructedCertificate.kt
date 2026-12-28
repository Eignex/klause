package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ExactSimplexBound
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.toLongExact

private class ReconstructedPoint(
    val witness: ExactLpWitness,
    val coordinates: List<BigFraction>,
)

private class ReconstructedDual(
    val value: BigFraction,
    val selectedCosts: List<BigFraction>,
    val selected: List<ExactSimplexBound>,
    val strict: Boolean,
)

private class ReconstructionVerifier(
    private val a: ReconstructionAuthority,
    private val meter: ReconstructionMeter,
) {
    var pointRejection: LpPointRejection? = null
        private set

    private fun from(value: BigFraction): BigFraction = meter.fraction(value)
    private fun plus(x: BigFraction, y: BigFraction): BigFraction = meter.fraction(x + y)
    private fun minus(x: BigFraction, y: BigFraction): BigFraction = meter.fraction(x - y)
    private fun times(x: BigFraction, y: BigFraction): BigFraction = meter.fraction(x * y)
    private fun reciprocal(x: BigFraction): BigFraction = meter.fraction(x.reciprocal())
    private fun sign(x: BigFraction): Int {
        meter.step()
        return x.signum()
    }
    private fun compare(x: BigFraction, y: BigFraction): Int = sign(minus(x, y))

    fun point(primal: List<BigFraction>, compact: Boolean): ReconstructedPoint? {
        meter.storage(a.size.toLong() * 32L)
        val x = primal.map { from(it) }.toMutableList()
        x.addAll(activities(x))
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
        val coordinates = List(if (compact) a.n else x.size) { column ->
            meter.fraction(x[column])
        }
        if (compact) {
            // These logical coordinates have already been checked exactly and a point-only claim cannot consume them.
            for (column in a.n until x.size) {
                val logical = x[column]
                val word = logical.toLongExactOrNull()
                if (word != null) meter.accountExportedInteger(word)
                else meter.fraction(logical)
            }
        }
        val sourcePrimal = List(a.n) {
            if (a.origins[it].isZero) {
                meter.step()
                coordinates[it]
            } else meter.fraction(plus(x[it], from(a.origins[it])))
        }
        return ReconstructedPoint(a.witness(sourcePrimal, meter.fraction(sourceObjective)), coordinates)
    }

    // Integral terms may use checked signed words without losing exactness. Overflow or
    // fractional coordinates keep the exact rational calculation.
    private fun activities(point: List<BigFraction>): List<BigFraction> {
        val slack = a.rhs.map { from(it) }.toMutableList()
        val useWords = meter.limits.maxBits >= Long.SIZE_BITS
        for (column in point.indices) {
            val value = point[column]
            val entries = a.matrix[column]
            if (value.isZero) {
                meter.step(entries.size.toLong())
                continue
            }
            val coordinate = if (useWords) value.toLongExactOrNull() else null
            for ((row, coefficient) in entries) {
                val current = slack[row]
                val currentWord = if (coordinate != null) current.toLongExactOrNull() else null
                val integral = if (coordinate != null && currentWord != null) {
                    integralActivity(currentWord, coefficient, coordinate)
                } else null
                slack[row] = integral ?: minus(current, times(from(coefficient), value))
            }
        }
        return slack
    }

    private fun integralActivity(current: Long, coefficient: BigFraction, coordinate: Long): BigFraction? {
        val product = when {
            coefficient === BigFraction.ONE -> coordinate
            coefficient === BigFraction.MINUS_ONE -> {
                if (coordinate == Long.MIN_VALUE) return null
                -coordinate
            }

            else -> {
                val integer = coefficient.toLongExactOrNull() ?: return null
                mulExactOrNull(integer, coordinate) ?: return null
            }
        }
        val activity = subExactOrNull(current, product) ?: return null
        meter.step(2L)
        meter.recordIntegralActivity(product, activity)
        val result = BigFraction.ofLong(activity)
        meter.admitFixedBits(result.maxBitLength())
        return result
    }

    private fun reducedCost(column: Int, cost: BigFraction, y: List<BigFraction>): BigFraction {
        if (column >= a.n) {
            val multiplier = y[column - a.n]
            if (multiplier.isZero) {
                meter.step()
                return cost
            }
            // Logical columns form the identity. Charge the coefficient and product in matrix order.
            meter.fraction(BigFraction.ONE)
            return minus(cost, meter.fraction(multiplier))
        }
        var reduced = cost
        val entries = a.matrix[column]
        for (i in entries.indices) {
            val (row, coefficient) = entries[i]
            val multiplier = y[row]
            if (multiplier.isZero) meter.step() else reduced = minus(reduced, times(multiplier, from(coefficient)))
        }
        return reduced
    }

    fun dual(y: List<BigFraction>, ray: Boolean): ReconstructedDual? {
        meter.storage((a.m.toLong() + a.size) * 48L)
        for (i in y.indices) from(y[i])
        var value = if (ray) from(BigFraction.ZERO) else from(a.constant)
        if (!a.hasOpenStructuralBounds) {
            for (i in y.indices) {
                if (y[i].isZero || a.rhs[i].isZero) meter.step()
                else value = plus(value, times(y[i], from(a.rhs[i])))
            }
        }
        // Only a nonzero reduced cost cites a bound and participates in the complementarity check.
        val selectedCosts = ArrayList<BigFraction>()
        val selected = ArrayList<ExactSimplexBound>()
        var strict = false
        for (j in 0 until a.size) {
            val d = reducedCost(j, from(if (ray) BigFraction.ZERO else a.costs[j]), y)
            val sign = sign(d)
            if (sign != 0) {
                val upper = sign < 0
                val side = (if (upper) a.bounds[j].upper else a.bounds[j].lower) ?: run {
                    meter.dualRejection = ReconstructionDualRejection(j, upper, meter.fraction(d))
                    return null
                }
                if (!a.hasOpenStructuralBounds) {
                    if (side.number.value.isZero) meter.step()
                    else value = plus(value, times(d, from(side.number.value)))
                }
                selected += ExactSimplexBound(j, upper)
                selectedCosts += d
                strict = strict || side.strict
            }
            meter.fraction(d)
        }
        if (a.hasOpenStructuralBounds) {
            for (i in y.indices) {
                if (y[i].isZero || a.rhs[i].isZero) meter.step()
                else value = plus(value, times(y[i], from(a.rhs[i])))
            }
            for (i in selected.indices) {
                meter.step()
                val cited = selected[i]
                val side = requireNotNull(
                    if (cited.upper) a.bounds[cited.column].upper else a.bounds[cited.column].lower,
                )
                if (side.number.value.isZero) meter.step()
                else value = plus(value, times(selectedCosts[i], from(side.number.value)))
            }
        }
        if (!ray) value = plus(times(value, reciprocal(from(a.scale))), from(a.external))
        return ReconstructedDual(meter.fraction(value), selectedCosts, selected, strict)
    }
}

internal fun classifyPointRejection(column: Int, structuralColumns: Int, strictEndpoint: Boolean): LpPointRejection =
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
    private val compactPoint: Boolean = false,
    private val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    var pointRejection: LpPointRejection? = null
        private set
    var point: ReconstructedPoint? = null
    var bound: CertifiedLpBound? = null
    var dual: ReconstructedDual? = null
    var conflict: BigRationalConflict? = null
    var conflictSupport: LpExactSupport? = null
    var complementary = false
    var boundUsesBasis = false
        private set

    fun point(candidate: List<BigFraction>) {
        meter.phase = ReconstructionPhase.POINT
        meter.pointChecks++
        val verifier = ReconstructionVerifier(a, meter)
        val checked = verifier.point(candidate, compactPoint)
            .also { pointRejection = verifier.pointRejection } ?: return
        meter.step()
        meter.pointSuccesses++
        if (point == null || checked.witness.objective < requireNotNull(point).witness.objective) {
            point = checked
        }
    }

    fun dual(candidate: List<BigFraction>, ray: Boolean, usesBasis: Boolean = false, basis: Basis? = null) {
        meter.phase = if (ray) ReconstructionPhase.RAY else ReconstructionPhase.DUAL
        if (ray) meter.rayChecks++ else meter.dualChecks++
        val checked = ReconstructionVerifier(a, meter).dual(candidate, ray) ?: run {
            if (usesBasis) meter.basisDualRejection = meter.dualRejection?.let {
                it.copy(basic = basis?.status?.get(it.column) == VarStatus.BASIC)
            }
            return
        }
        if (ray && !(checked.value.signum() > 0 || (checked.value.isZero && checked.strict))) return
        val support = a.support(candidate, checked.selected)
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

    fun attained(): Boolean {
        val x = point ?: return false
        val y = dual ?: return false
        if (x.witness.objective != y.value) return false
        for (i in y.selected.indices) {
            val side = y.selected[i]
            val endpoint = requireNotNull(if (side.upper) a.bounds[side.column].upper else a.bounds[side.column].lower)
            val movement = meter.fraction(x.coordinates[side.column] - endpoint.number.value)
            if (!meter.fraction(y.selectedCosts[i] * movement).isZero) return false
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
            return reconstructBasisDual(a, basis, layout, candidate, meter, tuning.openPivotMaxCells)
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

    private fun endpoint(j: Int, status: VarStatus): BigFraction? {
        meter.step()
        val b = a.bounds[j]
        return when (status) {
            VarStatus.AT_LOWER -> b.lower?.takeUnless { compactPoint && it.strict }?.number?.value
            VarStatus.AT_UPPER -> b.upper?.takeUnless { compactPoint && it.strict }?.number?.value
            VarStatus.FIXED -> if (b.fixed) {
                b.lower?.takeUnless { compactPoint && (it.strict || b.upper?.strict == true) }?.number?.value
            } else null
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
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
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
    tuning = tuning,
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
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ReconstructionLimits = ReconstructionLimits(),
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): ReconstructedCertificate = reconstructCandidates(
    model.n, model.m, primal?.size ?: 0, duals?.size ?: 0, 0,
    primal?.let { values -> { meter -> values.map(meter::fraction) } },
    duals?.let { values -> { meter -> values.map(meter::fraction) } },
    null,
    basis, cancellation, limits,
    capture = { ReconstructionAuthority(model, it, includePremises = duals != null) },
    tuning = tuning,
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
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    validate: (ReconstructionMeter) -> Unit = {},
): ReconstructedCertificate {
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
        val current = ReconstructionRun(
            authority, meter,
            compactPoint = goal == ReconstructionGoal.POINT && duals == null && ray == null,
            tuning = tuning,
        )
        run = current
        meter.storage((primalSize.toLong() + dualSize + raySize) * 24L)
        val x = primal?.let { values ->
            values(meter).mapIndexed { j, value -> meter.fraction(value - authority.origins[j]) }
        }
        fun checkPoint() {
            if (x == null) return
            current.point(x)
            if (goal != ReconstructionGoal.POINT || current.point == null) {
                current.seated(x, basis)?.takeIf { it != x }?.let { current.point(it) }
            }
        }
        if (goal == ReconstructionGoal.POINT) checkPoint()
        val pointComplete = goal == ReconstructionGoal.POINT && current.point != null
        val y = if (pointComplete) null else duals?.invoke(meter)?.let {
            if (goal == ReconstructionGoal.BOUND) repairBoundMultipliers(authority, it, meter) else it
        }
        val rho = if (pointComplete) null else ray?.invoke(meter)
        if (goal != ReconstructionGoal.POINT) checkPoint()
        if (y != null) current.dual(y, ray = false)
        if (rho != null && current.point == null) {
            current.dual(rho, ray = true)
            if (current.conflict == null) current.dual(rho.map { meter.fraction(it.negated()) }, ray = true)
        }
        if (!current.attained() && current.conflict == null &&
            (goal != ReconstructionGoal.POINT || current.point == null) &&
            (goal != ReconstructionGoal.BOUND || (current.bound == null && limits.maxAttempts > 0))
        ) {
            var violation = if (goal == ReconstructionGoal.BOUND) null else
                reconstructionViolation(authority, x, y ?: rho, ray = y == null && rho != null, meter)
            var scheduledDenominator: BigInt? = null
            var round = 0
            for (attempt in 0 until limits.maxAttempts) {
                val repairBasis = goal == ReconstructionGoal.BOUND &&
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
                val denominator = scheduledDenominator ?: (if (defect.isZero) {
                    tuning.reconstructionFloor
                } else {
                    reconstructionDenominator(
                        defect,
                        BigFraction.ofLong(2L),
                        meter,
                        tuning.reconstructionFloor,
                    )
                }).also { scheduledDenominator = it }
                if (!repairBasis) meter.attempts++
                if (x != null) {
                    reconstructExactVector(x, denominator, meter)?.let { current.point(it) }
                    if (goal != ReconstructionGoal.POINT || current.point == null) {
                        current.reconstructedSeated(x, basis, denominator)?.let { current.point(it) }
                    }
                }
                if (y != null && (goal != ReconstructionGoal.POINT || current.point == null)) {
                    if (goal != ReconstructionGoal.BOUND || current.bound == null) {
                        val vector = reconstructExactVector(y, denominator, meter)
                            ?: if (goal == ReconstructionGoal.BOUND) {
                                reconstructRationalEntries(y, denominator, meter, tuning.reconstructionMaxTerms)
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
                        ?: reconstructRationalEntries(rho, denominator, meter, tuning.reconstructionMaxTerms)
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
                    (goal == ReconstructionGoal.POINT && current.point != null) ||
                    denominator <= tuning.reconstructionFloor ||
                    attempt + 1 >= limits.maxAttempts ||
                    round == Int.MAX_VALUE
                ) break
                val next = nextReconstructionRound(round)
                meter.phase = ReconstructionPhase.SCHEDULE
                scheduledDenominator = decayReconstructionDenominator(
                    denominator,
                    next - round,
                    meter,
                    tuning.reconstructionFloor,
                )
                round = next
            }
        }
        if (current.point == null && current.bound == null && current.conflict == null) {
            decline = ReconstructionDecline.CANDIDATE
        }
    } catch (stop: ReconstructionStop) {
        decline = stop.reason
    }
    return reconstructed(run, decline, meter, cancellation)
}

private fun reconstructed(
    checked: ReconstructionRun?,
    stopped: ReconstructionDecline?,
    meter: ReconstructionMeter,
    cancellation: ExecutionControl,
): ReconstructedCertificate {
    val cancelled = stopped == ReconstructionDecline.CANCELLED || cancellation()
    val decline = if (cancelled) ReconstructionDecline.CANCELLED else stopped
    val run = checked.takeUnless { cancelled }
    return ReconstructedCertificate(
        run?.point?.witness,
        run?.bound,
        run?.conflict,
        run?.conflictSupport,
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
    maxTerms: Int = LpEngineTuning.DEFAULT.reconstructionMaxTerms,
): List<BigFraction>? {
    meter.phase = ReconstructionPhase.VECTOR
    meter.storage(values.size.toLong() * 32L)
    val limit = if (denominator.magnitudeBitLength() > 63) Long.MAX_VALUE else denominator.toLongExact()
    return values.mapIndexed { row, value ->
        meter.step()
        val floating = value.toDouble()
        val part = reconstructRational(
            floating,
            maxDenominator = limit,
            tolerance = RECONSTRUCTION_TOLERANCE * maxOf(1.0, kotlin.math.abs(floating)),
            maxTerms = maxTerms,
            onStep = { meter.step() },
        )
        if (part == null) {
            meter.entryRejection = ReconstructionEntryRejection(row, value)
            reconstructExactVector(listOf(value), denominator, meter)?.single() ?: return null
        } else {
            meter.fraction(BigFraction.of(part.numerator, part.denominator))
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
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ReconstructionLimits = ReconstructionLimits(),
): ReconstructedCertificate = verifyRationalCertificate(
    model.n, model.m, sourcePrimal, duals, ray, cancellation, limits,
) { ReconstructionAuthority(model, it) }

internal fun verifyRationalCertificate(
    state: LpExactState,
    sourcePrimal: List<BigFraction>?,
    ray: List<BigFraction>?,
    cancellation: ExecutionControl,
    limits: ReconstructionLimits,
): ReconstructedCertificate = verifyRationalCertificate(
    state.model.n, state.model.m, sourcePrimal, null, ray, cancellation, limits,
) { ReconstructionAuthority(state, it) }

private inline fun verifyRationalCertificate(
    columns: Int,
    rows: Int,
    sourcePrimal: List<BigFraction>?,
    duals: List<BigFraction>?,
    ray: List<BigFraction>?,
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
            )
        }
        duals?.let { current.dual(it.map { value -> meter.fraction(value) }, ray = false) }
        if (ray != null && current.point == null) {
            val candidate = ray.map { meter.fraction(it) }
            current.dual(candidate, ray = true)
            if (current.conflict == null) current.dual(candidate.map { meter.fraction(it.negated()) }, ray = true)
        }
        current.attained()
        if (current.point == null && current.bound == null && current.conflict == null) {
            decline = ReconstructionDecline.CANDIDATE
        }
    } catch (stop: ReconstructionStop) {
        decline = stop.reason
    }
    return reconstructed(run, decline, meter, cancellation)
}

// Reports the certificate that `check` returns as one claim, unless `observer` already reports a claim.
private inline fun observedCertificate(
    claim: LpClaim,
    observer: LpCertificationObserver?,
    check: (LpCertificationObserver?) -> ReconstructedCertificate,
): ReconstructedCertificate {
    val observation = observer?.takeUnless { it is LpClaimObservation }?.let { LpClaimObservation(claim, it) }
    val checked = check(observation ?: observer)
    observation?.finish(CertifiedLpResult(null, checked.bound, null, null, checked.conflict,
        false, { null }, reconstruction = checked.metrics))
    return checked
}

internal fun certifyLpConflictOnly(
    model: LpModel,
    ray: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): ReconstructedCertificate = observedCertificate(LpClaim.CONTRADICTION, observer) { observation ->
    val timer = LpPhaseTimer(observation, LpSolvePhase.CONFLICT_CERTIFICATE)
    val checked = reconstructCertificate(
        model, ray = ray, cancellation = cancellation, limits = limits, tuning = tuning,
    )
    val metrics = checked.metrics
    val conflict = checked.conflict
    val accepted = policy.acceptNullable(LpCertifier.RATIONAL, conflict)
    if (conflict != null && accepted == null) (observation as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    observation?.observe(LpCertifier.RATIONAL, conflict != null, LpCertifierCost.Metered(metrics.work))
    timer.finish(metrics.decline?.name ?: if (accepted != null) "CONFLICT" else "REFUSED", metrics.work)
    ReconstructedCertificate(null, null, accepted, checked.conflictSupport.takeIf { accepted != null },
        false, metrics)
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

internal fun certifyLpIntegerBoundOnly(
    model: LpModel,
    duals: DoubleArray,
    limits: ReconstructionLimits,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): ReconstructedCertificate = observedCertificate(LpClaim.BOUND, observer) { observation ->
    val timer = LpPhaseTimer(observation, LpSolvePhase.BOUND_CERTIFICATE)
    val meter = ReconstructionMeter(limits, cancellation)
    var bound: CertifiedLpBound? = null
    var decline: ReconstructionDecline? = null
    try {
        admitIntegerBoundInput(model, duals, meter)
        meter.phase = ReconstructionPhase.DUAL
        meter.dualChecks++
        val certificate = integerCertifyUnchecked(
            model, duals, tuning.defaultDualScaleBits, scan = { meter.step(4L) },
        )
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
    if (bound != null && accepted == null) (observation as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    val result = if (cancellation()) {
        decline = ReconstructionDecline.CANCELLED
        (observation as? LpClaimObservation)?.refuse("CANCELLED")
        null
    } else accepted
    val metrics = meter.snapshot(decline)
    observation?.observe(LpCertifier.INTEGER, bound != null, LpCertifierCost.Metered(metrics.work))
    timer.finish("INTEGER_${decline?.name ?: if (result != null) "BOUND" else "REFUSED"}", metrics.work)
    ReconstructedCertificate(null, result, null, null, false, metrics)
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
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): ReconstructedCertificate = observedCertificate(LpClaim.BOUND, observer) { observation ->
    val timer = LpPhaseTimer(observation, LpSolvePhase.BOUND_CERTIFICATE)
    val checked = reconstructCandidates(
        model.n, model.m, 0, duals.size, 0, null,
        { meter -> reconstructIeee(duals, meter) }, null, basis, cancellation, limits,
        { ReconstructionAuthority(model, it) },
        goal = ReconstructionGoal.BOUND,
        inputObserver = observation,
        tuning = tuning,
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
    if (bound != null && accepted == null) (observation as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    observation?.observe(LpCertifier.RATIONAL, bound != null, LpCertifierCost.Metered(metrics.work - metrics.basisWork))
    if (metrics.basisWork > 0L) {
        observation?.observe(LpCertifier.EXACT_BASIS, bound != null && checked.boundUsesBasis,
            LpCertifierCost.Metered(metrics.basisWork))
    }
    timer.finish(metrics.decline?.name ?: if (accepted != null) "BOUND" else "REFUSED", metrics.work)
    ReconstructedCertificate(null, accepted, null, null, false, metrics,
        boundUsesBasis = accepted != null && checked.boundUsesBasis)
}
