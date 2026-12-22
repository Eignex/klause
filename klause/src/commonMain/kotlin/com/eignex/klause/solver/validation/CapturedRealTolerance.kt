package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.outwardRealBox
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.ir.authoredSize
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal fun Factor.hasCapturedLinearTolerance(): Boolean = this is Linear

private val STRICT_REAL_MARGIN = BigFraction.of(1L, 1_000_000L)
private val STRICT_MARGIN_SLACK_FRACTION = BigFraction.of(1L, 10L)

// A positive tolerance uses MiniZinc's float_lt_EPS margin independently of its feasibility slack.
internal fun SourceTolerance?.strictMargin(): BigFraction =
    if (this == null || isExact) BigFraction.ZERO else STRICT_REAL_MARGIN

// The strict margin in source units on row `factorId` of `rowScale`: `margin * 2^-p`, matching the
// LP engine's equilibration so scaled coefficients keep a `1e-6` separation on the equilibrated row.
internal fun strictRowMargin(
    margin: BigFraction,
    rowScale: ToleranceRowScale?,
    factorId: Int,
): BigFraction = if (margin.isZero) BigFraction.ZERO else absoluteRowSlack(margin, rowScale?.exponent(factorId) ?: 0)

// Whether this relation is an unconditional strict row over real coordinates that a positive `margin` states as a
// closed margin row `a·x <= b - margin * 2^-p`. Acceptance caps its slack at a tenth of that margin so the boundary
// `a·x = b` stays refused.
internal fun Factor.statesStrictMargin(margin: BigFraction): Boolean =
    margin > BigFraction.ZERO && this is Linear && isUnconditional && isSingleComparison &&
        realConstants?.strict == true

// The closed row a strict row states under a positive `margin`: `a·x <= b - margin`, or `a·x >= b + margin`.
internal fun ExactComparison.withMargin(margin: BigFraction): ExactComparison {
    require(strict && (op == LinearOp.LE || op == LinearOp.GE)) { "only a strict inequality keeps a margin" }
    return ExactComparison(ordered, if (op == LinearOp.LE) bound - margin else bound + margin, op, false, hasReals)
}

// The closed source row a strict `Linear` states under a positive `margin`, over the same coordinates.
internal fun Linear.marginRow(margin: BigFraction): Linear {
    val constants = checkNotNull(realConstants) { "only a real row keeps a margin" }
    val coefficients = List(size) { index -> checkNotNull(constants.exactCoeff(index)) }
    val bound = checkNotNull(BigFraction.ofDouble(constants.bound))
    val shifted = if (op == LinearOp.LE) bound - margin else bound + margin
    return Linear.exact(IntArray(size, ::ref), coefficients, op, shifted)
}

// `max(absolute * 2^-rowExponent, relative * max(abs(bound), magnitude))`: a row of equilibrated exponent
// `rowExponent` reads the absolute tolerance on its scaled form; declarations and residual rows read exponent zero.
internal fun capturedSourceSlack(
    policy: SourceTolerance?,
    bound: BigFraction,
    magnitude: BigFraction = BigFraction.ZERO,
    rowExponent: Int = 0,
): BigFraction {
    if (policy == null || policy.isExact) return BigFraction.ZERO
    val absolute = absoluteRowSlack(BigFraction.of(policy.absolute.numerator, policy.absolute.denominator), rowExponent)
    val relative = BigFraction.of(policy.relative.numerator, policy.relative.denominator)
    val boundMagnitude = bound.magnitude()
    val scale = if (boundMagnitude > magnitude) boundMagnitude else magnitude
    val scaled = relative * scale
    return if (absolute > scaled) absolute else scaled
}

// Whether two evaluations `value` and `optimum` of one point's objective agree within the gap of `policy`:
// `abs(value - optimum) <= max(absolute, relative * scale)`, where `scale` is the sum of the point's absolute objective
// term activities. A missing or zero policy requires equal values. The gap proves no bound of its own.
internal fun withinOptimalityGap(
    policy: OptimalityTolerance?,
    value: BigFraction,
    optimum: BigFraction,
    scale: BigFraction,
): Boolean {
    val difference = (value - optimum).magnitude()
    if (difference.isZero) return true
    if (policy == null || policy.isExact) return false
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    val relative = BigFraction.of(policy.relative.numerator, policy.relative.denominator)
    return difference <= absolute || difference <= relative * scale.magnitude()
}

// The tolerance verdict of a projected source point: every real declaration and every relation over a real
// coordinate holds within `policy`, and integer rows with a captured linear form read the same slack.
internal fun verifyCapturedRealTolerance(
    source: Problem,
    sample: Sample,
    policy: SourceTolerance,
    cancellation: ExecutionControl,
    integerRows: Boolean = true,
): Verification<Sample, Unit> =
    RealToleranceScope.of(source).verify(source, sample, policy, cancellation, integerRows)

// Whether some relation over real coordinates reads a positive feasibility slack.
internal fun Problem.readsRealSlack(): Boolean {
    val policy = semantics.effective.feasibilityTolerance
    return policy != null && !policy.isExact && numRealVars > 0 && RealToleranceScope.of(this).readsSlack
}

// Whether acceptance reads a positive feasibility slack anywhere: in every row of a format that leaves its floats
// untyped, and otherwise in a relation over real coordinates.
internal fun Problem.readsToleranceSlack(): Boolean =
    if (semantics.effective.floats == null) semantics.relaxesFeasibility else readsRealSlack()

// Acceptance of numerical real completions checks declarations even when no relation reads a real coordinate.
//
// Every relation over real coordinates has a tolerance reading, defined once in `RealToleranceScope`. Real
// coordinates that share a relation form a component, and a component that contains a relation without one holds
// exactly, declarations included, so such a relation never decides how an unrelated component is judged. Factors
// over integers and Booleans alone are left to the engine that enforces them.
internal fun capturedRealAcceptance(source: Problem, cancellation: ExecutionControl): FiniteSourceAcceptance? {
    val policy = source.semantics.effective.feasibilityTolerance
    if (policy == null || policy.isExact || source.numRealVars == 0) return null
    val scope = RealToleranceScope.of(source)
    return FiniteSourceAcceptance(
        { sample ->
            scope.verify(source, sample, policy, cancellation, integerRows = false) is Verification.Accepted
        },
        permitsToleranceOptimum = true,
    )
}

// The tolerance reading of each relation over real coordinates, and which real coordinates hold exactly.
//
// Rows read the slack as MPS rows do: an active non-strict row holds within `max(absolute * 2^-p, relative *
// max(abs(bound), sum(abs(a(i) * x(i)))))`, where `p` is the row's exponent in `Problem.toleranceRowScale`. An
// unconditional strict row `a·x < b` over real coordinates holds in every component as the closed row
// `a·x <= b - 1e-6 * 2^-p`, reading its feasibility slack capped at a tenth of that margin so binary64 rounding on
// the margin boundary is admitted while `a·x = b` stays refused. A strict row under an activator, a disequality and
// a row whose activator is false hold exactly. A finite membership admits a value within the slack of a member,
// measured as a declaration bound.
// Absolute value, minimum and maximum, selection over variables, an integer times a real, a real product and a
// power state `r = f(x)` and read the slack as the row `r - f(x) = 0`: the residual `abs(r - f(x))` must stay
// within `max(absolute, relative * (abs(r) + abs(f(x))))`. Selection from constants reads it as the row `r = c`.
// A product whose operand has finite choices selects one member: the operand lies within the slack of that member
// `v` and `r - v * y = 0` holds within the slack, where choice guards name the selected member. A real
// disequality holds exactly. A disjunction that states more than one equality, and any other relation, has no
// tolerance reading, so its component holds exactly.
internal class RealToleranceScope private constructor(
    private val relations: IntArray,
    private val integerRows: IntArray,
    private val exact: BooleanArray,
    private val roots: IntArray,
    // Whether some relation over a real coordinate reads the slack.
    val readsSlack: Boolean,
) {
    // Whether real coordinate `id` lies in a component that holds exactly.
    fun isExact(id: Int): Boolean = exact[id]

    // The representative of the component real coordinate `id` lies in.
    fun component(id: Int): Int = roots[id]

    fun verify(
        source: Problem,
        sample: Sample,
        policy: SourceTolerance,
        cancellation: ExecutionControl,
        integerRows: Boolean,
        onRejected: ((VarList) -> Unit)? = null,
    ): Verification<Sample, Unit> {
        if (sample.numRealVars != source.numRealVars || sample.numIntVars != source.numIntVars ||
            sample.numBoolVars != source.numBoolVars
        ) return Verification.Rejected("assignment does not cover original source coordinates")
        val reals = sample.exactReals ?: List(source.numRealVars) {
            BigFraction.ofDouble(sample.approximateRealValue(it))
                ?: return Verification.Rejected("real $it has no finite value")
        }
        val point = if (sample.exactReals != null) sample else sample.copy(exactReals = reals)
        val exactPoint = ExactRealPoint(point, reals)
        val rowScale = if (policy.isExact) {
            null
        } else {
            source.toleranceRowScale(cancellation)
                ?: return Verification.Indeterminate("tolerance row scale cancelled")
        }
        val check = ToleranceWitness(exactPoint, policy, cancellation, rowScale)
        for (id in reals.indices) {
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("tolerance declaration check cancelled")
            if (!check.withinDeclaration(id, source.realLower[id], source.realUpper[id], exact[id])) {
                onRejected?.invoke(RealVars(intArrayOf(id)))
                return Verification.Rejected("real $id is outside its declared range")
            }
        }
        if (integerRows) {
            for (id in this.integerRows) {
                cancellation.charge(1)
                if (cancellation()) return Verification.Indeterminate("tolerance row check cancelled")
                check.rows(id, source.factors[id])?.let { return it }
            }
        }
        val margin = policy.strictMargin()
        for (id in relations) {
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("tolerance relation check cancelled")
            val factor = source.factors[id]
            val verdict = if (factor is RealFiniteDomain) {
                check.membership(id, factor, exact[factor.variable])
            } else if (factor.statesStrictMargin(margin)) {
                check.margin(id, factor as Linear, margin)
            } else if (exact[factor.variables.reals[0]]) {
                checkExactRealRelation(id, factor, exactPoint, cancellation)
            } else check.relation(id, factor)
            if (verdict is Verification.Rejected) onRejected?.invoke(factor.variables)
            verdict?.let { return it }
        }
        return if (cancellation()) Verification.Indeterminate("tolerance check cancelled")
        else Verification.Accepted(Candidate(sample, Unit))
    }

    companion object {
        fun of(source: Problem): RealToleranceScope {
            val relations = IntArrayList()
            val integerRows = IntArrayList()
            val components = IntDisjointSet(source.numRealVars)
            for ((id, factor) in source.factors.withIndex()) {
                val reals = factor.variables.reals
                if (reals.isEmpty()) {
                    if (factor.hasCapturedLinearTolerance()) integerRows.add(id)
                    continue
                }
                for (real in reals) components.union(reals[0], real)
                relations.add(id)
            }
            val checked = relations.toIntArray()
            val exactRoots = BooleanArray(source.numRealVars)
            for (id in checked) {
                val factor = source.factors[id]
                if (!factor.hasToleranceReading()) exactRoots[components.find(factor.variables.reals[0])] = true
            }
            val roots = IntArray(source.numRealVars) { components.find(it) }
            val exact = BooleanArray(source.numRealVars) { exactRoots[roots[it]] }
            val readsSlack = checked.any { id ->
                val factor = source.factors[id]
                factor !is AllDifferent && !exact[factor.variables.reals[0]]
            }
            return RealToleranceScope(checked, integerRows.toIntArray(), exact, roots, readsSlack)
        }
    }
}

// How `RealToleranceScope` reads a relation over real coordinates. A relation without a reading holds its component
// exactly.
internal enum class ToleranceReading {
    // Active non-strict rows within the slack; strict rows, disequalities and false activators exactly.
    ROWS,

    // `r = f(x)` as the residual row `r - f(x) = 0`, or a finite membership within the slack of a member.
    COORDINATES,

    // Distinctness, held exactly.
    EXACT,
}

internal fun Factor.toleranceReading(): ToleranceReading? = when (this) {
    is AllDifferent -> if (isAffine) ToleranceReading.EXACT else null
    is RealFiniteDomain -> ToleranceReading.COORDINATES
    is Abs -> if (isReal) ToleranceReading.COORDINATES else null
    is ArrayMinMax -> if (isReal) ToleranceReading.COORDINATES else null
    is Element -> if (isReal) ToleranceReading.COORDINATES else null
    is Product -> if (!isInteger) ToleranceReading.COORDINATES else null
    is Power -> if (base is Power.Coordinate.Real) ToleranceReading.COORDINATES else null
    is RealFunction -> ToleranceReading.COORDINATES
    is Linear -> ToleranceReading.ROWS
    else -> when (val form = linearForm) {
        is LinearForm.Conjunction -> ToleranceReading.ROWS
        is LinearForm.Disjunction ->
            if (form.rows.count { it.relation == LinearOp.EQ } <= 1) ToleranceReading.ROWS else null
        else -> null
    }
}

// Whether this relation over real coordinates has a tolerance reading, as `RealToleranceScope` defines it.
internal fun Factor.hasToleranceReading(): Boolean = toleranceReading() != null

// Whether an active row reads the slack: a strict row and a disequality hold exactly.
internal val LinearRow.readsSlack: Boolean get() = !strict && relation != LinearOp.NE

private class ToleranceWitness(
    private val exactPoint: ExactRealPoint,
    private val policy: SourceTolerance,
    private val cancellation: ExecutionControl,
    private val rowScale: ToleranceRowScale?,
) {
    private val point = exactPoint.sample
    private val reals = exactPoint.reals

    fun withinDeclaration(id: Int, lowerBound: Double, upperBound: Double, exact: Boolean): Boolean {
        val lower = BigFraction.ofDouble(lowerBound)
        val upper = BigFraction.ofDouble(upperBound)
        return (lower == null || reals[id] >= lower - slack(lower, exact)) &&
            (upper == null || reals[id] <= upper + slack(upper, exact))
    }

    fun membership(id: Int, factor: RealFiniteDomain, exact: Boolean): Verification<Nothing, Nothing>? {
        for (index in 0 until factor.size) {
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("tolerance membership check cancelled")
            val member = checkNotNull(BigFraction.ofDouble(factor.valueAt(index)))
            if ((reals[factor.variable] - member).magnitude() <= slack(member, exact)) return null
        }
        return Verification.Rejected("real factor $id refutes its finite membership")
    }

    fun relation(id: Int, factor: Factor): Verification<Nothing, Nothing>? {
        val holds = when (factor) {
            is AllDifferent -> return checkExactRealRelation(id, factor, exactPoint, cancellation)
            is Abs -> if (factor.isReal) {
                reals[factor.operand].magnitude().let { value -> residual(reals[factor.result], value) }
            } else return rows(id, factor)
            is ArrayMinMax -> if (factor.isReal) {
                residual(
                    reals[factor.result],
                    extremum(factor) ?: return Verification.Indeterminate("tolerance extrema check cancelled"),
                )
            } else return rows(id, factor)
            is Element -> if (factor.isReal) {
                val index = point.exactIntValue(factor.idx)
                val position = (if (index.fitsLong()) factor.position(index.toLongExact()) else null)
                    ?: return Verification.Rejected("real factor $id has an invalid index")
                if (factor.arrIsVars) residual(reals[factor.result], reals[factor.realEntries[position]])
                else constant(reals[factor.result], checkNotNull(BigFraction.ofDouble(factor.realConstants[position])))
            } else return rows(id, factor)
            is Product -> if (!factor.isInteger) {
                product(factor) ?: return Verification.Indeterminate("tolerance choice check cancelled")
            } else return rows(id, factor)
            is Power -> power(factor) ?: return Verification.Indeterminate("tolerance power check unavailable")
            is RealFunction -> realFunction(factor)
                ?: return Verification.Indeterminate("tolerance function residual unavailable")
            else -> return rows(id, factor)
        }
        if (cancellation()) return Verification.Indeterminate("tolerance relation check cancelled")
        return if (holds) null else Verification.Rejected("real factor $id refutes the assignment within tolerance")
    }

    // An unconditional strict row read as its equilibrated closed margin row with slack capped below the margin.
    fun margin(id: Int, row: Linear, margin: BigFraction): Verification<Nothing, Nothing>? {
        val linearRow = checkNotNull(row.linearForm).rows.single()
        cancellation.charge(1L)
        if (cancellation()) return Verification.Indeterminate("tolerance margin check cancelled")
        val rowExponent = exponent(id, 0)
        val rowMargin = absoluteRowSlack(margin, rowExponent)
        val holds = slackedRow(linearRow, point, policy, cancellation, rowExponent, strictMargin = rowMargin)
            ?: if (cancellation()) return Verification.Indeterminate("tolerance margin check cancelled")
            else linearRow.exactComparison(reals.size, true, exactPoint::truth)
                .withMargin(rowMargin).holdsAt(exactPoint)
        return if (holds) null else Verification.Rejected("real factor $id refutes its strict margin")
    }

    fun rows(id: Int, factor: Factor): Verification<Nothing, Nothing>? {
        val valid = if (factor is Linear && factor.isImplied) {
            val lit = factor.activatorLit
            !Lit.evaluate(lit, exactPoint.truth(Lit.variable(lit))) ||
                factor.toleranceRows().withIndex().all { (index, row) -> holds(row, exponent(id, index)) }
        } else when (val form = factor.linearForm) {
            is LinearForm.Conjunction -> {
                val rows = if (factor is Linear) form.rowsForTolerance() else form.rows
                rows.withIndex().all { (index, row) -> holds(row, exponent(id, index)) }
            }
            is LinearForm.Disjunction -> form.rows.withIndex().any { (index, row) -> holds(row, exponent(id, index)) }
            is LinearForm.Relaxation, null ->
                return Verification.Indeterminate("real factor $id has no complete witness checker")
        }
        if (cancellation()) return Verification.Indeterminate("tolerance row check cancelled")
        return if (valid) null else Verification.Rejected("real factor $id refutes the assignment within tolerance")
    }

    private fun exponent(factor: Int, position: Int): Int = rowScale?.exponent(factor, position) ?: 0

    private fun holds(row: LinearRow, exponent: Int): Boolean {
        cancellation.charge(row.authoredSize.toLong() + 1L)
        if (cancellation()) return false
        val active = row.activator == LinearRow.ALWAYS || exactPoint.truth(row.activator)
        if (active && row.readsSlack) {
            slackedRow(row, point, policy, cancellation, exponent)?.let { return it }
            if (cancellation()) return false
        }
        return row.exactComparison(reals.size, active, exactPoint::truth).holdsAt(exactPoint)
    }

    // `result = value` read as the row `result - value = 0`.
    private fun residual(result: BigFraction, value: BigFraction): Boolean =
        (result - value).magnitude() <= capturedSourceSlack(policy, BigFraction.ZERO,
            result.magnitude() + value.magnitude())

    private fun constant(result: BigFraction, constant: BigFraction): Boolean =
        (result - constant).magnitude() <= capturedSourceSlack(policy, constant, result.magnitude())

    private fun extremum(factor: ArrayMinMax): BigFraction? {
        var selected = factor.realConstant?.let { BigFraction.ofDouble(it) } ?: reals[factor.xs[0]]
        for (operand in factor.xs) {
            cancellation.charge(1)
            if (cancellation()) return null
            val value = reals[operand]
            if (if (factor.max) value > selected else value < selected) selected = value
        }
        return selected
    }

    private fun product(factor: Product): Boolean? {
        val choices = factor.finiteChoices ?: return residual(
            reals[factor.result],
            exactPoint.termValue(factor.aRef) * exactPoint.termValue(factor.bRef),
        )
        val other = reals[if (choices.operand == factor.a) factor.b else factor.a]
        fun selects(value: BigFraction): Boolean =
            (reals[choices.operand] - value).magnitude() <= capturedSourceSlack(policy, value) &&
                residual(reals[factor.result], value * other)
        if (!choices.hasGuards) {
            for (index in 0 until choices.size) {
                cancellation.charge(1)
                if (cancellation()) return null
                if (selects(checkNotNull(BigFraction.ofDouble(choices.valueAt(index))))) return true
            }
            return false
        }
        var selected: Double? = null
        for (index in 0 until choices.size) {
            cancellation.charge(1)
            if (cancellation()) return null
            val literal = choices.literalAt(index)
            if (!Lit.evaluate(literal, point.boolValue(Lit.variable(literal)))) continue
            if (selected != null && selected != choices.valueAt(index)) return false
            selected = choices.valueAt(index)
        }
        val member = selected ?: return false
        for (index in 0 until choices.size) {
            val literal = choices.literalAt(index)
            if (choices.valueAt(index) == member && !Lit.evaluate(literal, point.boolValue(Lit.variable(literal)))) {
                return false
            }
        }
        return selects(checkNotNull(BigFraction.ofDouble(member)))
    }

    private fun power(factor: Power): Boolean? {
        val base = reals[(factor.base as Power.Coordinate.Real).id.index]
        val result = reals[(factor.result as Power.Coordinate.Real).id.index]
        return when (factor.exponent) {
            0 -> constant(result, BigFraction.ONE)
            1 -> residual(result, base)
            else -> powerResidual(result, base, factor.exponent)
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun realFunction(factor: RealFunction): Boolean? {
        val args = List(factor.arguments.size) { reals[factor.arguments[it]].outwardRealBox() }
        val img = NonlinearFunctionTable.forwardNumerical(factor.toNonlinearOperator(), args) {
            cancellation.charge(1)
        }
        if (cancellation()) return null
        if (img.isEmpty) return false
        if (!img.isBounded) return null
        val actual = reals[factor.result]
        val imgLo = BigFraction.ofDouble(img.lower) ?: return null
        val imgHi = BigFraction.ofDouble(img.upper) ?: return null
        val toLo = (actual - imgLo).magnitude()
        val toHi = (actual - imgHi).magnitude()
        val farthest = if (toLo >= toHi) toLo else toHi
        val loMag = imgLo.magnitude()
        val hiMag = imgHi.magnitude()
        val minValMag = when {
            imgLo.signum() <= 0 && imgHi.signum() >= 0 -> BigFraction.ZERO
            loMag <= hiMag -> loMag
            else -> hiMag
        }
        val maxValMag = if (loMag >= hiMag) loMag else hiMag
        if (farthest <= capturedSourceSlack(policy, BigFraction.ZERO, actual.magnitude() + minValMag)) return true
        val nearest = when {
            actual >= imgLo && actual <= imgHi -> BigFraction.ZERO
            toLo <= toHi -> toLo
            else -> toHi
        }
        if (nearest > capturedSourceSlack(policy, BigFraction.ZERO, actual.magnitude() + maxValMag)) return false
        return null
    }

    // `result = base^exponent` read as a residual row. Beyond `EXACT_WITNESS_POWER_BITS`, bit lengths can resolve
    // powers far from the result's slack. Comparable magnitudes use directed rounding to bracket the power.
    private fun powerResidual(result: BigFraction, base: BigFraction, exponent: Int): Boolean? {
        val magnitude = base.magnitude()
        if (magnitude.isZero || magnitude == BigFraction.ONE || base.width() * exponent <= EXACT_WITNESS_POWER_BITS) {
            return residual(result, rationalPower(base, exponent, cancellation) ?: return null)
        }
        val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
        val relative = BigFraction.of(policy.relative.numerator, policy.relative.denominator)
        if (relative >= BigFraction.ONE) return true
        val target = result.magnitude()
        // `2^low <= abs(base^exponent) < 2^high`.
        val low = exponent.toLong() * magnitude.log2Floor()
        val high = exponent.toLong() * (magnitude.log2Floor() + 2)
        val above = ((BigFraction.ONE + relative) * target + absolute) * (BigFraction.ONE - relative).reciprocal()
        if (above.isZero || low >= above.log2Floor() + 2) return false
        val alone = capturedSourceSlack(policy, BigFraction.ZERO, target)
        if (target < alone && high <= (alone - target).log2Floor()) return true
        if (target > alone && high + 1 <= (target - alone).log2Floor()) return false
        var bits = POWER_BRACKET_BITS
        while (bits <= EXACT_WITNESS_POWER_BITS) {
            val bracket = powerBracket(magnitude, exponent, bits, cancellation) ?: return null
            val negative = base.signum() < 0 && exponent and 1 != 0
            val lowest = if (negative) bracket.second.negated() else bracket.first
            val highest = if (negative) bracket.first.negated() else bracket.second
            val toLowest = (result - lowest).magnitude()
            val toHighest = (result - highest).magnitude()
            val farthest = if (toLowest > toHighest) toLowest else toHighest
            if (farthest <= capturedSourceSlack(policy, BigFraction.ZERO, target + bracket.first)) return true
            val nearest = when {
                result >= lowest && result <= highest -> BigFraction.ZERO
                toLowest < toHighest -> toLowest
                else -> toHighest
            }
            if (nearest > capturedSourceSlack(policy, BigFraction.ZERO, target + bracket.second)) return false
            bits *= 2
        }
        return null
    }

    private fun slack(bound: BigFraction, exact: Boolean): BigFraction =
        if (exact) BigFraction.ZERO else capturedSourceSlack(policy, bound)
}

// `value^exponent` by repeated squaring, charging each product by its operand width; null when cancelled.
private fun rationalPower(value: BigFraction, exponent: Int, cancellation: ExecutionControl): BigFraction? {
    var remaining = exponent
    var base = value
    var result = BigFraction.ONE
    while (remaining > 0) {
        if (remaining and 1 != 0) {
            cancellation.charge(result.width() + base.width())
            if (cancellation()) return null
            result *= base
        }
        remaining = remaining ushr 1
        if (remaining > 0) {
            cancellation.charge(2 * base.width())
            if (cancellation()) return null
            base *= base
        }
    }
    return result
}

private fun BigFraction.width(): Long = numeratorBitLength().toLong() + denominatorBitLength()

// `[lower, upper]` around `magnitude^exponent` for a positive `magnitude`, each product rounded outward to `bits`
// significant bits; null when cancelled or when the bracket leaves the range a fraction can hold.
private fun powerBracket(
    magnitude: BigFraction,
    exponent: Int,
    bits: Int,
    cancellation: ExecutionControl,
): Pair<BigFraction, BigFraction>? {
    fun round(value: Dyadic, up: Boolean): Dyadic {
        val excess = value.mantissa.magnitudeBitLength() - bits
        if (excess <= 0) return value
        val divisor = BIG_ONE shl excess
        val floor = value.mantissa / divisor
        return Dyadic(if (up) floor + BIG_ONE else floor, value.exponent + excess)
    }
    fun times(left: Dyadic, right: Dyadic, up: Boolean): Dyadic? {
        cancellation.charge(2L * bits)
        if (cancellation()) return null
        val product = Dyadic(left.mantissa * right.mantissa, left.exponent + right.exponent)
        return round(product, up).takeIf { kotlin.math.abs(it.exponent) <= POWER_EXPONENT_RANGE }
    }
    val shift = magnitude.numeratorBitLength() - magnitude.denominatorBitLength() - bits
    val floor = if (shift >= 0) magnitude.num / (magnitude.den shl shift)
    else (magnitude.num shl -shift) / magnitude.den
    var lowBase = Dyadic(floor, shift.toLong())
    var highBase = Dyadic(floor + BIG_ONE, shift.toLong())
    var low = Dyadic(BIG_ONE, 0L)
    var high = Dyadic(BIG_ONE, 0L)
    var remaining = exponent
    while (remaining > 0) {
        if (remaining and 1 != 0) {
            low = times(low, lowBase, up = false) ?: return null
            high = times(high, highBase, up = true) ?: return null
        }
        remaining = remaining ushr 1
        if (remaining > 0) {
            lowBase = times(lowBase, lowBase, up = false) ?: return null
            highBase = times(highBase, highBase, up = true) ?: return null
        }
    }
    return low.fraction() to high.fraction()
}

// `mantissa * 2^exponent`.
private class Dyadic(val mantissa: BigInt, val exponent: Long) {
    fun fraction(): BigFraction = if (exponent >= 0) BigFraction.of(mantissa shl exponent.toInt(), BIG_ONE)
    else BigFraction.of(mantissa, BIG_ONE shl (-exponent).toInt())
}

// A lower bound on `log2(this)` for a positive fraction, which lies below `2^(log2Floor() + 2)`.
private fun BigFraction.log2Floor(): Long = numeratorBitLength().toLong() - denominatorBitLength() - 1

// Powers up to this many bits are formed exactly; wider ones are bracketed from this many significant bits upward.
internal const val EXACT_WITNESS_POWER_BITS = 1L shl 16
private const val POWER_BRACKET_BITS = 128

// The binary exponents a bracket may reach: a power this far from one is decided from bit lengths before bracketing.
private const val POWER_EXPONENT_RANGE = 1L shl 20

private fun slackedRow(
    row: LinearRow,
    sample: Sample,
    policy: SourceTolerance,
    cancellation: ExecutionControl,
    exponent: Int,
    strictMargin: BigFraction = BigFraction.ZERO,
): Boolean? {
    val constants = row.constants
    val rawBound = when (constants) {
        is IntegralConstants -> BigFraction.of(constants.exactBound, BIG_ONE)
        is RealConstants -> BigFraction.ofDouble(constants.bound) ?: return null
    }
    val bound = when {
        strictMargin.isZero -> rawBound
        row.relation == LinearOp.LE -> rawBound - strictMargin
        row.relation == LinearOp.GE -> rawBound + strictMargin
        else -> return null
    }
    var activity = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    val real = constants as? RealConstants
    for (index in 0 until row.size) {
        cancellation.charge(1L)
        if (cancellation()) return null
        val reference = row.ref(index)
        val value = when {
            Term.isBool(reference) -> {
                val literal = Term.lit(reference)
                if (Lit.evaluate(literal, sample.boolValue(Lit.variable(literal)))) BigFraction.ONE
                else BigFraction.ZERO
            }
            Term.isInt(reference) -> BigFraction.of(sample.exactIntValue(Term.intVar(reference)), BIG_ONE)
            else -> requireNotNull(sample.exactReals)[Term.realVar(reference)]
        }
        if (real == null) {
            val term = BigFraction.of((constants as IntegralConstants).exactCoeff(index), BIG_ONE) * value
            activity += term
            magnitude += term.magnitude()
        } else {
            val source = real.coefficientsAt(index)
            val local = real.localIndex(index)
            val first = source.sourceStart(local)
            val end = source.sourceStart(local + 1)
            for (position in first until end) {
                if (position != first) {
                    cancellation.charge(1L)
                    if (cancellation()) return null
                }
                val coefficient = BigFraction.ofDouble(source.sourceAt(position)) ?: return null
                val term = coefficient * value
                activity += term
                magnitude += term.magnitude()
            }
        }
    }
    val rawSlack = capturedSourceSlack(policy, bound, magnitude, exponent)
    val slack = if (strictMargin.isZero) rawSlack else {
        val cap = strictMargin * STRICT_MARGIN_SLACK_FRACTION
        if (rawSlack < cap) rawSlack else cap
    }
    if (cancellation()) return null
    return when (row.relation) {
        LinearOp.LE -> activity <= bound + slack
        LinearOp.GE -> activity >= bound - slack
        LinearOp.EQ -> (activity - bound).magnitude() <= slack
        LinearOp.NE -> null
    }
}

private fun BigFraction.magnitude(): BigFraction = if (this < BigFraction.ZERO) negated() else this
