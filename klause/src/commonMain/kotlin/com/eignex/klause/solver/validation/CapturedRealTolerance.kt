package com.eignex.klause.solver.validation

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
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MeasuredReal
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times

internal fun Factor.hasCapturedLinearTolerance(): Boolean = this is Linear

private val STRICT_REAL_MARGIN = BigFraction.of(1L, 1_000_000L)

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
        val reals = sample.exactReals?.map(MeasuredReal::of) ?: List(source.numRealVars) {
            MeasuredReal.exact(sample.approximateRealValue(it))
        }
        val unbounded = reals.indexOfFirst { !it.isDecided }
        if (unbounded >= 0) return Verification.Rejected("real $unbounded has no finite value")
        val rowScale = if (policy.isExact) {
            null
        } else {
            source.toleranceRowScale(cancellation)
                ?: return Verification.Indeterminate("tolerance row scale cancelled")
        }
        val check = MeasuredToleranceWitness(sample, reals, policy, cancellation, rowScale)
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
                check.rows(id, source.factors[id], exact = false)?.let { return it }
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
            } else check.relation(id, factor, exact[factor.variables.reals[0]])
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

// Exact powers of a witness stay within this many bits.
internal const val EXACT_WITNESS_POWER_BITS = 1L shl 16

private fun BigFraction.magnitude(): BigFraction = if (this < BigFraction.ZERO) negated() else this
