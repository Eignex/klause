package com.eignex.klause.factor.codec

import com.eignex.klause.arithmetic.json.BigIntSerializer
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.RealLinearInterval
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.arithmetic.ReifiedRealLinear
import com.eignex.klause.factor.arithmetic.splitRealConsts
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import kotlinx.serialization.Serializable

// Unified linear row payload over 64-bit, arbitrary-width (`wide…`), or binary64 (`real…`) constants.
@Serializable
internal class LinearPayload(
    val vars: IntArray,
    val op: LinearOp? = null,
    val coefficients: LongArray? = null,
    val bound: Long? = null,
    val wideCoefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >? = null,
    @Serializable(with = BigIntSerializer::class) val wideBound: BigInt? = null,
    val realVars: IntArray? = null,
    val intCoefficients: DoubleArray? = null,
    val realCoefficients: DoubleArray? = null,
    val realBound: Double? = null,
    val strict: Boolean = false,
    val boolLits: IntArray? = null,
    val boolCoefficients: DoubleArray? = null,
    val lower: Long? = null,
    val upper: Long? = null,
    @Serializable(with = BigIntSerializer::class) val wideLower: BigInt? = null,
    @Serializable(with = BigIntSerializer::class) val wideUpper: BigInt? = null,
    val realLower: Double? = null,
    val realUpper: Double? = null,
    val lowerStrict: Boolean = false,
    val upperStrict: Boolean = false,
    @Serializable(with = BigIntSerializer::class) val lowerDivisor: BigInt = BIG_ONE,
    @Serializable(with = BigIntSerializer::class) val upperDivisor: BigInt = BIG_ONE,
    val reification: Linear.Reification = Linear.Reification.NONE,
    val activatorLit: Int? = null,
)

@Serializable
internal class ReifiedLinearPayload(
    val reified: Int,
    val vars: IntArray,
    val op: LinearOp,
    val coefficients: LongArray? = null,
    val bound: Long? = null,
    val wideCoefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >? = null,
    @Serializable(with = BigIntSerializer::class) val wideBound: BigInt? = null,
)

// Exact row over `Term` codes; `activator`, when present, is the Boolean variable equivalent to it.
@Serializable
internal class ExactLinearPayload(
    val terms: IntArray,
    val coefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >,
    @Serializable(with = BigIntSerializer::class) val bound: BigInt,
    val op: LinearOp,
    val strict: Boolean = false,
    val activator: Int? = null,
)

@Serializable
internal class ExactLinearIntervalPayload(
    val terms: IntArray,
    val coefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >,
    @Serializable(with = BigIntSerializer::class) val lower: BigInt? = null,
    @Serializable(with = BigIntSerializer::class) val upper: BigInt? = null,
    @Serializable(with = BigIntSerializer::class) val lowerDivisor: BigInt = BIG_ONE,
    @Serializable(with = BigIntSerializer::class) val upperDivisor: BigInt = BIG_ONE,
)

@Serializable
internal class RealLinearIntervalPayload(
    val vars: IntArray,
    val coefficients: DoubleArray,
    val lower: Double? = null,
    val upper: Double? = null,
    val lowerStrict: Boolean = false,
    val upperStrict: Boolean = false,
)

@Serializable
internal class LinearIndicatorPayload(val indicator: Int, val whenOne: Boolean, val row: ExactLinearPayload)

@Serializable
internal class LinearIntervalIndicatorPayload(
    val indicator: Int,
    val whenOne: Boolean,
    val row: ExactLinearIntervalPayload,
)

@Serializable
internal class ReifiedRealLinearPayload(
    val reified: Int,
    val vars: IntArray,
    val intCoefficients: DoubleArray,
    val realVars: IntArray,
    val realCoefficients: DoubleArray,
    val op: LinearOp,
    val bound: Double,
    val strict: Boolean = false,
)

@Serializable
internal class ComparisonClausePayload(val vars: IntArray, val ops: List<LinearOp>, val constants: LongArray)

private fun Linear.payload(): LinearPayload {
    val act = activatorLit.takeIf { it != Lit.NONE }
    val bLits = boolLits.takeIf { it.isNotEmpty() }
    val rVars = realVars.takeIf { it.isNotEmpty() }
    return when (val s = storage) {
        is LinearStorage.Int64 -> {
            val coeffs = s.coefficients.toLongArray()
            if (!s.isRange && !s.hasDistinctDivisors) {
                LinearPayload(
                    vars = vars,
                    op = op,
                    coefficients = coeffs,
                    bound = s.primaryConstants.bound,
                    realVars = rVars,
                    strict = strict,
                    boolLits = bLits,
                    reification = reification,
                    activatorLit = act,
                )
            } else {
                val iv = s.accepted as LinearRowSet.Interval<Long>
                LinearPayload(
                    vars = vars,
                    coefficients = coeffs,
                    realVars = rVars,
                    boolLits = bLits,
                    lower = iv.lower,
                    upper = iv.upper,
                    lowerStrict = iv.lowerStrict,
                    upperStrict = iv.upperStrict,
                    lowerDivisor = s.lowerDivisor,
                    upperDivisor = s.upperDivisor,
                    reification = reification,
                    activatorLit = act,
                )
            }
        }

        is LinearStorage.Wide -> {
            val coeffs = s.coefficients.toTypedArray().toList()
            if (!s.isRange && !s.hasDistinctDivisors) {
                LinearPayload(
                    vars = vars,
                    op = op,
                    wideCoefficients = coeffs,
                    wideBound = s.primaryConstants.bound,
                    realVars = rVars,
                    strict = strict,
                    boolLits = bLits,
                    reification = reification,
                    activatorLit = act,
                )
            } else {
                val iv = s.accepted as LinearRowSet.Interval<BigInt>
                LinearPayload(
                    vars = vars,
                    wideCoefficients = coeffs,
                    realVars = rVars,
                    boolLits = bLits,
                    wideLower = iv.lower,
                    wideUpper = iv.upper,
                    lowerStrict = iv.lowerStrict,
                    upperStrict = iv.upperStrict,
                    lowerDivisor = s.lowerDivisor,
                    upperDivisor = s.upperDivisor,
                    reification = reification,
                    activatorLit = act,
                )
            }
        }

        is LinearStorage.Float64 -> {
            val (bConsts, iConsts) = splitRealConsts(s.discreteCoefficients, boolLits.size)
            val srcBools = if (boolLits.isEmpty()) null else bConsts.sourceVariables(boolLits)
            val srcBoolCoeffs = if (boolLits.isEmpty()) null else bConsts.sourceCoefficients()
            val srcInts = iConsts.sourceVariables(vars)
            val srcIntCoeffs = iConsts.sourceCoefficients()
            val srcReals = s.realCoefficients.sourceVariables(realVars)
            val srcRealCoeffs = s.realCoefficients.sourceCoefficients()
            if (!s.isRange) {
                LinearPayload(
                    vars = srcInts,
                    op = op,
                    realVars = srcReals,
                    intCoefficients = srcIntCoeffs,
                    realCoefficients = srcRealCoeffs,
                    realBound = s.primaryConstants.bound,
                    strict = strict,
                    boolLits = srcBools,
                    boolCoefficients = srcBoolCoeffs,
                    reification = reification,
                    activatorLit = act,
                )
            } else {
                val iv = s.accepted as LinearRowSet.Interval<Double>
                LinearPayload(
                    vars = srcInts,
                    realVars = srcReals,
                    intCoefficients = srcIntCoeffs,
                    realCoefficients = srcRealCoeffs,
                    boolLits = srcBools,
                    boolCoefficients = srcBoolCoeffs,
                    realLower = iv.lower,
                    realUpper = iv.upper,
                    lowerStrict = iv.lowerStrict,
                    upperStrict = iv.upperStrict,
                    reification = reification,
                    activatorLit = act,
                )
            }
        }
    }
}

private fun LinearPayload.toLinear(): Linear {
    val act = activatorLit ?: Lit.NONE
    val isFloat = intCoefficients != null || realCoefficients != null ||
        realBound != null || realLower != null || realUpper != null || boolCoefficients != null
    if (isFloat) {
        require(coefficients == null && bound == null && wideCoefficients == null && wideBound == null &&
            lower == null && upper == null && wideLower == null && wideUpper == null) {
            "a real row states float coefficients and bounds only"
        }
        val bLits = boolLits ?: emptyIntArray()
        val bCoeffs = boolCoefficients ?: emptyDoubleArray()
        val iCoeffs = intCoefficients ?: emptyDoubleArray()
        val rVars = realVars ?: emptyIntArray()
        val rCoeffs = realCoefficients ?: emptyDoubleArray()
        return if (op != null) {
            Linear.ofReal(
                vars, iCoeffs, rVars, rCoeffs, op,
                requireNotNull(realBound) { "a real row needs 'realBound'" },
                strict, reification, act, bLits, bCoeffs,
            )
        } else {
            Linear.ofRealInterval(
                vars, iCoeffs, rVars, rCoeffs, realLower, realUpper,
                lowerStrict, upperStrict, reification, act, bLits, bCoeffs,
            )
        }
    }
    val bLits = boolLits ?: emptyIntArray()
    val rVars = realVars ?: emptyIntArray()
    val isPlain = bLits.isEmpty() && rVars.isEmpty() && lowerDivisor == BIG_ONE && upperDivisor == BIG_ONE &&
        !lowerStrict && !upperStrict && !strict
    if (op != null) {
        if (isPlain && reification == Linear.Reification.NONE) {
            return integralRow(
                coefficients, bound, wideCoefficients, wideBound,
                { coeffs, b -> Linear(coeffs, vars, op, b) },
                { coeffs, b -> Linear(vars, coeffs, op, b) },
            )
        }
        if (isPlain && reification == Linear.Reification.EQUIVALENT) {
            return integralRow(
                coefficients, bound, wideCoefficients, wideBound,
                { coeffs, b -> Linear.reified(act, coeffs, vars, op, b) },
                { coeffs, b -> Linear.reified(act, vars, coeffs, op, b) },
            )
        }
        val refs = buildTaggedRefs(bLits, vars, rVars)
        val (coeffs, rhs) = exactSinglePayload(coefficients, bound, wideCoefficients, wideBound)
        return Linear.ofExact(refs, coeffs, op, rhs, strict, reification, act)
    }
    val refs = buildTaggedRefs(bLits, vars, rVars)
    val (coeffs, lo, hi) = exactIntervalPayload(coefficients, lower, upper, wideCoefficients, wideLower, wideUpper)
    return Linear.ofExactInterval(
        refs, coeffs, lo, hi, lowerStrict, upperStrict, lowerDivisor to upperDivisor, reification, act,
    )
}

private fun buildTaggedRefs(boolLits: IntArray, vars: IntArray, realVars: IntArray): IntArray =
    IntArray(boolLits.size + vars.size + realVars.size) { k ->
        when {
            k < boolLits.size -> Term.ofLit(boolLits[k])
            k < boolLits.size + vars.size -> Term.ofIntVar(vars[k - boolLits.size])
            else -> Term.ofRealVar(realVars[k - boolLits.size - vars.size])
        }
    }

private fun exactSinglePayload(
    coefficients: LongArray?,
    bound: Long?,
    wideCoefficients: List<BigInt>?,
    wideBound: BigInt?,
): Pair<List<BigFraction>, BigFraction> = when {
    coefficients != null && bound != null -> {
        require(wideCoefficients == null && wideBound == null) { "row cannot state both compact and wide constants" }
        List(coefficients.size) { BigFraction.ofLong(coefficients[it]) } to BigFraction.ofLong(bound)
    }
    wideCoefficients != null && wideBound != null -> {
        require(coefficients == null && bound == null) { "row cannot state both compact and wide constants" }
        wideCoefficients.map { BigFraction.of(it, BIG_ONE) } to BigFraction.of(wideBound, BIG_ONE)
    }
    else -> throw IllegalArgumentException("integral linear row needs compact or wide constants")
}

private fun exactIntervalPayload(
    coefficients: LongArray?,
    lower: Long?,
    upper: Long?,
    wideCoefficients: List<BigInt>?,
    wideLower: BigInt?,
    wideUpper: BigInt?,
): Triple<List<BigFraction>, BigFraction?, BigFraction?> = when {
    coefficients != null -> {
        require(wideCoefficients == null && wideLower == null && wideUpper == null) {
            "row cannot state both compact and wide constants"
        }
        Triple(
            List(coefficients.size) { BigFraction.ofLong(coefficients[it]) },
            lower?.let(BigFraction::ofLong),
            upper?.let(BigFraction::ofLong),
        )
    }
    wideCoefficients != null -> {
        require(lower == null && upper == null) { "row cannot state both compact and wide constants" }
        Triple(
            wideCoefficients.map { BigFraction.of(it, BIG_ONE) },
            wideLower?.let { BigFraction.of(it, BIG_ONE) },
            wideUpper?.let { BigFraction.of(it, BIG_ONE) },
        )
    }
    else -> throw IllegalArgumentException("integral linear interval needs compact or wide constants")
}

private fun ExactLinear.payload(): ExactLinearPayload {
    val c = constants
    return ExactLinearPayload(
        terms = IntArray(size) { ref(it) },
        coefficients = List(size) { c.exactCoeff(it) },
        bound = c.exactBound,
        op = relation,
        strict = strict,
        activator = activator.takeUnless { it == LinearRow.ALWAYS },
    )
}

// Stored rows are already integral and canonical, so the factory keeps them as written.
private fun ExactLinearPayload.toExactLinear(): ExactLinear {
    require(terms.size == coefficients.size) { "terms and coefficients must align" }
    return ExactLinear.of(
        terms,
        coefficients.map { BigFraction.of(it, BIG_ONE) },
        op,
        BigFraction.of(bound, BIG_ONE),
        strict,
        activator ?: LinearRow.ALWAYS,
    )
}

private fun ExactLinearInterval.payload() = ExactLinearIntervalPayload(
    IntArray(size, ::ref), List(size, ::coefficient), interval.lower, interval.upper, lowerDivisor, upperDivisor,
)

private fun ExactLinearIntervalPayload.toInterval(): ExactLinearInterval = ExactLinearInterval.of(
    terms,
    coefficients.map { BigFraction.of(it, BIG_ONE) },
    lower?.let { BigFraction.of(it, BIG_ONE) },
    upper?.let { BigFraction.of(it, BIG_ONE) },
    lowerDivisor to upperDivisor,
)

internal fun linearFactorCodecs(): List<FactorCodec<*, *>> = listOf(
    factorCodec<Linear, LinearPayload>("linear", { it.payload() }, { it.toLinear() }),
    factorCodec<ReifiedLinear, ReifiedLinearPayload>(
        "reifiedLinear",
        { row ->
            val c = row.constants
            ReifiedLinearPayload(
                row.auxBoolVar, row.vars, row.op, c.longCoefficients, c.longBound, c.wideCoefficients, c.wideBound,
            )
        },
        { p ->
            integralRow(
                p.coefficients, p.bound, p.wideCoefficients, p.wideBound,
                { coeffs, bound -> ReifiedLinear(p.reified, coeffs, p.vars, p.op, bound) },
                { coeffs, bound -> ReifiedLinear(p.reified, p.vars, coeffs, p.op, bound) },
            )
        },
    ),
    factorCodec<ExactLinear, ExactLinearPayload>("exactLinear", { it.payload() }, { it.toExactLinear() }),
    factorCodec<ExactLinearInterval, ExactLinearIntervalPayload>(
        "exactLinearInterval",
        { it.payload() },
        { it.toInterval() },
    ),
    factorCodec<RealLinearInterval, RealLinearIntervalPayload>(
        "realLinearInterval",
        { row ->
            RealLinearIntervalPayload(
                row.realCoefficients.sourceVariables(row.realVars),
                row.realCoefficients.sourceCoefficients(),
                row.interval.lower,
                row.interval.upper,
                row.interval.lowerStrict,
                row.interval.upperStrict,
            )
        },
        {
            require(!it.lowerStrict && !it.upperStrict) { "a real interval must have closed sides" }
            RealLinearInterval.of(it.vars, it.coefficients, it.lower, it.upper)
        },
    ),
    factorCodec<LinearIndicator, LinearIndicatorPayload>(
        "linearIndicator",
        { LinearIndicatorPayload(it.indicator, it.whenOne, it.row.payload()) },
        { LinearIndicator(it.indicator, it.whenOne, it.row.toExactLinear()) },
    ),
    factorCodec<LinearIntervalIndicator, LinearIntervalIndicatorPayload>(
        "linearIntervalIndicator",
        { LinearIntervalIndicatorPayload(it.indicator, it.whenOne, it.row.payload()) },
        { LinearIntervalIndicator(it.indicator, it.whenOne, it.row.toInterval()) },
    ),
    factorCodec<ReifiedRealLinear, ReifiedRealLinearPayload>(
        "reifiedRealLinear",
        { row ->
            val c = row.constants
            ReifiedRealLinearPayload(
                row.aux,
                c.intCoefficients.sourceVariables(row.vars),
                c.intCoefficients.sourceCoefficients(),
                c.realCoefficients.sourceVariables(row.realVars),
                c.realCoefficients.sourceCoefficients(),
                row.op,
                row.bound,
                row.strict,
            )
        },
        {
            ReifiedRealLinear(
                it.reified, it.vars, it.intCoefficients, it.realVars, it.realCoefficients, it.op, it.bound, it.strict,
            )
        },
    ),
    factorCodec<ComparisonClause, ComparisonClausePayload>(
        "comparisonClause",
        { ComparisonClausePayload(it.vars, it.ops.toList(), it.consts) },
        { ComparisonClause(it.vars, it.ops.toTypedArray(), it.constants) },
    ),
)
