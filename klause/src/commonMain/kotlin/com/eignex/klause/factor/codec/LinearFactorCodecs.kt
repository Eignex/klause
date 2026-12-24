package com.eignex.klause.factor.codec

import com.eignex.klause.arithmetic.json.BigIntSerializer
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.splitRealConsts
import com.eignex.klause.ir.LinearOp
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
    @Serializable(with = BigIntSerializer::class) val lower: BigInt? = null,
    @Serializable(with = BigIntSerializer::class) val upper: BigInt? = null,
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
internal class ComparisonClausePayload(val vars: IntArray, val ops: List<LinearOp>, val constants: LongArray)

private fun Linear.payload(): LinearPayload {
    val s = storage
    val single = !s.isRange && !s.hasDistinctDivisors
    val comparison = if (single) op else null
    val act = activatorLit.takeIf { it != Lit.NONE }
    if (s is LinearStorage.Float64) {
        val range = if (single) null else s.accepted as LinearRowSet.Interval<Double>
        val (bConsts, iConsts) = splitRealConsts(s.discreteCoefficients, boolLits.size)
        return LinearPayload(
            vars = iConsts.sourceVariables(vars),
            op = comparison,
            realVars = s.realCoefficients.sourceVariables(realVars),
            intCoefficients = iConsts.sourceCoefficients(),
            realCoefficients = s.realCoefficients.sourceCoefficients(),
            realBound = if (single) s.primaryConstants.bound else null,
            strict = single && strict,
            boolLits = if (boolLits.isEmpty()) null else bConsts.sourceVariables(boolLits),
            boolCoefficients = if (boolLits.isEmpty()) null else bConsts.sourceCoefficients(),
            realLower = range?.lower,
            realUpper = range?.upper,
            lowerStrict = range?.lowerStrict == true,
            upperStrict = range?.upperStrict == true,
            reification = reification,
            activatorLit = act,
        )
    }
    val long = s as? LinearStorage.Int64
    val wide = s as? LinearStorage.Wide
    val range = if (single) null else checkNotNull(bigIntervalOrNull)
    return LinearPayload(
        vars = vars,
        op = comparison,
        coefficients = long?.coefficients?.toLongArray(),
        bound = if (single) long?.primaryConstants?.bound else null,
        wideCoefficients = wide?.coefficients?.toTypedArray()?.toList(),
        wideBound = if (single) wide?.primaryConstants?.bound else null,
        realVars = realVars.takeIf { it.isNotEmpty() },
        strict = single && strict,
        boolLits = boolLits.takeIf { it.isNotEmpty() },
        lower = range?.lower,
        upper = range?.upper,
        lowerStrict = range?.lowerStrict == true,
        upperStrict = range?.upperStrict == true,
        lowerDivisor = s.lowerDivisor,
        upperDivisor = s.upperDivisor,
        reification = reification,
        activatorLit = act,
    )
}

private fun LinearPayload.toLinear(): Linear {
    val act = activatorLit ?: Lit.NONE
    require(activatorLit == null || (reification != Linear.Reification.NONE && activatorLit >= 0)) {
        "activatorLit requires an activated reification and a non-negative Boolean literal"
    }
    val bLits = boolLits ?: emptyIntArray()
    val rVars = realVars ?: emptyIntArray()
    require(bLits.all { it >= 0 }) { "Boolean literals must be non-negative" }
    require(vars.all { it >= 0 }) { "integer variable ids must be non-negative" }
    require(rVars.all { it >= 0 }) { "real variable ids must be non-negative" }
    val isFloat = intCoefficients != null || realCoefficients != null ||
        realBound != null || realLower != null || realUpper != null || boolCoefficients != null
    return if (isFloat) toFloatLinear(bLits, rVars, act) else toExactLinear(bLits, rVars, act)
}

private fun LinearPayload.toFloatLinear(bLits: IntArray, rVars: IntArray, act: Int): Linear {
    require(
        coefficients == null && bound == null && wideCoefficients == null && wideBound == null &&
            lower == null && upper == null && lowerDivisor == BIG_ONE && upperDivisor == BIG_ONE,
    ) {
        "a real row states float coefficients and bounds only"
    }
    val bCoeffs = boolCoefficients ?: emptyDoubleArray()
    val iCoeffs = intCoefficients ?: emptyDoubleArray()
    val rCoeffs = realCoefficients ?: emptyDoubleArray()
    return if (op != null) {
        require(realLower == null && realUpper == null && !lowerStrict && !upperStrict) {
            "a single-comparison real row cannot state interval bounds or interval strictness"
        }
        Linear.real(
            vars, iCoeffs, rVars, rCoeffs, op,
            requireNotNull(realBound) { "a real row needs 'realBound'" },
            strict, reification, act, bLits, bCoeffs,
        )
    } else {
        require(realBound == null && !strict) {
            "a real linear interval cannot state 'realBound' or 'strict'"
        }
        Linear.realInterval(
            vars, iCoeffs, rVars, rCoeffs, realLower, realUpper,
            lowerStrict, upperStrict, reification, act, bLits, bCoeffs,
        )
    }
}

private fun LinearPayload.toExactLinear(bLits: IntArray, rVars: IntArray, act: Int): Linear {
    if (op != null) {
        require(
            lower == null && upper == null && !lowerStrict && !upperStrict &&
                lowerDivisor == BIG_ONE && upperDivisor == BIG_ONE,
        ) {
            "a single-comparison row cannot state interval bounds, strictness, or side divisors"
        }
        val isPlain = vars.isNotEmpty() && bLits.isEmpty() && rVars.isEmpty() && !strict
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
        return Linear.exact(refs, coeffs, op, rhs, strict, reification, act)
    }
    require(bound == null && wideBound == null && !strict) {
        "a linear interval cannot state 'bound', 'wideBound', or 'strict'"
    }
    val refs = buildTaggedRefs(bLits, vars, rVars)
    val coeffs = exactIntervalCoeffs(coefficients, wideCoefficients, refs.size)
    return Linear.exactInterval(
        refs,
        coeffs,
        lower?.let { BigFraction.of(it, BIG_ONE) },
        upper?.let { BigFraction.of(it, BIG_ONE) },
        lowerStrict,
        upperStrict,
        lowerDivisor to upperDivisor,
        reification,
        act,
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
    bound != null -> {
        require(wideCoefficients == null && wideBound == null) { "row cannot state both compact and wide constants" }
        val c = coefficients ?: LongArray(0)
        List(c.size) { BigFraction.ofLong(c[it]) } to BigFraction.ofLong(bound)
    }
    wideBound != null -> {
        require(coefficients == null) { "row cannot state both compact and wide constants" }
        val c = wideCoefficients ?: emptyList()
        c.map { BigFraction.of(it, BIG_ONE) } to BigFraction.of(wideBound, BIG_ONE)
    }
    else -> throw IllegalArgumentException("integral linear row needs compact or wide constants")
}

private fun exactIntervalCoeffs(
    coefficients: LongArray?,
    wideCoefficients: List<BigInt>?,
    expectedSize: Int,
): List<BigFraction> = when {
    coefficients != null -> {
        require(wideCoefficients == null) { "row cannot state both compact and wide constants" }
        List(coefficients.size) { BigFraction.ofLong(coefficients[it]) }
    }
    wideCoefficients != null -> wideCoefficients.map { BigFraction.of(it, BIG_ONE) }
    expectedSize == 0 -> emptyList()
    else -> throw IllegalArgumentException("integral linear interval needs compact or wide constants")
}

internal fun linearFactorCodecs(): List<FactorCodec<*, *>> = listOf(
    factorCodec<Linear, LinearPayload>("linear", { it.payload() }, { it.toLinear() }),
    factorCodec<ComparisonClause, ComparisonClausePayload>(
        "comparisonClause",
        { ComparisonClausePayload(it.vars, it.ops.toList(), it.consts) },
        { ComparisonClause(it.vars, it.ops.toTypedArray(), it.constants) },
    ),
)
