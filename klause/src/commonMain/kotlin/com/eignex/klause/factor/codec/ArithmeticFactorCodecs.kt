package com.eignex.klause.factor.codec

import com.eignex.klause.arithmetic.json.BigIntSerializer
import com.eignex.klause.arithmetic.json.ExactRealBinarySerializer
import com.eignex.klause.arithmetic.json.ExactRealValueSerializer
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.AbsAffineValue
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivModExpression
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BigInt
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

// Integer operands are integer column ids and real operands real column ids unless a field says otherwise.

// `result = a · b`: [kind] selects integer, mixed (int · real -> real with optional bounds), or real
// (real · real -> real with optional finite [choices] and [guards] on [choiceOperand]).
@Serializable
internal class ProductPayload(
    val a: Int,
    val b: Int,
    val result: Int,
    val kind: Product.Kind = Product.Kind.INTEGER,
    val realLower: Double? = null,
    val realUpper: Double? = null,
    val choiceOperand: Int? = null,
    val choices: DoubleArray? = null,
    val guards: IntArray? = null,
)

// `result = base^exponent`; [real] places both coordinates in the real namespace.
@Serializable
internal class PowerPayload(val base: Int, val exponent: Int, val result: Int, val real: Boolean = false)

// Exact affine value `Σ coefficients·vars + constant` over integer columns.
@Serializable
internal class AffinePayload(
    val vars: IntArray,
    val coefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >,
    @Serializable(with = BigIntSerializer::class) val constant: BigInt,
)

// `result = |operand|` over integer coordinates, real coordinates ([real]), or wide exact affine expressions.
@Serializable
internal class AbsPayload(
    val operand: Int? = null,
    val result: Int? = null,
    val real: Boolean = false,
    val affineOperand: AffinePayload? = null,
    val affineResult: AffinePayload? = null,
)

// `result = max(xs)` or `min(xs)`; [real] places result and operands in the real namespace.
@Serializable
internal class ArrayMinMaxPayload(val result: Int, val xs: IntArray, val max: Boolean, val real: Boolean = false)

// Integer division over coordinates (with column [divisor] or literal [constantDivisor]) or wide affine expressions.
@Serializable
internal class DivModPayload(
    val dividend: Int? = null,
    val quotient: Int? = null,
    val remainder: Int? = null,
    val divisor: Int? = null,
    @Serializable(with = BigIntSerializer::class) val constantDivisor: BigInt? = null,
    val convention: DivisionConvention = DivisionConvention.TRUNCATING,
    val wideDividend: AffinePayload? = null,
    val wideQuotient: AffinePayload? = null,
    val wideRemainder: AffinePayload? = null,
)

@Serializable
internal class RealFiniteDomainPayload(val variable: Int, val values: DoubleArray)

private fun affinePayload(coefficients: Map<Int, BigInt>, constant: BigInt): AffinePayload =
    AffinePayload(coefficients.keys.toIntArray(), coefficients.values.toList(), constant)

private fun AffinePayload.terms(): Map<Int, BigInt> {
    require(vars.size == coefficients.size) { "vars and coefficients must align" }
    require(vars.distinct().size == vars.size) { "affine vars must be distinct" }
    return vars.indices.associate { vars[it] to coefficients[it] }
}

private fun Power.payload(): PowerPayload = when (val coordinate = base) {
    is Power.Coordinate.Integer -> PowerPayload(
        coordinate.id.index, exponent, (result as Power.Coordinate.Integer).id.index,
    )
    is Power.Coordinate.Real -> PowerPayload(
        coordinate.id.index, exponent, (result as Power.Coordinate.Real).id.index, real = true,
    )
}

private fun PowerPayload.toPower(): Power = if (real) {
    Power(Power.Coordinate.Real(SourceRealId(base)), exponent, Power.Coordinate.Real(SourceRealId(result)))
} else {
    Power(Power.Coordinate.Integer(SourceIntId(base)), exponent, Power.Coordinate.Integer(SourceIntId(result)))
}

private fun Product.payload(): ProductPayload = when (kind) {
    Product.Kind.INTEGER -> ProductPayload(a, b, result)
    Product.Kind.MIXED -> ProductPayload(
        intOperand, realOperand, result, Product.Kind.MIXED,
        realOperandLo.finiteOrNull(-1), realOperandHi.finiteOrNull(1),
    )
    Product.Kind.REAL -> {
        val choices = finiteChoices
        if (choices == null) {
            ProductPayload(a, b, result, Product.Kind.REAL)
        } else {
            ProductPayload(
                a, b, result, Product.Kind.REAL,
                choiceOperand = choices.operand,
                choices = DoubleArray(choices.size) { choices.valueAt(it) },
                guards = if (choices.hasGuards) IntArray(choices.size) { choices.literalAt(it) } else null,
            )
        }
    }
}

private fun ProductPayload.toProduct(): Product = when (kind) {
    Product.Kind.INTEGER -> {
        require(realLower == null && realUpper == null && choiceOperand == null && choices == null && guards == null) {
            "integer product accepts no real bounds or choices"
        }
        Product(a, b, result)
    }
    Product.Kind.MIXED -> {
        require(choiceOperand == null && choices == null && guards == null) {
            "mixed product accepts no finite choices"
        }
        Product.mixed(a, b, result, realLower.orInfinity(-1), realUpper.orInfinity(1))
    }
    Product.Kind.REAL -> {
        require(realLower == null && realUpper == null) { "continuous product accepts no real bounds" }
        if (choiceOperand == null) {
            require(choices == null && guards == null) { "'choices' and 'guards' need a 'choiceOperand'" }
            Product.real(a, b, result)
        } else {
            Product.real(a, b, result, choiceOperand, requireNotNull(choices) { "missing 'choices'" }, guards)
        }
    }
}

private fun Abs.payload(): AbsPayload = when {
    isAffine -> AbsPayload(
        affineOperand = affinePayload(checkNotNull(affineOperand).coefficients, affineOperand.constant),
        affineResult = affinePayload(checkNotNull(affineResult).coefficients, affineResult.constant),
    )
    isReal -> AbsPayload(operand, result, real = true)
    else -> AbsPayload(operand, result)
}

private fun AbsPayload.toAbs(): Abs {
    val hasSimple = operand != null || result != null
    val hasAffine = affineOperand != null || affineResult != null
    require(hasSimple != hasAffine) { "state either simple or affine abs operands" }
    if (hasAffine) {
        require(!real) { "affine abs is integer-only" }
        val op = requireNotNull(affineOperand) { "missing 'affineOperand'" }
        val res = requireNotNull(affineResult) { "missing 'affineResult'" }
        return Abs(AbsAffineValue(op.terms(), op.constant), AbsAffineValue(res.terms(), res.constant))
    }
    val op = requireNotNull(operand) { "missing 'operand'" }
    val res = requireNotNull(result) { "missing 'result'" }
    return if (real) Abs.real(op, res) else Abs(op, res)
}

private fun DivMod.payload(): DivModPayload = if (isWide) {
    DivModPayload(
        constantDivisor = checkNotNull(constantDivisor),
        convention = convention,
        wideDividend = affinePayload(checkNotNull(wideDividend).coefficients, wideDividend.constant),
        wideQuotient = affinePayload(checkNotNull(wideQuotient).coefficients, wideQuotient.constant),
        wideRemainder = affinePayload(checkNotNull(wideRemainder).coefficients, wideRemainder.constant),
    )
} else {
    DivModPayload(dividend, quotient, remainder, divisor, constantDivisor, convention)
}

private fun DivModPayload.toDivMod(): DivMod {
    val hasWide = wideDividend != null || wideQuotient != null || wideRemainder != null
    if (hasWide) {
        require(dividend == null && quotient == null && remainder == null && divisor == null) {
            "wide divMod accepts no simple coordinates"
        }
        val div = requireNotNull(constantDivisor) { "wide divMod requires 'constantDivisor'" }
        val wd = requireNotNull(wideDividend) { "missing 'wideDividend'" }
        val wq = requireNotNull(wideQuotient) { "missing 'wideQuotient'" }
        val wr = requireNotNull(wideRemainder) { "missing 'wideRemainder'" }
        return DivMod(
            DivModExpression(wd.terms(), wd.constant),
            div,
            DivModExpression(wq.terms(), wq.constant),
            DivModExpression(wr.terms(), wr.constant),
            convention,
        )
    }
    require((divisor == null) != (constantDivisor == null)) { "state exactly one of 'divisor' and 'constantDivisor'" }
    val a = requireNotNull(dividend) { "missing 'dividend'" }
    val q = requireNotNull(quotient) { "missing 'quotient'" }
    val r = requireNotNull(remainder) { "missing 'remainder'" }
    return if (divisor != null) {
        DivMod(a, divisor, q, r, convention)
    } else {
        DivMod(a, requireNotNull(constantDivisor), q, r, convention)
    }
}

@Serializable
internal class ExactRealEqualityPayload(
    val real: Int,
    @Serializable(with = ExactRealValueSerializer::class) val value: ExactRealValue,
)

@Serializable
@SerialName("com.eignex.klause.factor.codec.ExactRealEqualityPayload")
private class BinaryExactRealEqualityPayload(
    val real: Int,
    @Serializable(with = ExactRealBinarySerializer::class) val value: ExactRealValue,
)

@Serializable
private class BinaryProductPayload(
    val a: Int,
    val b: Int,
    val result: Int,
    val kind: Product.Kind = Product.Kind.INTEGER,
    val realLower: Double? = null,
    val realUpper: Double? = null,
    val choiceOperand: Int? = null,
    val choices: PresentCollection<DoubleArray>? = null,
    val guards: PresentCollection<IntArray>? = null,
)

internal fun arithmeticFactorCodecs(): List<FactorCodec<*, *>> = listOf(
    factorCodec<ExactRealEquality, ExactRealEqualityPayload>(
        "exactRealEquality",
        { ExactRealEqualityPayload(it.id.index, it.value) },
        { ExactRealEquality(SourceRealId(it.real), it.value) },
    ).withNonJsonPayload(
        { BinaryExactRealEqualityPayload(it.real, it.value) },
        { ExactRealEqualityPayload(it.real, it.value) },
    ),
    factorCodec<Product, ProductPayload>(
        "product",
        { it.payload() },
        { it.toProduct() },
    ).withNonJsonPayload(
        { p ->
            BinaryProductPayload(
                p.a, p.b, p.result, p.kind, p.realLower, p.realUpper, p.choiceOperand,
                p.choices?.let(::PresentCollection), p.guards?.let(::PresentCollection),
            )
        },
        { p ->
            ProductPayload(
                p.a, p.b, p.result, p.kind, p.realLower, p.realUpper, p.choiceOperand,
                p.choices?.elements, p.guards?.elements,
            )
        },
    ),
    factorCodec<Power, PowerPayload>("power", { it.payload() }, { it.toPower() }),
    factorCodec<Abs, AbsPayload>("abs", { it.payload() }, { it.toAbs() }),
    factorCodec<ArrayMinMax, ArrayMinMaxPayload>(
        "arrayMinMax",
        { ArrayMinMaxPayload(it.result, it.xs, it.max, it.isReal) },
        { if (it.real) ArrayMinMax.real(it.result, it.xs, it.max) else ArrayMinMax(it.result, it.xs, it.max) },
    ),
    factorCodec<DivMod, DivModPayload>("divMod", { it.payload() }, { it.toDivMod() }),
    factorCodec<RealFiniteDomain, RealFiniteDomainPayload>(
        "realFiniteDomain",
        { RealFiniteDomainPayload(it.variable, it.values) },
        { RealFiniteDomain(it.variable, it.values) },
    ),
)
