package com.eignex.klause.factor.codec

import com.eignex.klause.arithmetic.json.BigIntSerializer
import com.eignex.klause.arithmetic.json.ExactRealBinarySerializer
import com.eignex.klause.arithmetic.json.ExactRealValueSerializer
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BigInt
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

// Integer operands are integer column ids and real operands real column ids unless a field says otherwise.

// `result = a · b`; `kind` selects integer, mixed, or real (with optional finite `choices` and `guards`).
@Serializable
internal class ProductPayload(
    val a: Int,
    val b: Int,
    val result: Int,
    val kind: Product.Kind = Product.Kind.INTEGER,
    val choiceOperand: Int? = null,
    val choices: DoubleArray? = null,
    val guards: IntArray? = null,
)

// `result = base^exponent`; `real` places both coordinates in the real namespace.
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

// `result = |operand|` over integer coordinates, real coordinates (`real`), or wide exact affine expressions.
@Serializable
internal class AbsPayload(
    val operand: Int? = null,
    val result: Int? = null,
    val real: Boolean = false,
    val affineOperand: AffinePayload? = null,
    val affineResult: AffinePayload? = null,
)

// `result = max(xs)` or `min(xs)`; `real` places result and operands in the real namespace.
@Serializable
internal class ArrayMinMaxPayload(
    val result: Int,
    val xs: IntArray,
    val max: Boolean,
    val real: Boolean = false,
    val constant: Double? = null,
) {
    init {
        require(real || constant == null)
    }
}

// Integer division over coordinates or wide affine expressions.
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

@Serializable
internal class RealFunctionPayload(
    val kind: RealFunction.Kind,
    val arguments: IntArray,
    val result: Int,
)

private fun WideAffineInt.toPayload(): AffinePayload =
    AffinePayload(coefficients.keys.toIntArray(), coefficients.values.toList(), constant)

private fun AffinePayload.toWideAffine(): WideAffineInt {
    require(vars.size == coefficients.size) { "vars and coefficients must align" }
    require(vars.distinct().size == vars.size) { "affine vars must be distinct" }
    return WideAffineInt(vars.indices.associate { vars[it] to coefficients[it] }, constant)
}

private fun Power.payload(): PowerPayload = when (val coordinate = base) {
    is Power.Coordinate.Integer -> PowerPayload(
        coordinate.id.index,
        exponent,
        (result as Power.Coordinate.Integer).id.index,
    )
    is Power.Coordinate.Real -> PowerPayload(
        coordinate.id.index,
        exponent,
        (result as Power.Coordinate.Real).id.index,
        real = true,
    )
}

private fun PowerPayload.toPower(): Power = if (real) {
    Power(Power.Coordinate.Real(SourceRealId(base)), exponent, Power.Coordinate.Real(SourceRealId(result)))
} else {
    Power(Power.Coordinate.Integer(SourceIntId(base)), exponent, Power.Coordinate.Integer(SourceIntId(result)))
}

private fun Product.payload(): ProductPayload = when (kind) {
    Product.Kind.INTEGER -> ProductPayload(a, b, result)
    Product.Kind.MIXED -> ProductPayload(a, b, result, Product.Kind.MIXED)
    Product.Kind.REAL -> finiteChoices?.let { c ->
        ProductPayload(
            a, b, result, Product.Kind.REAL, c.operand,
            DoubleArray(c.size) { c.valueAt(it) },
            if (c.hasGuards) IntArray(c.size) { c.literalAt(it) } else null,
        )
    } ?: ProductPayload(a, b, result, Product.Kind.REAL)
}

private fun ProductPayload.toProduct(): Product = when (kind) {
    Product.Kind.INTEGER -> {
        require(choiceOperand == null && choices == null && guards == null)
        Product(a, b, result)
    }
    Product.Kind.MIXED -> {
        require(choiceOperand == null && choices == null && guards == null)
        Product.mixed(a, b, result)
    }
    Product.Kind.REAL -> if (choiceOperand == null) {
        require(choices == null && guards == null) { "'choices' and 'guards' need a 'choiceOperand'" }
        Product.real(a, b, result)
    } else {
        Product.real(a, b, result, choiceOperand, requireNotNull(choices) { "missing 'choices'" }, guards)
    }
}

private fun Abs.payload(): AbsPayload = when {
    isAffine -> AbsPayload(
        affineOperand = checkNotNull(affineOperand).toPayload(),
        affineResult = checkNotNull(affineResult).toPayload(),
    )
    isReal -> AbsPayload(operand, result, real = true)
    else -> AbsPayload(operand, result)
}

private fun AbsPayload.toAbs(): Abs {
    val hasAffine = affineOperand != null || affineResult != null
    require((operand != null || result != null) != hasAffine) { "state either simple or affine abs operands" }
    if (hasAffine) {
        require(!real) { "affine abs is integer-only" }
        return Abs(requireNotNull(affineOperand).toWideAffine(), requireNotNull(affineResult).toWideAffine())
    }
    val op = requireNotNull(operand)
    val res = requireNotNull(result)
    return if (real) Abs.real(op, res) else Abs(op, res)
}

private fun DivMod.payload(): DivModPayload = if (isWide) {
    DivModPayload(
        constantDivisor = checkNotNull(constantDivisor),
        convention = convention,
        wideDividend = checkNotNull(wideDividend).toPayload(),
        wideQuotient = checkNotNull(wideQuotient).toPayload(),
        wideRemainder = checkNotNull(wideRemainder).toPayload(),
    )
} else {
    DivModPayload(dividend, quotient, remainder, divisor, constantDivisor, convention)
}

private fun DivModPayload.toDivMod(): DivMod {
    if (wideDividend != null || wideQuotient != null || wideRemainder != null) {
        require(dividend == null && quotient == null && remainder == null && divisor == null)
        return DivMod(
            requireNotNull(wideDividend).toWideAffine(),
            requireNotNull(constantDivisor),
            requireNotNull(wideQuotient).toWideAffine(),
            requireNotNull(wideRemainder).toWideAffine(),
            convention,
        )
    }
    require((divisor == null) != (constantDivisor == null)) { "state exactly one of 'divisor' and 'constantDivisor'" }
    val a = requireNotNull(dividend)
    val q = requireNotNull(quotient)
    val r = requireNotNull(remainder)
    return if (divisor !=
        null) DivMod(a, divisor, q, r, convention) else DivMod(a, requireNotNull(constantDivisor), q, r, convention)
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
    factorCodec<Product, ProductPayload>("product", { it.payload() }, { it.toProduct() }).withNonJsonPayload(
        { p ->
            BinaryProductPayload(
                p.a, p.b, p.result, p.kind, p.choiceOperand,
                p.choices?.let(::PresentCollection), p.guards?.let(::PresentCollection),
            )
        },
        { p ->
            ProductPayload(p.a, p.b, p.result, p.kind, p.choiceOperand, p.choices?.elements, p.guards?.elements)
        },
    ),
    factorCodec<Power, PowerPayload>("power", { it.payload() }, { it.toPower() }),
    factorCodec<Abs, AbsPayload>("abs", { it.payload() }, { it.toAbs() }),
    factorCodec<ArrayMinMax, ArrayMinMaxPayload>(
        "arrayMinMax",
        { ArrayMinMaxPayload(it.result, it.xs, it.max, it.isReal, it.realConstant) },
        {
            if (it.real) ArrayMinMax.real(it.result, it.xs, it.max, it.constant)
            else ArrayMinMax(it.result, it.xs, it.max)
        },
    ),
    factorCodec<DivMod, DivModPayload>("divMod", { it.payload() }, { it.toDivMod() }),
    factorCodec<RealFiniteDomain, RealFiniteDomainPayload>(
        "realFiniteDomain",
        { RealFiniteDomainPayload(it.variable, it.values) },
        { RealFiniteDomain(it.variable, it.values) },
    ),
    factorCodec<RealFunction, RealFunctionPayload>(
        "realFunction",
        { RealFunctionPayload(it.kind, it.arguments, it.result) },
        { RealFunction(it.kind, it.arguments, it.result) },
    ),
)
