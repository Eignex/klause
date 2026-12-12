package com.eignex.klause.factor.codec

import com.eignex.klause.arithmetic.json.BigIntSerializer
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanInterval
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BigInt
import kotlinx.serialization.Serializable

// Literals are `Lit` codes; `reified` is the Boolean variable equivalent to the body.

@Serializable
internal class ClausePayload(val literals: IntArray)

@Serializable
internal class CardinalityPayload(val literals: IntArray, val min: Int, val max: Int)

@Serializable
internal class XorPayload(val literals: IntArray, val parity: Int)

@Serializable
internal class GaussianXorPayload(val rows: List<XorPayload>)

@Serializable
internal class PseudoBooleanPayload(
    val literals: IntArray,
    val op: PbOp,
    val coefficients: LongArray? = null,
    val bound: Long? = null,
    val wideCoefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >? = null,
    @Serializable(with = BigIntSerializer::class) val wideBound: BigInt? = null,
)

@Serializable
internal class PseudoBooleanIntervalPayload(
    val literals: IntArray,
    val coefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >,
    @Serializable(with = BigIntSerializer::class) val lower: BigInt,
    @Serializable(with = BigIntSerializer::class) val upper: BigInt,
)

@Serializable
internal class ReifiedCardinalityPayload(val reified: Int, val literals: IntArray, val min: Int, val max: Int)

@Serializable
internal class ReifiedPseudoBooleanPayload(
    val reified: Int,
    val literals: IntArray,
    val op: PbOp,
    val coefficients: LongArray? = null,
    val bound: Long? = null,
    val wideCoefficients: List<
        @Serializable(with = BigIntSerializer::class)
        BigInt,
        >? = null,
    @Serializable(with = BigIntSerializer::class) val wideBound: BigInt? = null,
)

@Serializable
private class BinaryPseudoBooleanPayload(
    val literals: IntArray,
    val op: PbOp,
    val coefficients: PresentCollection<LongArray>? = null,
    val bound: Long? = null,
    val wideCoefficients: PresentCollection<
        List<
            @Serializable(with = BigIntSerializer::class)
            BigInt,
            >,
        >? = null,
    @Serializable(with = BigIntSerializer::class) val wideBound: BigInt? = null,
)

@Serializable
private class BinaryReifiedPseudoBooleanPayload(val reified: Int, val body: BinaryPseudoBooleanPayload)

private fun PseudoBooleanPayload.toBinary() =
    BinaryPseudoBooleanPayload(
        literals, op, coefficients?.let(::PresentCollection), bound,
        wideCoefficients?.let(::PresentCollection), wideBound,
    )

private fun BinaryPseudoBooleanPayload.toPayload() =
    PseudoBooleanPayload(literals, op, coefficients?.elements, bound, wideCoefficients?.elements, wideBound)

private fun ReifiedPseudoBooleanPayload.toBinary() = BinaryReifiedPseudoBooleanPayload(
    reified,
    PseudoBooleanPayload(literals, op, coefficients, bound, wideCoefficients, wideBound).toBinary(),
)

private fun BinaryReifiedPseudoBooleanPayload.toPayload(): ReifiedPseudoBooleanPayload {
    val p = body.toPayload()
    return ReifiedPseudoBooleanPayload(
        reified, p.literals, p.op, p.coefficients, p.bound, p.wideCoefficients, p.wideBound,
    )
}

private fun Xor.payload(): XorPayload = XorPayload(literals, targetParity)

private fun XorPayload.toXor(): Xor = Xor(literals, parity)

internal fun booleanFactorCodecs(): List<FactorCodec<*, *>> = listOf(
    factorCodec<Clause, ClausePayload>("clause", { ClausePayload(it.literals) }, { Clause(it.literals) }),
    factorCodec<Cardinality, CardinalityPayload>(
        "cardinality",
        { CardinalityPayload(it.literals, it.min, it.max) },
        { Cardinality(it.literals, it.min, it.max) },
    ),
    factorCodec<Xor, XorPayload>("xor", { it.payload() }, { it.toXor() }),
    factorCodec<GaussianXor, GaussianXorPayload>(
        "gaussianXor",
        { factor -> GaussianXorPayload(factor.constraints.map { it.payload() }) },
        { payload -> GaussianXor(payload.rows.map { it.toXor() }) },
    ),
    factorCodec<PseudoBoolean, PseudoBooleanPayload>(
        "pseudoBoolean",
        { pb ->
            val c = pb.sourceConstants
            PseudoBooleanPayload(
                pb.sourceLiterals, pb.op, c.longCoefficients, c.longBound, c.wideCoefficients, c.wideBound,
            )
        },
        { p ->
            integralRow(
                p.coefficients, p.bound, p.wideCoefficients, p.wideBound,
                { weights, bound -> PseudoBoolean(weights, p.literals, p.op, bound) },
                { weights, bound -> PseudoBoolean(weights, p.literals, p.op, bound) },
            )
        },
    ).withNonJsonPayload(PseudoBooleanPayload::toBinary, BinaryPseudoBooleanPayload::toPayload),
    factorCodec<PseudoBooleanInterval, PseudoBooleanIntervalPayload>(
        "pseudoBooleanInterval",
        { row ->
            val literals = row.sourceLiterals
            PseudoBooleanIntervalPayload(literals, List(literals.size) { row.sourceConstants.exactCoeff(it) },
                row.lower, row.upper)
        },
        { row -> PseudoBooleanInterval(row.coefficients.toTypedArray(), row.literals, row.lower, row.upper) },
    ),
    factorCodec<ReifiedCardinality, ReifiedCardinalityPayload>(
        "reifiedCardinality",
        { ReifiedCardinalityPayload(it.auxBoolVar, it.literals, it.min, it.max) },
        { ReifiedCardinality(it.reified, it.literals, it.min, it.max) },
    ),
    factorCodec<ReifiedPseudoBoolean, ReifiedPseudoBooleanPayload>(
        "reifiedPseudoBoolean",
        { pb ->
            val c = pb.sourceConstants
            ReifiedPseudoBooleanPayload(
                pb.auxBoolVar, pb.sourceLiterals, pb.op,
                c.longCoefficients, c.longBound, c.wideCoefficients, c.wideBound,
            )
        },
        { p ->
            integralRow(
                p.coefficients, p.bound, p.wideCoefficients, p.wideBound,
                { weights, bound -> ReifiedPseudoBoolean(p.reified, weights, p.literals, p.op, bound) },
                { weights, bound -> ReifiedPseudoBoolean(p.reified, weights, p.literals, p.op, bound) },
            )
        },
    ).withNonJsonPayload(ReifiedPseudoBooleanPayload::toBinary, BinaryReifiedPseudoBooleanPayload::toPayload),
)
