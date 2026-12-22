package com.eignex.klause.factor.codec

import com.eignex.klause.arithmetic.json.BigFractionSerializer
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.global.ReifiedNValue
import com.eignex.klause.factor.global.Sort
import com.eignex.klause.factor.global.SymmetricAllDifferent
import com.eignex.klause.factor.global.ValuePrecede
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.Serializable

// `presents` are the optional-presence literals of an optional global, aligned with its operands.

// Exact affine operand over typed column/literal lists (with legacy `terms` decoding).
@Serializable
internal class AllDifferentOperandPayload(
    val boolLits: IntArray? = null,
    val vars: IntArray? = null,
    val realVars: IntArray? = null,
    val terms: IntArray? = null,
    val coefficients: List<
        @Serializable(with = BigFractionSerializer::class)
        BigFraction,
        > = emptyList(),
    @Serializable(with = BigFractionSerializer::class) val constant: BigFraction = BigFraction.ZERO,
)

@Serializable
internal class AllDifferentPayload(
    val vars: IntArray? = null,
    val presents: IntArray? = null,
    val except: LongArray? = null,
    val boundsConsistent: Boolean = false,
    val affine: Boolean = false,
    val operands: List<AllDifferentOperandPayload>? = null,
    val activator: Int? = null,
)

@Serializable
internal class AllDifferentTuplesPayload(val tuples: List<IntArray>)

// Counts are either `countVars` columns or fixed `countLow`..`countHigh` ranges.
@Serializable
internal class GlobalCardinalityPayload(
    val xs: IntArray,
    val cover: LongArray,
    val countVars: IntArray? = null,
    val countLow: IntArray? = null,
    val countHigh: IntArray? = null,
    val closed: Boolean = false,
    val presents: IntArray? = null,
)

@Serializable
internal class NValuePayload(
    val n: Int,
    val xs: IntArray,
    val mode: NValue.Mode = NValue.Mode.Eq,
    val presents: IntArray? = null,
    val except: LongArray? = null,
)

@Serializable
internal class ReifiedNValuePayload(
    val reified: Int,
    val n: Int,
    val xs: IntArray,
    val mode: NValue.Mode = NValue.Mode.Eq,
    val presents: IntArray? = null,
    val except: LongArray? = null,
)

@Serializable
internal class IncreasingPayload(val xs: IntArray, val strict: Boolean)

@Serializable
internal class SortPayload(val xs: IntArray, val ys: IntArray)

@Serializable
internal class ValuePrecedePayload(val s: Long, val t: Long, val xs: IntArray)

@Serializable
internal class LexLessPayload(val xs: IntArray, val ys: IntArray, val strict: Boolean)

@Serializable
internal class InversePayload(val f: IntArray, val g: IntArray, val fOffset: Int = 0, val gOffset: Int = 0)

@Serializable
internal class SymmetricAllDifferentPayload(val xs: IntArray, val indexOffset: Int = 0)

@Serializable
internal class CircuitPayload(val succ: IntArray, val subcircuit: Boolean = false)

@Serializable
internal class BinPackingPayload(val bins: IntArray, val sizes: LongArray, val capacity: Long)

@Serializable
private class BinaryGlobalCardinalityPayload(
    val xs: IntArray,
    val cover: LongArray,
    val countVars: PresentCollection<IntArray>? = null,
    val countLow: PresentCollection<IntArray>? = null,
    val countHigh: PresentCollection<IntArray>? = null,
    val closed: Boolean = false,
    val presents: IntArray? = null,
)

private fun GlobalCardinalityPayload.toBinary() = BinaryGlobalCardinalityPayload(
    xs, cover, countVars?.let(::PresentCollection), countLow?.let(::PresentCollection),
    countHigh?.let(::PresentCollection), closed, presents,
)

private fun BinaryGlobalCardinalityPayload.toPayload() = GlobalCardinalityPayload(
    xs, cover, countVars?.elements, countLow?.elements, countHigh?.elements, closed, presents,
)

private fun IntArray.orNullIfEmpty(): IntArray? = takeIf { it.isNotEmpty() }

private fun LongArray.orNullIfEmpty(): LongArray? = takeIf { it.isNotEmpty() }

private fun AllDifferent.Operand.toPayload(): AllDifferentOperandPayload {
    val references = this.references
    val weights = this.coefficients
    val boolLits = IntArrayList()
    val intVars = IntArrayList()
    val realVars = IntArrayList()
    val boolCoeffs = ArrayList<BigFraction>()
    val intCoeffs = ArrayList<BigFraction>()
    val realCoeffs = ArrayList<BigFraction>()
    for (index in references.indices) {
        val reference = references[index]
        val coefficient = weights[index]
        when {
            Term.isBool(reference) -> {
                boolLits.add(Term.lit(reference))
                boolCoeffs += coefficient
            }

            Term.isInt(reference) -> {
                intVars.add(Term.intVar(reference))
                intCoeffs += coefficient
            }

            else -> {
                realVars.add(Term.realVar(reference))
                realCoeffs += coefficient
            }
        }
    }
    return AllDifferentOperandPayload(
        boolLits = boolLits.toIntArray().orNullIfEmpty(),
        vars = intVars.toIntArray().orNullIfEmpty(),
        realVars = realVars.toIntArray().orNullIfEmpty(),
        coefficients = boolCoeffs + intCoeffs + realCoeffs,
        constant = constant,
    )
}

private fun AllDifferentOperandPayload.toOperand(): AllDifferent.Operand {
    val legacy = terms
    if (legacy != null) {
        require(boolLits == null && vars == null && realVars == null) {
            "operand cannot combine legacy terms with typed coordinates"
        }
        require(legacy.size == coefficients.size) { "terms and coefficients must align" }
        val decoded = IntArray(legacy.size) { index ->
            val code = legacy[index]
            val tag = code and 3
            require(code >= 0 && tag != 3) { "invalid legacy term code $code" }
            val payload = code ushr 2
            when (tag) {
                0 -> Term.ofIntVar(payload)
                1 -> Term.ofLit(payload)
                else -> Term.ofRealVar(payload)
            }
        }
        return AllDifferent.Operand(decoded, coefficients, constant)
    }
    val bLits = boolLits ?: emptyIntArray()
    val iVars = vars ?: emptyIntArray()
    val rVars = realVars ?: emptyIntArray()
    val total = bLits.size + iVars.size + rVars.size
    require(total == coefficients.size) { "terms and coefficients must align" }
    val references = IntArray(total) { index ->
        when {
            index < bLits.size -> Term.ofLit(bLits[index])
            index < bLits.size + iVars.size -> Term.ofIntVar(iVars[index - bLits.size])
            else -> Term.ofRealVar(rVars[index - bLits.size - iVars.size])
        }
    }
    return AllDifferent.Operand(references, coefficients, constant)
}

private fun AllDifferent.payload(): AllDifferentPayload = if (isAffine) {
    AllDifferentPayload(
        affine = true,
        operands = operands.map { it.toPayload() }.ifEmpty { null },
        activator = activator.takeUnless { it == LinearRow.ALWAYS },
    )
} else {
    AllDifferentPayload(vars, presents.orNullIfEmpty(), exceptSet.orNullIfEmpty(), boundsConsistent)
}

private fun AllDifferentPayload.toAllDifferent(): AllDifferent = if (affine) {
    require(vars == null && presents == null && except == null && !boundsConsistent)
    AllDifferent(
        (operands ?: emptyList()).map { it.toOperand() },
        activator ?: LinearRow.ALWAYS,
    )
} else {
    require(operands == null && activator == null)
    AllDifferent(requireNotNull(vars), presents ?: IntArray(0), except ?: LongArray(0), boundsConsistent)
}

internal fun globalFactorCodecs(): List<FactorCodec<*, *>> = listOf(
    factorCodec<AllDifferent, AllDifferentPayload>("allDifferent", { it.payload() }, { it.toAllDifferent() }),
    factorCodec<AllDifferentTuples, AllDifferentTuplesPayload>(
        "allDifferentTuples",
        { AllDifferentTuplesPayload(it.tuples) },
        { AllDifferentTuples(it.tuples) },
    ),
    factorCodec<GlobalCardinality, GlobalCardinalityPayload>(
        "globalCardinality",
        {
            GlobalCardinalityPayload(
                it.xs, it.cover, it.countVars, it.countLow, it.countHigh, it.closed, it.presents.orNullIfEmpty(),
            )
        },
        {
            GlobalCardinality(
                it.xs, it.cover, it.countVars, it.countLow, it.countHigh, it.closed, it.presents ?: IntArray(0),
            )
        },
    ).withNonJsonPayload(GlobalCardinalityPayload::toBinary, BinaryGlobalCardinalityPayload::toPayload),
    factorCodec<NValue, NValuePayload>(
        "nValue",
        { NValuePayload(it.n, it.xs, it.mode, it.presents.orNullIfEmpty(), it.exceptSet.orNullIfEmpty()) },
        { NValue(it.n, it.xs, it.mode, it.presents ?: IntArray(0), it.except ?: LongArray(0)) },
    ),
    factorCodec<ReifiedNValue, ReifiedNValuePayload>(
        "reifiedNValue",
        {
            ReifiedNValuePayload(
                it.auxBoolVar, it.n, it.xs, it.mode, it.presents.orNullIfEmpty(), it.exceptSet.orNullIfEmpty(),
            )
        },
        { ReifiedNValue(it.reified, it.n, it.xs, it.mode, it.presents ?: IntArray(0), it.except ?: LongArray(0)) },
    ),
    factorCodec<Increasing, IncreasingPayload>(
        "increasing",
        { IncreasingPayload(it.xs, it.strict) },
        { Increasing(it.xs, it.strict) },
    ),
    factorCodec<Sort, SortPayload>("sort", { SortPayload(it.xs, it.ys) }, { Sort(it.xs, it.ys) }),
    factorCodec<ValuePrecede, ValuePrecedePayload>(
        "valuePrecede",
        { ValuePrecedePayload(it.s, it.t, it.xs) },
        { ValuePrecede(it.s, it.t, it.xs) },
    ),
    factorCodec<LexLess, LexLessPayload>(
        "lexLess",
        { LexLessPayload(it.xs, it.ys, it.strict) },
        { LexLess(it.xs, it.ys, it.strict) },
    ),
    factorCodec<Inverse, InversePayload>(
        "inverse",
        { InversePayload(it.f, it.g, it.fOffset, it.gOffset) },
        { Inverse(it.f, it.g, it.fOffset, it.gOffset) },
    ),
    factorCodec<SymmetricAllDifferent, SymmetricAllDifferentPayload>(
        "symmetricAllDifferent",
        { SymmetricAllDifferentPayload(it.xs, it.indexOffset) },
        { SymmetricAllDifferent(it.xs, it.indexOffset) },
    ),
    factorCodec<Circuit, CircuitPayload>(
        "circuit",
        { CircuitPayload(it.succ, it.subcircuit) },
        { Circuit(it.succ, it.subcircuit) },
    ),
    factorCodec<BinPacking, BinPackingPayload>(
        "binPacking",
        { BinPackingPayload(it.bins, it.sizes, it.capacity) },
        { BinPacking(it.bins, it.sizes, it.capacity) },
    ),
)
