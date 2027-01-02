package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.numbers.BigInt
import kotlin.jvm.JvmInline

// An encoding installation shares this immutable condition snapshot across its relations,
// so each attribution retains every premise without a copy of the complete assignment.
@InternalKlauseApi
class EncodingConditions(
    integers: Map<SourceIntId, BigInt>,
    booleans: Map<SourceBoolId, Boolean>,
) {
    private val integerPins = integers.toMap()
    private val booleanPins = booleans.toMap()

    val isEmpty: Boolean get() = integerPins.isEmpty() && booleanPins.isEmpty()

    fun integers(): Map<SourceIntId, BigInt> = integerPins.toMap()
    fun booleans(): Map<SourceBoolId, Boolean> = booleanPins.toMap()

    @InternalKlauseApi
    companion object {
        val EMPTY = EncodingConditions(emptyMap(), emptyMap())

        fun of(integers: Map<SourceIntId, BigInt>, booleans: Map<SourceBoolId, Boolean>): EncodingConditions =
            if (integers.isEmpty() && booleans.isEmpty()) EMPTY else EncodingConditions(integers, booleans)
    }
}

/** A real coordinate in a private theory projection, distinct from a source declaration. */
@JvmInline
value class TheoryRealId(
    /** Position in the combined theory's real namespace. */
    val index: Int,
) {
    init {
        require(index >= 0)
    }
}

/** Immutable source correspondence retained with one installed whole-factor relation. */
class EncodingAttribution @InternalKlauseApi constructor(
    /** Original factor index in the canonical preparation. */
    val sourceFactorIndex: Int,
    booleans: List<SourceBoolId>,
    integers: List<SourceIntId>,
    reals: List<SourceRealId>,
    integerEmbeddings: Map<SourceIntId, TheoryRealId> = emptyMap(),
    realEmbeddings: Map<SourceRealId, TheoryRealId> = emptyMap(),
    auxiliaries: List<TheoryRealId> = emptyList(),
    integerConditions: Map<SourceIntId, BigInt> = emptyMap(),
    booleanConditions: Map<SourceBoolId, Boolean> = emptyMap(),
    affineAuxiliaries: List<EncodingAffineExpression> = emptyList(),
    linearGuards: List<LinearEncodingFormula> = emptyList(),
    @InternalKlauseApi
    val conditions: EncodingConditions = EncodingConditions.of(integerConditions, booleanConditions),
) {
    private val boolIds = booleans.toList()
    private val intIds = integers.toList()
    private val realIds = reals.toList()
    private val intPairs = integerEmbeddings.snapshotEmbeddings { it.index }
    private val realPairs = realEmbeddings.snapshotEmbeddings { it.index }
    private val auxiliaryIds = auxiliaries.toList()
    private val affineDefinitions = affineAuxiliaries.toList()
    private val guardDefinitions = linearGuards.toList()

    /** Private affine reconstruction definitions, expanded into source coordinates before solving. */
    val affineAuxiliaries: List<EncodingAffineExpression> get() = affineDefinitions.toList()

    /** Private Boolean definitions, expanded into complete source comparisons before solving. */
    val linearGuards: List<LinearEncodingFormula> get() = guardDefinitions.toList()

    /** Source Boolean coordinates; linear targets retain their identity. */
    val booleans: List<SourceBoolId> get() = boolIds.toList()

    /** Source integer coordinates; linear targets retain their identity. */
    val integers: List<SourceIntId> get() = intIds.toList()

    /** Source real coordinates; linear targets retain their identity. */
    val reals: List<SourceRealId> get() = realIds.toList()

    /** Exact integer embeddings retaining their declared domains and source conditions. */
    val integerEmbeddings: Map<SourceIntId, TheoryRealId> get() = intPairs.embeddings(::SourceIntId)

    /** Original real coordinates represented in the private theory namespace. */
    val realEmbeddings: Map<SourceRealId, TheoryRealId> get() = realPairs.embeddings(::SourceRealId)

    /** Private defining coordinates omitted from source witness publication. */
    val auxiliaries: List<TheoryRealId> get() = auxiliaryIds.toList()

    /** Exact source integer pins supporting a conditioned relation. */
    val integerConditions: Map<SourceIntId, BigInt> get() = conditions.integers()

    /** Source Boolean pins supporting a conditioned relation. */
    val booleanConditions: Map<SourceBoolId, Boolean> get() = conditions.booleans()

    @InternalKlauseApi
    fun atFactorIndex(index: Int): EncodingAttribution = EncodingAttribution(
        index, boolIds, intIds, realIds, integerEmbeddings, realEmbeddings, auxiliaryIds,
        affineAuxiliaries = affineDefinitions, linearGuards = guardDefinitions, conditions = conditions,
    )
}

// Each factor keeps its own attribution, but few consumers need a lookup table. Both ids are nonnegative
// Ints, so one word retains each pair in the encoder's iteration order.
private inline fun <K> Map<K, TheoryRealId>.snapshotEmbeddings(indexOf: (K) -> Int): LongArray {
    if (isEmpty()) return emptyLongArray()
    val pairs = LongArray(size)
    var position = 0
    for ((source, target) in this) {
        pairs[position++] = (indexOf(source).toLong() shl Int.SIZE_BITS) or target.index.toLong()
    }
    return pairs
}

private inline fun <K> LongArray.embeddings(sourceId: (Int) -> K): Map<K, TheoryRealId> {
    if (isEmpty()) return emptyMap()
    val result = LinkedHashMap<K, TheoryRealId>(size)
    for (pair in this) result[sourceId((pair ushr Int.SIZE_BITS).toInt())] = TheoryRealId(pair.toInt())
    return result
}
