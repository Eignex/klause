package com.eignex.klause.theory

import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BigInt
import kotlin.jvm.JvmInline

// An encoding installation shares this immutable condition snapshot across its relations,
// so each attribution retains every premise without a copy of the complete assignment.
internal class EncodingConditions(
    integers: Map<SourceIntId, BigInt>,
    booleans: Map<SourceBoolId, Boolean>,
) {
    private val integerPins = integers.toMap()
    private val booleanPins = booleans.toMap()

    val isEmpty: Boolean get() = integerPins.isEmpty() && booleanPins.isEmpty()

    fun integers(): Map<SourceIntId, BigInt> = integerPins.toMap()
    fun booleans(): Map<SourceBoolId, Boolean> = booleanPins.toMap()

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
class EncodingAttribution internal constructor(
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
    internal val conditions: EncodingConditions = EncodingConditions.of(integerConditions, booleanConditions),
) {
    private val boolIds = booleans.toList()
    private val intIds = integers.toList()
    private val realIds = reals.toList()
    private val intMap = integerEmbeddings.toMap()
    private val realMap = realEmbeddings.toMap()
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
    val integerEmbeddings: Map<SourceIntId, TheoryRealId> get() = intMap.toMap()

    /** Original real coordinates represented in the private theory namespace. */
    val realEmbeddings: Map<SourceRealId, TheoryRealId> get() = realMap.toMap()

    /** Private defining coordinates omitted from source witness publication. */
    val auxiliaries: List<TheoryRealId> get() = auxiliaryIds.toList()

    /** Exact source integer pins supporting a conditioned relation. */
    val integerConditions: Map<SourceIntId, BigInt> get() = conditions.integers()

    /** Source Boolean pins supporting a conditioned relation. */
    val booleanConditions: Map<SourceBoolId, Boolean> get() = conditions.booleans()

    internal fun atFactorIndex(index: Int): EncodingAttribution = EncodingAttribution(
        index, boolIds, intIds, realIds, intMap, realMap, auxiliaryIds,
        affineAuxiliaries = affineDefinitions, linearGuards = guardDefinitions, conditions = conditions,
    )
}
