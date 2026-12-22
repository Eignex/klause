package com.eignex.klause.formats

import com.eignex.klause.factor.codec.FactorCodec
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.factor.codec.MissingFactorCodecException
import com.eignex.klause.formats.json.IntColumnDocument
import com.eignex.klause.formats.json.ProblemDocument
import com.eignex.klause.formats.json.RealColumnDocument
import com.eignex.klause.formats.json.SemanticsDocument
import com.eignex.klause.formats.json.SettingsDocument
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.ir.intdomain.intDomainFromRuns
import com.eignex.klause.ir.intdomain.runBounds
import com.eignex.util.collections.Bits
import com.eignex.util.collections.LongArrayList
import kotlinx.serialization.KSerializer
import kotlinx.serialization.SerializationException
import kotlinx.serialization.descriptors.SerialDescriptor
import kotlinx.serialization.encoding.Decoder
import kotlinx.serialization.encoding.Encoder
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonDecoder
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonEncoder
import kotlinx.serialization.json.JsonObject

/**
 * Serializes a native [Problem] using the [FactorCodec] registered for each factor's exact class.
 * JSON uses the compact document exposed by [com.eignex.klause.formats.json.ProblemJson].
 * Other formats use typed payloads. Register this serializer contextually to embed a problem in a record.
 *
 * Decoding uses the same registry as encoding. Custom payload serializers must support the caller's format.
 * An unregistered factor class raises [MissingFactorCodecException].
 */
class ProblemSerializer(
    /** Codecs this serializer reads and writes factors with. */
    val codecs: FactorCodecs = FactorCodecs.builtin,
) : KSerializer<Problem> {
    internal val jsonDocumentSerializer: KSerializer<ProblemDocument<Any>> =
        ProblemDocument.serializer(codecs.nodeSerializer)

    private val binaryCodecs by lazy { codecs.forNonJson() }
    private val binaryDocumentSerializer by lazy { ProblemDocument.serializer(binaryCodecs.nodeSerializer) }

    override val descriptor: SerialDescriptor get() = binaryDocumentSerializer.descriptor

    override fun serialize(encoder: Encoder, value: Problem) {
        if (encoder is JsonEncoder) {
            encoder.encodeSerializableValue(jsonDocumentSerializer, value.toDocument(codecs))
        } else {
            encoder.encodeSerializableValue(binaryDocumentSerializer, value.toDocument(binaryCodecs))
        }
    }

    override fun deserialize(decoder: Decoder): Problem {
        if (decoder is JsonDecoder) {
            val element = decoder.decodeJsonElement()
            requireKnownFactorKeys(element)
            val document = checkedDocument { decoder.json.decodeFromJsonElement(jsonDocumentSerializer, element) }
            return toProblem(document, codecs)
        }
        val document = checkedDocument { decoder.decodeSerializableValue(binaryDocumentSerializer) }
        return toProblem(document, binaryCodecs)
    }

    /** Shared instances. */
    companion object {
        /** A serializer over [FactorCodecs.builtin]. */
        val default: ProblemSerializer by lazy { ProblemSerializer() }
    }

    private fun Problem.toDocument(registry: FactorCodecs): ProblemDocument<Any> = ProblemDocument(
        bools = numBoolVars,
        ints = List(numIntVars) { v -> intColumn(declaredIntDomains, v) },
        reals = List(numRealVars) { v -> realColumn(realLower[v], realUpper[v], v) },
        factors = factors.mapIndexed { index, factor -> encodeFactor(index, factor, registry) },
        implied = impliedFactorMask?.let { mask -> mask.indices.filter { mask[it] } }?.takeIf { it.isNotEmpty() },
        symmetryBreaking = hasSymmetryBreaking,
        settings = SettingsDocument.of(settings),
        semantics = semantics.takeUnless {
            !it.hasOverrides && it.declared == defaultIrSemantics.declared
        }?.let { SemanticsDocument.of(it) },
    )

    private fun encodeFactor(index: Int, factor: Factor, registry: FactorCodecs): Any {
        val path = "$.factors[$index]"
        val codec = registry.forFactor(factor)
            ?: throw MissingFactorCodecException(path, "no factor codec for ${factor::class.simpleName ?: factor}")
        return withPath(path) { codec.encode(registry, factor, path) }
    }

    private fun requireKnownFactorKeys(element: JsonElement) {
        val factors = (element as? JsonObject)?.get("factors") as? JsonArray ?: return
        factors.forEachIndexed { index, factor -> codecs.requireKnownKey(factor, "$.factors[$index]") }
    }

    private fun toProblem(document: ProblemDocument<Any>, registry: FactorCodecs): Problem {
        withPath("$.bools") {
            require(document.bools in 0..Lit.MAX_BOOL_VARS) {
                "Boolean variable count ${document.bools} must be in [0, ${Lit.MAX_BOOL_VARS}]"
            }
        }
        val factors = Array(document.factors.size) { index ->
            val payload = document.factors[index]
            withPath("$.factors[$index].${registry.codecFor(payload).key}") { registry.factor(payload) }
        }
        val implied = document.implied?.let { indices ->
            BooleanArray(factors.size).also { mask ->
                indices.forEachIndexed { i, factor ->
                    withPath("$.implied[$i]") {
                        require(factor in factors.indices) { "implied factor $factor is not a factor index" }
                    }
                    mask[factor] = true
                }
            }
        }
        val reals = document.reals
        val realLower = DoubleArray(reals.size)
        val realUpper = DoubleArray(reals.size)
        reals.forEachIndexed { index, column ->
            withPath("$.reals[$index]") {
                require(column.lower == null || column.lower.isFinite()) { "lower bound must be finite or absent" }
                require(column.upper == null || column.upper.isFinite()) { "upper bound must be finite or absent" }
            }
            realLower[index] = column.lower ?: Double.NEGATIVE_INFINITY
            realUpper[index] = column.upper ?: Double.POSITIVE_INFINITY
        }
        return withPath("$") {
            Problem(
                numBoolVars = document.bools,
                numIntVars = document.ints.size,
                declaredIntDomains = intDomains(document.ints),
                factors = factors,
                impliedFactorMask = implied,
                hasSymmetryBreaking = document.symmetryBreaking,
                numRealVars = reals.size,
                realLower = realLower,
                realUpper = realUpper,
                settings = document.settings?.toSettings() ?: ProblemSettings(),
                semantics = document.semantics?.toSemantics() ?: defaultIrSemantics,
            )
        }
    }

    private fun intDomains(columns: List<IntColumnDocument>): SourceIntDomains {
        val lower = LongArray(columns.size)
        val upper = LongArray(columns.size)
        val openLo = Bits(columns.size)
        val openHi = Bits(columns.size)
        columns.forEachIndexed { v, column ->
            withPath("$.ints[$v]") {
                require(column.lower == null || column.upper == null || column.lower <= column.upper) {
                    "lower bound ${column.lower} exceeds upper bound ${column.upper}"
                }
                require(column.values == null || (column.lower != null && column.upper != null)) {
                    "a value set needs a closed range; an open column states its finite box as 'box'"
                }
                require(column.box == null || column.lower == null || column.upper == null) {
                    "a closed column states its value set as 'values'"
                }
            }
            column.lower?.let { lower[v] = it } ?: openLo.set(v)
            column.upper?.let { upper[v] = it } ?: openHi.set(v)
        }
        val bounds = IntBounds.fromModelBounds(
            lower,
            upper,
            openLo.takeIf { it.cardinality() > 0 },
            openHi.takeIf { it.cardinality() > 0 },
        )
        if (columns.none { it.values != null || it.box != null }) return SourceIntDomains.ofBounds(bounds)
        val domains = Array(columns.size) { v ->
            val column = columns[v]
            val runs = column.values ?: column.box
            withPath("$.ints[$v]") {
                if (runs == null) {
                    require(column.lower != null && column.upper != null) {
                        "an open column needs a 'box' when another column states a value set"
                    }
                    IntDomain(column.lower, column.upper)
                } else {
                    domainOfRuns(runs)
                }
            }
        }
        return SourceIntDomains.ofDomains(domains, shared = true, modelBounds = bounds)
    }

    private fun domainOfRuns(runs: List<LongArray>): IntDomain {
        require(runs.isNotEmpty()) { "a value set needs at least one run" }
        val flat = LongArrayList(runs.size * 2)
        runs.forEachIndexed { i, run ->
            require(run.size == 2 && run[0] <= run[1]) { "run $i must be [lo, hi] with lo <= hi" }
            // A strict gap keeps the run list canonical, so its encoding is unique.
            require(i == 0 || (run[0] > flat.last() && run[0] - 1 > flat.last())) {
                "run $i must start past the previous run with a gap"
            }
            flat.add(run[0])
            flat.add(run[1])
        }
        return intDomainFromRuns(flat)
    }

    private fun intColumn(domains: SourceIntDomains, v: Int): IntColumnDocument {
        val bounds = domains.bounds
        val lower = if (bounds.hasLower(v)) bounds.lower(v) else null
        val upper = if (bounds.hasUpper(v)) bounds.upper(v) else null
        val closed = lower != null && upper != null
        val stated = if (closed) domains.declaredOrNull(v) else domains.statedOrNull(v)
        val runs = stated?.let { domain ->
            withPath("$.ints[$v]") { domain.runBounds() }.toList().chunked(2) { longArrayOf(it[0], it[1]) }
        }?.takeUnless { closed && it.size == 1 && it[0][0] == lower && it[0][1] == upper }
        return IntColumnDocument(lower, upper, values = runs.takeIf { closed }, box = runs.takeUnless { closed })
    }

    private fun realColumn(lower: Double, upper: Double, v: Int): RealColumnDocument = withPath("$.reals[$v]") {
        require(!lower.isNaN() && lower != Double.POSITIVE_INFINITY) { "lower bound $lower is not a real or -inf" }
        require(!upper.isNaN() && upper != Double.NEGATIVE_INFINITY) { "upper bound $upper is not a real or +inf" }
        RealColumnDocument(lower.takeIf { it.isFinite() }, upper.takeIf { it.isFinite() })
    }
}

private inline fun <T> checkedDocument(block: () -> T): T = try {
    block()
} catch (e: SerializationException) {
    throw e
} catch (e: IllegalArgumentException) {
    throw SerializationException(e.message ?: "malformed problem document", e)
}

private class DocumentPathException(path: String, cause: IllegalArgumentException) :
    SerializationException("$path: ${cause.message}", cause)

// Constructor invariants need the document path even after the underlying decoder has finished.
private inline fun <T> withPath(path: String, block: () -> T): T = try {
    block()
} catch (e: DocumentPathException) {
    throw e
} catch (e: IllegalArgumentException) {
    throw DocumentPathException(path, e)
}
