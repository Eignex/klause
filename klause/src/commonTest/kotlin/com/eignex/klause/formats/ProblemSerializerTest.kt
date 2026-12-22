package com.eignex.klause.formats

import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.factor.codec.factorCodecSamples
import com.eignex.klause.formats.json.Parity
import com.eignex.klause.formats.json.ProblemDocument
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.formats.json.RealColumnDocument
import com.eignex.klause.formats.json.parityCodec
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.skema.SchemaJson
import kotlinx.serialization.BinaryFormat
import kotlinx.serialization.Contextual
import kotlinx.serialization.ExperimentalSerializationApi
import kotlinx.serialization.Serializable
import kotlinx.serialization.SerializationException
import kotlinx.serialization.cbor.Cbor
import kotlinx.serialization.modules.SerializersModule
import kotlinx.serialization.protobuf.ProtoBuf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

@OptIn(ExperimentalSerializationApi::class)
class ProblemSerializerTest {
    private val serializer = ProblemSerializer.default
    private val json = ProblemJson.default
    private val binaryFormats: List<BinaryFormat> = listOf(Cbor, ProtoBuf)

    @Test
    fun `binary documents should preserve the kind and payload of every built in factor`() {
        val samples = factorCodecSamples()
        val factors = samples.map { it.second }
        val source = Problem(
            numBoolVars = 6,
            intBounds = IntBounds.fromModelBounds(LongArray(6) { -10 }, LongArray(6) { 10 }, null, null),
            factors = factors.toTypedArray(),
            numRealVars = 4,
            realLower = DoubleArray(4) { -5.0 },
            realUpper = DoubleArray(4) { 5.0 },
        )
        assertEquals(FactorCodecs.builtin.codecs.map { it.key }.toSet(), samples.map { it.first }.toSet())

        for (format in binaryFormats) {
            val decoded = roundTrip(format, source)

            assertEquals(factors.map { it::class }, decoded.factors.map { it::class })
            assertEquals(factors.map { it.structuralKey() }, decoded.factors.map { it.structuralKey() })
            assertEquals(json.encodeToJsonElement(source), json.encodeToJsonElement(decoded))
        }
    }

    @Test
    fun `binary documents should preserve a compact JSON problem and its metadata`() {
        val document = """{"bools":2,"ints":[{"lower":-9223372036854775808,"upper":9223372036854775807,
          "values":[[-9223372036854775808,-9223372036854775808],[3,7]]},{"upper":5,"box":[[-20,5]]}],
          "reals":[{"lower":-0.0},{"upper":0.125}],"factors":[{"clause":{"literals":[0,3]}},
          {"exactRealEquality":{"real":1,"value":{"add":[{"pi":{}},{"power":[{"log":"2"},3]}]}}}],
          "implied":[0],"symmetryBreaking":true,"settings":{"bitsetThreshold":128,"largeSpanThreshold":100},
          "semantics":{"declared":{"format":"MPS","numericAuthority":"DECIMAL_LITERALS","floats":"continuous",
          "undeclaredIntegers":{"lower":0},"undeclaredReals":{"upper":"15/7"},
          "feasibilityTolerance":{"absolute":"1/1000000"}},"effective":{"format":"MPS",
          "numericAuthority":"DECIMAL_LITERALS","floats":"continuous","undeclaredIntegers":{},
          "undeclaredReals":{"upper":"15/7"},"feasibilityTolerance":{"absolute":"1/1000000"}}}}"""
        val expected = SchemaJson.parseToJsonElement(document)
        val source = json.decodeFromString(document)

        assertEquals(expected, SchemaJson.encodeToJsonElement(serializer, source))
        val decodedJson = SchemaJson.decodeFromString(serializer, document)
        assertEquals(expected, json.encodeToJsonElement(decodedJson))
        for (format in binaryFormats) {
            val decoded = roundTrip(format, source)

            assertEquals(expected, json.encodeToJsonElement(decoded))
            assertEquals((-0.0).toRawBits(), decoded.realLower[0].toRawBits())
        }
    }

    @Test
    fun `binary documents should preserve exact rational and algebraic coordinates`() {
        val document = """{"reals":[{},{},{}],"factors":[{"exactRealEquality":{
          "real":0,"value":"18446744073709551616/3"}},{"exactRealEquality":{
          "real":1,"value":{"root":{"terms":[[0,"-2"],[1024,"1"]],"index":2}}}},{"exactRealEquality":{
          "real":2,"value":{"root":{"coefficients":["-2","0","1"],"index":2}}}}]}"""
        val source = json.decodeFromString(document)

        for (format in binaryFormats) {
            val decoded = roundTrip(format, source)

            assertEquals(
                source.factors.map { (it as ExactRealEquality).structuralKey() },
                decoded.factors.map { (it as ExactRealEquality).structuralKey() },
            )
            assertEquals(SchemaJson.parseToJsonElement(document), json.encodeToJsonElement(decoded))
        }
    }

    @Test
    fun `binary documents should preserve empty factor collections`() {
        val source = json.decodeFromString(
            """{"factors":[
                 {"linear":{"vars":[],"coefficients":[],"bound":0,"op":"EQ"}}]}""",
        )

        for (format in binaryFormats) {
            val decoded = roundTrip(format, source)

            assertEquals(0, (decoded.factors.single() as Linear).size)
            assertEquals(json.encodeToJsonElement(source), json.encodeToJsonElement(decoded))
        }
    }

    @Test
    fun `a binary record should preserve a problem with its custom factors`() {
        val codec = ProblemSerializer(FactorCodecs.builtin + parityCodec)
        val module = SerializersModule { contextual(Problem::class, codec) }
        val formats = listOf(Cbor { serializersModule = module }, ProtoBuf { serializersModule = module })
        val source = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(10), null, null),
            factors = arrayOf(Parity(0, even = true)),
        )
        val record = ModelRecord("parity", source)

        for (format in formats) {
            val bytes = format.encodeToByteArray(ModelRecord.serializer(), record)
            val decoded = format.decodeFromByteArray(ModelRecord.serializer(), bytes)

            assertEquals(record.name, decoded.name)
            val factor = decoded.problem.factors.single() as Parity
            assertEquals(source.factors.single().structuralKey(), factor.structuralKey())
        }
    }

    @Test
    fun `binary documents should preserve the presence of empty optional arrays`() {
        val document = """{"bools":1,"ints":[{}],"reals":[{},{}],"factors":[
          {"pseudoBoolean":{"literals":[],"op":"LE","coefficients":[],"bound":0}},
          {"reifiedPseudoBoolean":{"reified":0,"literals":[],"op":"LE","wideCoefficients":[],
            "wideBound":"18446744073709551616"}},
          {"globalCardinality":{"xs":[],"cover":[],"countVars":[]}},
          {"globalCardinality":{"xs":[],"cover":[],"countLow":[],"countHigh":[]}},
          {"diffn":{"xs":[],"ys":[],"widths":[],"heights":[],"widthVars":[],"heightVars":[]}},
          {"element":{"index":0,"result":0,"real":true,"realValues":[]}},
          {"element":{"index":0,"result":1,"real":true,"vars":[]}},
          {"product":{"a":0,"b":1,"result":0,"kind":"REAL","choiceOperand":0,"choices":[],"guards":[]}},
          {"symmetryHandling":{"generators":[{"ints":[],"bools":[]}],"lexOrder":[]}}
        ]}"""
        val source = json.decodeFromString(document)
        val canonical = json.encodeToJsonElement(source)
        val keys = source.factors.map { it.structuralKey() }

        for (format in binaryFormats) {
            val decoded = roundTrip(format, source)

            assertEquals(keys, decoded.factors.map { it.structuralKey() })
            assertEquals(canonical, json.encodeToJsonElement(decoded))
        }
    }

    @Test
    fun `binary documents should reject nonfinite explicit real bounds`() {
        val document = ProblemDocument<Any>(reals = listOf(RealColumnDocument(lower = Double.NaN)))
        val documentSerializer = ProblemDocument.serializer(FactorCodecs.builtin.nodeSerializer)
        val bytes = Cbor.encodeToByteArray(documentSerializer, document)

        val failure = assertFailsWith<SerializationException> { Cbor.decodeFromByteArray(serializer, bytes) }

        assertTrue("$.reals[0]" in failure.message.orEmpty(), failure.message)
    }

    @Test
    fun `binary and JSON documents should round-trip exact real expressions deeper than 128 levels`() {
        var expression: ExactRealExpression = ExactRealExpression.Pi
        repeat(256) { expression = ExactRealExpression.Function(ExactRealFunction.EXP, expression) }
        val source = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(LongArray(0), LongArray(0), null, null),
            factors = arrayOf(ExactRealEquality(SourceRealId(0), ExactRealValue(expression))),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val jsonRoundTripped = json.decodeFromJsonElement(json.encodeToJsonElement(source))
        assertEquals(
            (source.factors.single() as ExactRealEquality).structuralKey(),
            (jsonRoundTripped.factors.single() as ExactRealEquality).structuralKey(),
        )
        for (format in binaryFormats) {
            val decoded = roundTrip(format, source)
            assertEquals(
                (source.factors.single() as ExactRealEquality).structuralKey(),
                (decoded.factors.single() as ExactRealEquality).structuralKey(),
            )
        }
    }

    private fun roundTrip(format: BinaryFormat, source: Problem): Problem =
        format.decodeFromByteArray(serializer, format.encodeToByteArray(serializer, source))
}

@Serializable
private class ModelRecord(val name: String, @Contextual val problem: Problem)
