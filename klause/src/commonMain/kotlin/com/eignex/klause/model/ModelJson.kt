package com.eignex.klause.model

import com.eignex.skema.serialization.CompactSerializer
import com.eignex.skema.serialization.JsonNode
import com.eignex.skema.serialization.JsonNodeCatalog
import com.eignex.skema.serialization.JsonNodeShape.Literal
import com.eignex.skema.serialization.JsonNodeShape.Operand
import com.eignex.skema.serialization.JsonNodeShape.Operands
import com.eignex.skema.serialization.jsonNode
import kotlinx.serialization.DeserializationStrategy
import kotlinx.serialization.KSerializer
import kotlinx.serialization.SerializationException
import kotlinx.serialization.builtins.ListSerializer
import kotlinx.serialization.descriptors.SerialDescriptor
import kotlinx.serialization.descriptors.buildClassSerialDescriptor
import kotlinx.serialization.encoding.CompositeEncoder
import kotlinx.serialization.encoding.Decoder
import kotlinx.serialization.encoding.Encoder
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonDecoder
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonEncoder
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.doubleOrNull

/**
 * Compact JSON vocabularies of schema entries and expressions. Each node is one operator key
 * holding its operands, a named reference is `{"ref": name}` and an integer literal is a bare
 * number. Other formats keep the sealed-class representation.
 *
 * Keys shared with Kumulant follow the portable expression profile: integer division is
 * `truncDiv`/`truncMod`, and `div` stays real division. Encoding writes two-operand shapes:
 * [IntScale] is `mul` with the coefficient first, and [IntSum], [IntMin], [IntMax], [And] and [Or]
 * over more than two children nest to the left. Decoding merges `add`, `and` and `or` chains back
 * into one node, so trees built with the DSL operators round-trip unchanged.
 */
object ModelJson {
    /** Every model vocabulary, for composing into another [JsonNodeCatalog]. */
    val serializers: List<CompactSerializer<*>>
        get() = listOf(
            SchemaEntrySerializer,
            VarSpecSerializer,
            BoolExprSerializer,
            IntExprSerializer,
            SetExprSerializer,
            ContinuousRealExprSerializer,
        )

    /** Catalog resolving nested model vocabularies, including during JSON Schema generation. */
    val catalog: JsonNodeCatalog = JsonNodeCatalog(::resolveMul) { serializers }
}

// `mul` is IntScale when its left operand is a number, as constant multiplication encodes, else IntMul.
private fun resolveMul(candidates: List<JsonNode>, payload: JsonElement): JsonNode {
    val left = (payload as? JsonArray)?.firstOrNull() as? JsonPrimitive
    val type = if (left != null && !left.isString && left.doubleOrNull != null) IntScale::class else IntMul::class
    return candidates.singleOrNull { it.type == type } ?: throw SerializationException("ambiguous operator 'mul'")
}

private val chainListDescriptor: SerialDescriptor = ListSerializer(JsonElement.serializer()).descriptor

private fun chainNodeDescriptor(operator: String): SerialDescriptor =
    buildClassSerialDescriptor("com.eignex.klause.model.Chain.$operator") {
        element(operator, chainListDescriptor)
    }

private val addChainDescriptor = chainNodeDescriptor("add")
private val minChainDescriptor = chainNodeDescriptor("min")
private val maxChainDescriptor = chainNodeDescriptor("max")
private val andChainDescriptor = chainNodeDescriptor("and")
private val orChainDescriptor = chainNodeDescriptor("or")

// Encodes an n-ary operator as left-nested binary pairs using an explicit heap stack so flat chains never overflow.
private fun <T> JsonEncoder.encodeLeftChain(
    operatorDescriptor: SerialDescriptor,
    children: List<T>,
    serializer: KSerializer<T>,
) {
    val pairCount = children.size - 1
    val objects = arrayOfNulls<CompositeEncoder>(pairCount)
    val arrays = arrayOfNulls<CompositeEncoder>(pairCount)
    var current: Encoder = this
    for (i in 0 until pairCount) {
        val obj = current.beginStructure(operatorDescriptor)
        objects[i] = obj
        val arr = obj.encodeInlineElement(operatorDescriptor, 0).beginCollection(chainListDescriptor, 2)
        arrays[i] = arr
        if (i < pairCount - 1) {
            current = arr.encodeInlineElement(chainListDescriptor, 0)
        }
    }
    val innermost = checkNotNull(arrays[pairCount - 1])
    innermost.encodeSerializableElement(chainListDescriptor, 0, serializer, children[0])
    innermost.encodeSerializableElement(chainListDescriptor, 1, serializer, children[1])
    innermost.endStructure(chainListDescriptor)
    checkNotNull(objects[pairCount - 1]).endStructure(operatorDescriptor)
    for (i in pairCount - 2 downTo 0) {
        val arr = checkNotNull(arrays[i])
        arr.encodeSerializableElement(chainListDescriptor, 1, serializer, children[pairCount - i])
        arr.endStructure(chainListDescriptor)
        checkNotNull(objects[i]).endStructure(operatorDescriptor)
    }
}

// Peels left-nested chains iteratively so decoding mirrors the DSL without recursing per pair.
private fun peelLeftChain(element: JsonElement, operator: String): List<JsonElement>? {
    val firstItems = chainArrayOrNull(element, operator) ?: return null
    if (firstItems.isEmpty() || chainArrayOrNull(firstItems[0], operator) == null) return null
    val reversed = ArrayList<JsonElement>()
    var current: JsonElement = element
    while (true) {
        val items = chainArrayOrNull(current, operator)
        if (items == null || items.isEmpty()) {
            reversed.add(current)
            break
        }
        for (i in items.lastIndex downTo 1) reversed.add(items[i])
        current = items[0]
    }
    reversed.reverse()
    return reversed
}

private fun chainArrayOrNull(element: JsonElement, operator: String): JsonArray? {
    val obj = element as? JsonObject ?: return null
    if (obj.size != 1) return null
    return obj[operator] as? JsonArray
}

private fun varSpecNodes(): List<JsonNode> = listOf(
    jsonNode<BoolSpec>("bool"),
    jsonNode<PresenceSpec>("presence", Operand, "valueName"),
    jsonNode<NominalSpec>("nominal", Operand, "labels"),
    jsonNode<IntSpec>("int", Operands, "min", "max"),
    jsonNode<IntDomainSpec>("intDomain"),
    jsonNode<FloatSpec>("float"),
    jsonNode<SetSpec>("set", Operand, "universe"),
    jsonNode<MultipleSpec>("multiple", Operand, "labels"),
)

/** Compact JSON serializer of [SchemaEntry]: variable declarations plus `{"constraint": expr}`. */
object SchemaEntrySerializer : CompactSerializer<SchemaEntry>(
    "com.eignex.klause.model.SchemaEntry",
    SchemaEntry::class,
    ModelJson.catalog,
    {
        varSpecNodes() + listOf(
            ConstraintRole.REQUIRED to "constraint",
            ConstraintRole.IMPLIED to "implied",
            ConstraintRole.SYMMETRY_BREAKING to "symmetryBreaking",
        ).map { (role, key) ->
            jsonNode<NamedConstraint>(key, Operand, "expr", fixed = mapOf("role" to JsonPrimitive(role.name)))
        }
    },
)

/** Compact JSON serializer of [VarSpec], sharing the declaration keys of [SchemaEntrySerializer]. */
object VarSpecSerializer : CompactSerializer<VarSpec>(
    "com.eignex.klause.model.VarSpec",
    VarSpec::class,
    ModelJson.catalog,
    ::varSpecNodes,
)

/** Compact JSON serializer of [IntExpr]. */
object IntExprSerializer : CompactSerializer<IntExpr>(
    "com.eignex.klause.model.IntExpr",
    IntExpr::class,
    ModelJson.catalog,
    {
        listOf(
            jsonNode<IntRef>("ref", Operand, "name"),
            jsonNode<IntLit>("const", Literal, "value"),
            jsonNode<IntScale>("mul", Operands, "coeff", "child"),
            jsonNode<IntSum>("add", Operand, "children"),
            jsonNode<IntMul>("mul", Operands, "left", "right"),
            jsonNode<IntDiv>("truncDiv", Operands, "num", "den"),
            jsonNode<IntMod>("truncMod", Operands, "num", "den"),
            jsonNode<IntPower>("pow", Operands, "base", "exponent"),
            jsonNode<IntAbs>("abs", Operand, "child"),
            jsonNode<IntMin>("min", Operand, "children"),
            jsonNode<IntMax>("max", Operand, "children"),
            jsonNode<IntIfThenElse>("if", Operands, "cond", "thenE", "elseE"),
            jsonNode<IntElement>("element"),
            jsonNode<SetCard>("card", Operand, "set"),
        )
    },
) {
    private val rawDecoder = object : DeserializationStrategy<IntExpr> {
        override val descriptor: SerialDescriptor get() = this@IntExprSerializer.descriptor
        override fun deserialize(decoder: Decoder): IntExpr = super@IntExprSerializer.deserialize(decoder)
    }

    override fun serialize(encoder: Encoder, value: IntExpr) {
        if (encoder is JsonEncoder) {
            when {
                value is IntSum && value.children.size > 2 -> {
                    encoder.encodeLeftChain(addChainDescriptor, value.children, this)
                    return
                }
                value is IntMin && value.children.size > 2 -> {
                    encoder.encodeLeftChain(minChainDescriptor, value.children, this)
                    return
                }
                value is IntMax && value.children.size > 2 -> {
                    encoder.encodeLeftChain(maxChainDescriptor, value.children, this)
                    return
                }
            }
        }
        super.serialize(encoder, value)
    }

    override fun deserialize(decoder: Decoder): IntExpr {
        if (decoder !is JsonDecoder) return super.deserialize(decoder)
        val element = decoder.decodeJsonElement()
        peelLeftChain(element, "add")?.let { items ->
            return IntSum(items.map { decoder.json.decodeFromJsonElement(this, it) })
        }
        return decoder.json.decodeFromJsonElement(rawDecoder, element)
    }
}

/** Compact JSON serializer of [BoolExpr]; [IntCompare] takes its operator's key, such as `{"ge": [l, r]}`. */
object BoolExprSerializer : CompactSerializer<BoolExpr>(
    "com.eignex.klause.model.BoolExpr",
    BoolExpr::class,
    ModelJson.catalog,
    {
        listOf(
            jsonNode<BoolRef>("ref", Operand, "name", fixed = mapOf("negated" to JsonPrimitive(false))),
            jsonNode<BoolRef>("notRef", Operand, "name", fixed = mapOf("negated" to JsonPrimitive(true))),
            jsonNode<NominalEq>("nominalEq", Operands, "name", "label"),
            jsonNode<Not>("not", Operand, "child"),
            jsonNode<And>("and", Operand, "children"),
            jsonNode<Or>("or", Operand, "children"),
            jsonNode<XorExpr>("xor", Operand, "children"),
            jsonNode<Implies>("implies", Operands, "left", "right"),
            jsonNode<Iff>("iff", Operands, "left", "right"),
            jsonNode<AtMost>("atMost"),
            jsonNode<AtLeast>("atLeast"),
            jsonNode<CardinalityExpr>("cardinality"),
            jsonNode<PseudoBooleanExpr>("pseudoBoolean"),
        ) + IntCmpOp.entries.map { op ->
            jsonNode<IntCompare>(
                op.name.lowercase(),
                Operands,
                "left",
                "right",
                fixed = mapOf("op" to JsonPrimitive(op.name)),
            )
        } + listOf(
            jsonNode<FloatLinearConstraint>("floatLinear"),
            jsonNode<ContinuousRealEquality>("realEq", Operands, "left", "right"),
            jsonNode<AllDifferent>("allDifferent", Operand, "terms"),
            jsonNode<SymmetricAllDifferent>("symmetricAllDifferent"),
            jsonNode<InverseChannel>("inverse"),
            jsonNode<TableConstraint>("table"),
            jsonNode<RegularExpr>("regular"),
            jsonNode<CostRegularExpr>("costRegular"),
            jsonNode<MddExpr>("mdd"),
            jsonNode<CostMddExpr>("costMdd"),
            jsonNode<CircuitExpr>("circuit"),
            jsonNode<SubcircuitExpr>("subcircuit"),
            jsonNode<CumulativeExpr>("cumulative"),
            jsonNode<DisjunctiveExpr>("disjunctive"),
            jsonNode<SortExpr>("sort"),
            jsonNode<IncreasingExpr>("increasing"),
            jsonNode<DiffnExpr>("diffn"),
            jsonNode<SetIn>("in", Operands, "elem", "set"),
            jsonNode<SetNominalIn>("labelIn", Operands, "label", "set"),
            jsonNode<SetSubsetOf>("subset", Operands, "left", "right"),
            jsonNode<SetDisjoint>("disjoint", Operands, "left", "right"),
            jsonNode<SetEq>("setEq", Operands, "left", "right"),
            jsonNode<AllDifferentOpt>("allDifferentOpt"),
            jsonNode<CumulativeExprOpt>("cumulativeOpt"),
            jsonNode<DisjunctiveExprOpt>("disjunctiveOpt"),
            jsonNode<NValueExprOpt>("nValueOpt"),
            jsonNode<NValueExpr>("nValue"),
            jsonNode<GccExprOpt>("gccOpt"),
            jsonNode<LexExpr>("lexLess"),
            jsonNode<VariableCumulativeExpr>("cumulativeVars"),
            jsonNode<FactorConstraint>("factor"),
        )
    },
) {
    private val rawDecoder = object : DeserializationStrategy<BoolExpr> {
        override val descriptor: SerialDescriptor get() = this@BoolExprSerializer.descriptor
        override fun deserialize(decoder: Decoder): BoolExpr = super@BoolExprSerializer.deserialize(decoder)
    }

    override fun serialize(encoder: Encoder, value: BoolExpr) {
        if (encoder is JsonEncoder) {
            when {
                value is And && value.children.size > 2 -> {
                    encoder.encodeLeftChain(andChainDescriptor, value.children, this)
                    return
                }
                value is Or && value.children.size > 2 -> {
                    encoder.encodeLeftChain(orChainDescriptor, value.children, this)
                    return
                }
            }
        }
        super.serialize(encoder, value)
    }

    override fun deserialize(decoder: Decoder): BoolExpr {
        if (decoder !is JsonDecoder) return super.deserialize(decoder)
        val element = decoder.decodeJsonElement()
        peelLeftChain(element, "and")?.let { items ->
            return And(items.map { decoder.json.decodeFromJsonElement(this, it) })
        }
        peelLeftChain(element, "or")?.let { items ->
            return Or(items.map { decoder.json.decodeFromJsonElement(this, it) })
        }
        return decoder.json.decodeFromJsonElement(rawDecoder, element)
    }
}

/** Compact JSON serializer of [SetExpr]. */
object SetExprSerializer : CompactSerializer<SetExpr>(
    "com.eignex.klause.model.SetExpr",
    SetExpr::class,
    ModelJson.catalog,
    {
        listOf(
            jsonNode<SetRef>("ref", Operand, "name"),
            jsonNode<SetLiteral>("elements", Operand, "elements"),
            jsonNode<SetNominalLiteral>("labels", Operand, "labels"),
            jsonNode<SetUnion>("union", Operands, "left", "right"),
            jsonNode<SetIntersect>("intersect", Operands, "left", "right"),
            jsonNode<SetDiff>("diff", Operands, "left", "right"),
        )
    },
)

/** Compact JSON serializer of [ContinuousRealExpr]. */
object ContinuousRealExprSerializer : CompactSerializer<ContinuousRealExpr>(
    "com.eignex.klause.model.ContinuousRealExpr",
    ContinuousRealExpr::class,
    ModelJson.catalog,
    {
        listOf(
            jsonNode<ContinuousRealExpr.Affine>("affine"),
            jsonNode<ContinuousRealExpr.Multiply>("mul", Operands, "left", "right"),
            jsonNode<ContinuousRealExpr.Power>("pow", Operands, "base", "exponent"),
        )
    },
)
