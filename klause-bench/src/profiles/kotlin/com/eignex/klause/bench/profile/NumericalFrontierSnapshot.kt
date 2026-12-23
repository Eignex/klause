package com.eignex.klause.bench.profile

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceScope
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put

// Reflection keeps solver ownership and inspection types out of the published API.
internal object NumericalFrontierSnapshot {
    fun field(owner: Any, name: String): Any? {
        var type: Class<*>? = owner.javaClass
        while (type != null) {
            val selected = type.declaredFields.singleOrNull { it.name == name }
            if (selected != null) return selected.apply { isAccessible = true }.get(owner)
            type = type.superclass
        }
        error("missing $name on ${owner.javaClass.name}")
    }

    fun scope(value: SourceScope): JsonObject = buildJsonObject {
        put("revision", value.revision.identity)
        put("semantics", value.revision.semantics)
        value.objective?.let {
            put("objective", it.identity)
            put("sense", it.sense.name)
        }
        put("condition", condition(value.condition))
    }

    fun condition(value: SourceCondition): JsonObject = buildJsonObject {
        put("bools", buildJsonObject {
            value.bools.toSortedMap().forEach { (id, pin) -> put(id.toString(), pin) }
        })
        put("lower", coefficients(value.lower))
        put("upper", coefficients(value.upper))
    }

    fun coefficients(values: Map<SourceCoordinate, BigFraction>): JsonArray = buildJsonArray {
        values.entries.sortedWith(compareBy({ it.key.kind.ordinal }, { it.key.id })).forEach { (id, value) ->
            add(buildJsonObject {
                put("kind", id.kind.name)
                put("id", id.id)
                put("value", value.toString())
            })
        }
    }

    fun system(context: SourceProofContext): JsonObject = buildJsonObject {
        put("objective", coefficients(context.objective))
        put("constant", context.objectiveConstant.toString())
        put("sense", context.scope.objective?.sense?.name)
        put("condition", condition(context.scope.condition))
        put("premises", buildJsonArray {
            context.premises.toSortedMap().forEach { (id, premise) ->
                add(buildJsonObject {
                    put("id", id)
                    put("coefficients", coefficients(premise.inequality.coefficients))
                    put("rhs", premise.inequality.rhs.toString())
                    put("strict", premise.inequality.strict)
                    put("guards", buildJsonObject {
                        premise.guards.toSortedMap().forEach { (key, value) -> put(key.toString(), value) }
                    })
                    put("integerPins", coefficients(premise.integerPins))
                })
            }
        })
    }
}
