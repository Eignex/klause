package com.eignex.klause.bench.profile

import com.eignex.klause.bench.metric.ExactObjective
import com.eignex.klause.bench.metric.sha256
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.booleanOrNull
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.contentOrNull
import kotlinx.serialization.json.int
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlinx.serialization.json.put
import java.io.File
import java.util.TreeMap

// Decides whether an `integer-lineage` capture of OrdinaryArithmeticLearningProfile (route=catalog) holds a
// qualifying replay under #3843 protocol v3: an admitted learned integer row with a later use, absent from the
// source and prepared rows, that this checker rederives exactly from its premises. Premises are loaded from the
// captured models, from the captured objective for the objective cutoff, or from earlier admitted rows the checker
// has itself rederived. Every derivation step is recomputed here with exact integer arithmetic, independently of
// the solver's derivation code: exact combination at a pivot with gcd normalization, saturation and scaled
// rounding over declared box endpoints, and the division rule over distances from them.
//
// usage: IntegerRowReplayCheck capture=ordinary-learning.jsonl [case=lab-case.json] [format=json|tsv]
// `case` is one line of `lab cases --json`: the accepted run the capture replays. Its source digest, objective and
// terminal status must match the capture's. `format=tsv` prints only the REPLAY line records.sh reads
// (stored arm, problem, seed, repetition), and nothing when the capture does not qualify.
internal object IntegerRowReplayCheck {
    @JvmStatic
    fun main(args: Array<String>) {
        val options = args.associate { it.substringBefore('=') to it.substringAfter('=') }
        require(options.keys.all { it in setOf("capture", "case", "format") }) { "unknown option" }
        val format = options["format"] ?: "json"
        require(format in setOf("json", "tsv"))
        val capture = File(requireNotNull(options["capture"]) { "capture=PATH is required" }).readLines()
        val case = options["case"]?.let { Json.parseToJsonElement(File(it).readText().trim()).jsonObject }
        val report = check(capture, case)
        if (format == "json") {
            println(report)
        } else {
            (report["replay"] as? JsonPrimitive)?.contentOrNull?.let(::println)
        }
    }

    fun check(lines: List<String>, case: JsonObject?): JsonObject {
        val records = lines.filter { it.isNotBlank() }.map { Json.parseToJsonElement(it).jsonObject }
        val arm = records.singleOrNull { it.string("event") == "arm-result" }
        val sessions = records.filter { it.string("event") == "native-capture" }
        val rows = ArrayList<JsonObject>()
        var selected: JsonObject? = null
        var failure: String? = when {
            arm == null -> "capture has no single arm result"
            sessions.isEmpty() -> "capture has no native session"
            sessions.any { it.string("traceMode") != "integer-lineage" } -> "capture is not an integer-lineage trace"
            else -> null
        }
        if (failure == null) {
            for (session in sessions) {
                for (row in SessionReplay(session).rows()) {
                    rows += row
                    if (selected == null && row["qualifies"]?.jsonPrimitive?.booleanOrNull == true) selected = row
                }
            }
            if (selected == null) {
                failure = if (rows.isEmpty()) "no admitted integer row" else {
                    rows.first()["failure"]?.jsonPrimitive?.contentOrNull ?: "no qualifying row"
                }
            }
        }
        val status = arm?.let { terminalStatus(it.string("sourceConclusion")) }
        val objective = arm?.string("exactObjective")
        val match = case?.let { matchCase(it, arm, status, objective) }
        val qualifies = selected != null
        return buildJsonObject {
            put("qualifies", qualifies && match?.second != false)
            put("rederivedRow", qualifies)
            put("failure", if (!qualifies) failure else match?.first)
            put("suite", arm?.string("suite"))
            put("problem", arm?.string("problem"))
            put("seed", arm?.get("seed")?.jsonPrimitive?.long)
            put("revision", arm?.string("revision"))
            put("sourceSha256", arm?.string("sourceSha256"))
            put("objective", objective)
            put("terminalStatus", status)
            put("nodes", arm?.get("nodes")?.takeIf { it !is JsonNull }?.jsonPrimitive?.long)
            put("parameters", arm?.get("parameters") ?: JsonNull)
            put("admittedRows", rows.size)
            put("rederivedRows", rows.count { it["rederived"]?.jsonPrimitive?.booleanOrNull == true })
            put("laterUsedRows", rows.count { it["laterUse"]?.jsonPrimitive?.booleanOrNull == true })
            put("cutoffFreeRows", rows.count { it["cutoffFree"]?.jsonPrimitive?.booleanOrNull == true })
            put("qualifyingRows", rows.count { it["qualifies"]?.jsonPrimitive?.booleanOrNull == true })
            put("row", selected ?: JsonNull)
            put("matchesCase", match?.second)
            put("replay", if (qualifies && match?.second == true) match.third else null)
            put("rows", JsonArray(rows.map { row ->
                JsonObject(row.filterKeys { it in ROW_SUMMARY_KEYS })
            }))
        }
    }

    private fun terminalStatus(conclusion: String?): String = when (conclusion) {
        "OPTIMAL" -> "OPTIMAL"
        "UNSATISFIABLE" -> "INFEASIBLE"
        "SATISFIABLE" -> "FEASIBLE"
        null, "UNKNOWN" -> "UNKNOWN"
        else -> conclusion
    }

    // The failure, whether every matched field agrees, and the REPLAY line for a match.
    private fun matchCase(
        case: JsonObject,
        arm: JsonObject?,
        status: String?,
        objective: String?,
    ): Triple<String?, Boolean, String?> {
        val record = case["record"] as? JsonObject
        val attributes = (case["problem"] as? JsonObject)?.obj("benchCase")?.obj("attributes")
        val caseStatus = when {
            case.string("status") != "DONE" || record == null -> "ERROR"
            // A completed satisfaction search is proven and feasible too; only an optimization case reaches an optimum.
            record.flag("proven") && record.flag("feasible") ->
                if (record.string("kind") == "optimize") "OPTIMAL" else "FEASIBLE"
            record.flag("proven") -> "INFEASIBLE"
            record.flag("feasible") -> "FEASIBLE"
            else -> "UNKNOWN"
        }
        val caseObjective = record?.let { it.string("exactObjective") ?: it.string("objective") }
            ?.let(ExactObjective::parse)?.toString()
        val digest = record?.obj("sourceHashes")?.string("model")
        val failure = when {
            arm == null -> "capture has no single arm result"
            digest != arm.string("sourceSha256") -> "source digest differs from the case"
            caseObjective != objective?.let(ExactObjective::parse)?.toString() -> "objective differs from the case"
            caseStatus != status -> "terminal status differs from the case"
            case["seed"]?.jsonPrimitive?.contentOrNull != arm["seed"]?.jsonPrimitive?.contentOrNull ->
                "seed differs from the case"
            attributes?.string("problem") != arm.string("problem") -> "problem differs from the case"
            else -> null
        }
        val line = listOf(case.string("arm"), attributes?.string("problem"), case["seed"]?.jsonPrimitive?.contentOrNull,
            case["repeat"]?.jsonPrimitive?.contentOrNull).joinToString("\t")
        return Triple(failure, failure == null, line)
    }
}

private fun JsonObject.string(key: String): String? = (this[key] as? JsonPrimitive)?.contentOrNull
private fun JsonObject.obj(key: String): JsonObject? = this[key] as? JsonObject
private fun JsonObject.flag(key: String): Boolean = (this[key] as? JsonPrimitive)?.booleanOrNull == true

private const val NO_GUARD = -1
private val FLOAT_LINEAR_KEYS =
    listOf("boolCoefficients", "intCoefficients", "realCoefficients", "realBound", "realLower", "realUpper")
private val ROW_SUMMARY_KEYS =
    setOf(
        "session", "id", "factor", "rederived", "laterUse", "novel", "cutoffFree", "qualifies", "failure", "rules",
        "premiseKinds",
    )
private val ZERO = bigIntOf(0)
private val ONE = bigIntOf(1)

private fun floorDivision(numerator: BigInt, divisor: BigInt): BigInt {
    require(divisor > ZERO)
    val quotient = numerator / divisor
    return if (numerator % divisor < ZERO) quotient - ONE else quotient
}

private fun ceilDivision(numerator: BigInt, divisor: BigInt): BigInt = -floorDivision(-numerator, divisor)

private fun lesser(left: BigInt, right: BigInt): BigInt = if (left <= right) left else right

/** A normalized `Σ coefficients·variables ≤ bound` under `guard` (a literal, or [NO_GUARD]). */
internal class ReplayRow(val variables: IntArray, val coefficients: List<BigInt>, val bound: BigInt, val guard: Int) {
    fun coefficient(variable: Int): BigInt {
        val index = variables.binarySearch(variable)
        return if (index < 0) ZERO else coefficients[index]
    }

    fun sameDirection(other: ReplayRow): Boolean =
        variables.contentEquals(other.variables) && coefficients == other.coefficients

    override fun equals(other: Any?): Boolean =
        other is ReplayRow && guard == other.guard && bound == other.bound && sameDirection(other)

    override fun hashCode(): Int = 31 * variables.contentHashCode() + coefficients.hashCode()

    fun json(): JsonObject = buildJsonObject {
        put("variables", JsonArray(variables.map(::JsonPrimitive)))
        put("coefficients", JsonArray(coefficients.map { JsonPrimitive(it.toString()) }))
        put("bound", bound.toString())
        put("guard", guard)
    }

    companion object {
        // Sums repeated variables, drops zero terms and divides by the coefficients' gcd, flooring the bound:
        // every activity is then a multiple of the divisor, so the floor keeps the integer points.
        fun of(terms: List<Pair<Int, BigInt>>, bound: BigInt, guard: Int): ReplayRow? {
            val merged = TreeMap<Int, BigInt>()
            for ((variable, coefficient) in terms) merged[variable] = (merged[variable] ?: ZERO) + coefficient
            merged.values.removeIf { it == ZERO }
            if (merged.isEmpty()) return null
            val divisor = merged.values.fold(ZERO) { acc, value -> acc.gcd(value) }
            return ReplayRow(merged.keys.toIntArray(), merged.values.map { it / divisor },
                floorDivision(bound, divisor), guard)
        }
    }
}

// Declared domain endpoints of the prepared model: the only box a retained row may rest on. A null side is
// open; only a rule that rests on it fails. Negative variables index Boolean `{0, 1}` coordinates via `b.inv()`.
internal class DeclaredBox(
    private val lower: List<BigInt?>,
    private val upper: List<BigInt?>,
    private val boolCount: Int = 0,
) {
    fun origin(variable: Int, coefficient: BigInt): BigInt =
        if (coefficient > ZERO) upper(variable) else lower(variable)

    fun span(variable: Int): BigInt = upper(variable) - lower(variable)
    fun lower(variable: Int): BigInt = if (variable < 0) boolEndpoint(variable, ZERO) else endpoint(lower, variable)
    fun upper(variable: Int): BigInt = if (variable < 0) boolEndpoint(variable, ONE) else endpoint(upper, variable)

    private fun boolEndpoint(variable: Int, value: BigInt): BigInt {
        val boolVar = variable.inv()
        if (boolVar !in 0 until boolCount) fail("Boolean variable $boolVar is out of range")
        return value
    }

    private fun endpoint(sides: List<BigInt?>, variable: Int): BigInt =
        sides.getOrNull(variable) ?: fail("variable $variable has no closed declared bound")
}

internal object ReplayArithmetic {
    // The opposite-sign combination that cancels [pivot], scaled by the coprime pivot magnitudes.
    fun combine(conflict: ReplayRow, reason: ReplayRow, pivot: Int): ReplayRow? {
        if (conflict.guard != NO_GUARD && reason.guard != NO_GUARD && conflict.guard != reason.guard) return null
        val a = conflict.coefficient(pivot)
        val b = reason.coefficient(pivot)
        if (a == ZERO || b == ZERO || a.signum() == b.signum()) return null
        val divisor = a.abs().gcd(b.abs())
        val left = b.abs() / divisor
        val right = a.abs() / divisor
        val terms = conflict.variables.indices.map { conflict.variables[it] to conflict.coefficients[it] * left } +
            reason.variables.indices.map { reason.variables[it] to reason.coefficients[it] * right }
        return ReplayRow.of(terms, conflict.bound * left + reason.bound * right,
            if (conflict.guard != NO_GUARD) conflict.guard else reason.guard)
    }

    private fun degree(row: ReplayRow, box: DeclaredBox): BigInt =
        row.variables.indices.fold(-row.bound) { acc, index ->
            acc + row.coefficients[index] * box.origin(row.variables[index], row.coefficients[index])
        }

    // Distances `z(j)` from the activity-maximizing declared endpoint turn the row into
    // `Σ |c(j)|·z(j) ≥ degree`. Saturation ([divisor] one) clips each weight to the degree; a larger divisor
    // applies scaled mixed-integer rounding. Null when the degree is not positive; the row itself when nothing changes.
    fun rounded(row: ReplayRow, divisor: BigInt, box: DeclaredBox): ReplayRow? {
        require(divisor > ZERO)
        val degree = degree(row, box)
        if (degree <= ZERO) return null
        val remainder = if (divisor == ONE) ZERO else degree % divisor
        val largest = row.coefficients.maxOf { it.abs() }
        if (remainder == ZERO && largest <= degree) return row
        val quotient = if (divisor == ONE) degree else ceilDivision(degree, divisor)
        val nextDegree = if (remainder == ZERO) degree else remainder * quotient
        val terms = row.variables.indices.map { index ->
            val coefficient = row.coefficients[index]
            val weight = lesser(coefficient.abs(), degree)
            val reduced = when {
                remainder == ZERO || weight <= remainder -> weight
                weight <= divisor -> remainder
                else -> remainder * (weight / divisor) + lesser(weight % divisor, remainder)
            }
            row.variables[index] to if (coefficient > ZERO) reduced else -reduced
        }
        val bound = terms.fold(-nextDegree) { acc, (variable, coefficient) ->
            acc + coefficient * box.origin(variable, coefficient)
        }
        return ReplayRow.of(terms, bound, row.guard)
    }

    // The division rule at [pivot] over distances from the declared endpoints: a term the pivot magnitude does not
    // divide is weakened by its remainder when that gives up no more violation on the live box than rounding it up.
    fun divided(row: ReplayRow, pivot: Int, box: DeclaredBox, live: Map<Int, Pair<BigInt, BigInt>>): ReplayRow? {
        val divisor = row.coefficient(pivot).abs()
        if (divisor == ZERO) return null
        if (divisor == ONE) return row
        var weakened = degree(row, box)
        val weights = row.coefficients.map { it.abs() }.toMutableList()
        for (index in weights.indices) {
            val variable = row.variables[index]
            val remainder = weights[index] % divisor
            if (remainder == ZERO) continue
            val (liveLower, liveUpper) = live[variable] ?: return null
            val span = box.span(variable)
            val reach = if (row.coefficients[index] > ZERO) box.upper(variable) - liveLower
            else liveUpper - box.lower(variable)
            if (remainder * (span - reach) > (divisor - remainder) * reach) continue
            weakened -= remainder * span
            weights[index] = weights[index] - remainder
        }
        val degree = ceilDivision(weakened, divisor)
        if (degree <= ZERO) return null
        val terms = row.variables.indices.map { index ->
            val weight = ceilDivision(weights[index], divisor)
            row.variables[index] to if (row.coefficients[index] > ZERO) weight else -weight
        }
        val bound = terms.fold(-degree) { acc, (variable, coefficient) ->
            acc + coefficient * box.origin(variable, coefficient)
        }
        return ReplayRow.of(terms, bound, row.guard)
    }
}

// The integer rows a model JSON states, by factor index, in normalized form with their guards. An integer row the
// checker cannot state keeps its variables in [opaque], so a novelty check can tell it is incomplete.
internal class ModelRows(model: JsonObject) {
    val factorCount: Int
    val columns: Int
    val box: DeclaredBox
    val rows: List<List<ReplayRow>>
    val opaque: List<IntArray>
    private val elements: Map<Int, JsonObject>

    init {
        val factors = model["factors"]?.jsonArray ?: JsonArray(emptyList())
        factorCount = factors.size
        val ints = model["ints"]?.jsonArray ?: JsonArray(emptyList())
        val bools = model["bools"]?.jsonPrimitive?.int ?: 0
        columns = ints.size
        fun side(key: String, valueIndex: Int) = ints.map { column ->
            val obj = column.jsonObject
            val runs = obj["values"]?.takeIf { it !is JsonNull }?.jsonArray?.takeIf { it.isNotEmpty() }
            if (runs != null) {
                runs.map { bigInteger(it.jsonArray[valueIndex]) }.reduce { acc, v ->
                    if ((valueIndex == 0 && v < acc) || (valueIndex == 1 && v > acc)) v else acc
                }
            } else {
                obj[key]?.takeIf { it !is JsonNull }?.let(::bigInteger)
            }
        }
        box = DeclaredBox(side("lower", 0), side("upper", 1), bools)
        val payloads = factors.map { it.jsonObject["linear"] as? JsonObject }
        val stated = factors.indices.map { index ->
            val factor = factors[index].jsonObject
            when {
                payloads[index] != null -> linearRows(checkNotNull(payloads[index]), bools)
                factor["pseudoBoolean"] is JsonObject ->
                    pseudoBooleanRows(factor.getValue("pseudoBoolean").jsonObject, bools)
                factor["reifiedPseudoBoolean"] is JsonObject ->
                    reifiedPseudoBooleanRows(factor.getValue("reifiedPseudoBoolean").jsonObject, bools)
                factor["cardinality"] is JsonObject ->
                    cardinalityRows(factor.getValue("cardinality").jsonObject, bools)
                factor["clause"] is JsonObject -> clauseRows(factor.getValue("clause").jsonObject, bools)
                else -> emptyList()
            }
        }
        rows = stated.map { it.orEmpty() }
        opaque = payloads.indices.filter { payloads[it] != null && stated[it] == null }.mapNotNull { index ->
            val payload = payloads[index] ?: return@mapNotNull null
            val boolCoords = payload["boolLits"]?.jsonArray?.map { (it.jsonPrimitive.int ushr 1).inv() }.orEmpty()
            val intCoords = payload["vars"]?.jsonArray?.map { it.jsonPrimitive.int }.orEmpty()
            (boolCoords + intCoords).sorted().distinct().toIntArray()
        }
        elements = factors.withIndex().mapNotNull { (index, factor) ->
            (factor.jsonObject["element"] as? JsonObject)?.let { index to it }
        }.toMap()
    }

    fun element(factor: Int): JsonObject? = elements[factor]

    // The rows of an exact linear payload over Boolean and integer terms, none for a row with real terms,
    // or null when the checker cannot state a discrete row.
    private fun linearRows(payload: JsonObject, boolCount: Int): List<ReplayRow>? {
        fun present(key: String): Boolean {
            val value = payload[key]
            return (value as? JsonArray)?.isNotEmpty() == true || (value is JsonPrimitive && value !is JsonNull)
        }
        if (present("realVars")) return emptyList()
        // A binary64-backed row over discrete columns can state the same row; the checker reads only exact rows.
        if (FLOAT_LINEAR_KEYS.any(::present)) return null
        val boolLits = payload["boolLits"]?.jsonArray?.map { it.jsonPrimitive.int }.orEmpty()
        val vars = payload["vars"]?.jsonArray?.map { it.jsonPrimitive.int } ?: return null
        val coefficients = (payload["coefficients"] ?: payload["wideCoefficients"])?.jsonArray?.map(::bigInteger)
        if (coefficients == null || coefficients.size != boolLits.size + vars.size) return null
        val (boolTerms, negShift) = if (boolLits.isEmpty()) {
            emptyList<Pair<Int, BigInt>>() to ZERO
        } else {
            booleanTerms(boolLits, coefficients.subList(0, boolLits.size), boolCount) ?: return null
        }
        val intTerms = vars.indices.map { vars[it] to coefficients[boolLits.size + it] }
        val upper = boolTerms + intTerms
        val lower = upper.map { (v, c) -> v to -c }
        fun le(bound: BigInt, guard: Int) = ReplayRow.of(upper, bound - negShift, guard)
        fun ge(bound: BigInt, guard: Int) = ReplayRow.of(lower, negShift - bound, guard)
        val reification = payload.string("reification") ?: "NONE"
        val activator = payload["activatorLit"]?.jsonPrimitive?.int ?: NO_GUARD
        val op = payload.string("op") ?: return intervalRows(payload, reification, ::le, ::ge)
        // A strict comparison over integer activity tightens to the adjacent integer bound.
        val strict = payload.flag("strict")
        val stated = (payload["bound"] ?: payload["wideBound"])?.let(::bigInteger) ?: return null
        val bound = when {
            !strict -> stated
            op == "LE" -> stated - ONE
            op == "GE" -> stated + ONE
            else -> return null
        }
        fun holding(guard: Int): List<ReplayRow?>? = when (op) {
            "LE" -> listOf(le(bound, guard))
            "GE" -> listOf(ge(bound, guard))
            "EQ" -> listOf(le(bound, guard), ge(bound, guard))
            "NE" -> emptyList()
            else -> null
        }

        // The complement of the relation, which holds when an equivalence's activator is false.
        fun failing(guard: Int): List<ReplayRow?>? = when (op) {
            "LE" -> listOf(ge(bound + ONE, guard))
            "GE" -> listOf(le(bound - ONE, guard))
            "NE" -> listOf(le(bound, guard), ge(bound, guard))
            "EQ" -> emptyList()
            else -> null
        }
        val rows = when (reification) {
            "NONE" -> holding(NO_GUARD)
            "IMPLIED" -> holding(activator)
            "EQUIVALENT" -> holding(activator)?.let { held -> failing(activator xor 1)?.let { held + it } }
            else -> null
        }
        return rows?.filterNotNull()
    }

    // Side divisors scale an interval's sides; the checker states only unscaled, unreified intervals.
    private fun intervalRows(
        payload: JsonObject,
        reification: String,
        le: (BigInt, Int) -> ReplayRow?,
        ge: (BigInt, Int) -> ReplayRow?,
    ): List<ReplayRow>? {
        val scaled = listOf("lowerDivisor", "upperDivisor").any { side ->
            payload[side]?.let { bigInteger(it) != ONE } == true
        }
        if (reification != "NONE" || scaled) return null
        val upper = payload["upper"]?.takeIf { it !is JsonNull }?.let(::bigInteger)
            ?.let { if (payload.flag("upperStrict")) it - ONE else it }
        val lower = payload["lower"]?.takeIf { it !is JsonNull }?.let(::bigInteger)
            ?.let { if (payload.flag("lowerStrict")) it + ONE else it }
        return listOfNotNull(upper?.let { le(it, NO_GUARD) }, lower?.let { ge(it, NO_GUARD) })
    }

    private fun pseudoBooleanRows(payload: JsonObject, boolCount: Int, guard: Int = NO_GUARD): List<ReplayRow> {
        val literals = payload["literals"]?.jsonArray?.map { it.jsonPrimitive.int } ?: return emptyList()
        val coefficients = (payload["coefficients"] ?: payload["wideCoefficients"])?.jsonArray?.map(::bigInteger)
            ?: return emptyList()
        val op = payload.string("op") ?: return emptyList()
        val bound = (payload["bound"] ?: payload["wideBound"])?.let(::bigInteger) ?: return emptyList()
        if (literals.size != coefficients.size || literals.isEmpty()) return emptyList()
        val (terms, negShift) = booleanTerms(literals, coefficients, boolCount) ?: return emptyList()
        val rhs = bound - negShift
        return pbOpRows(terms, op, rhs, guard)
    }

    private fun reifiedPseudoBooleanRows(payload: JsonObject, boolCount: Int): List<ReplayRow> {
        val aux = payload["reified"]?.jsonPrimitive?.int ?: return emptyList()
        if (aux !in 0 until boolCount) return emptyList()
        val literals = payload["literals"]?.jsonArray?.map { it.jsonPrimitive.int } ?: return emptyList()
        val coefficients = (payload["coefficients"] ?: payload["wideCoefficients"])?.jsonArray?.map(::bigInteger)
            ?: return emptyList()
        val op = payload.string("op") ?: return emptyList()
        val bound = (payload["bound"] ?: payload["wideBound"])?.let(::bigInteger) ?: return emptyList()
        if (literals.size != coefficients.size || literals.isEmpty()) return emptyList()
        val (terms, negShift) = booleanTerms(literals, coefficients, boolCount) ?: return emptyList()
        val rhs = bound - negShift
        val posGuard = aux shl 1
        val negGuard = posGuard or 1
        val held = pbOpRows(terms, op, rhs, posGuard)
        val failed = when (op) {
            "LE" -> pbOpRows(terms, "GE", rhs + ONE, negGuard)
            "GE" -> pbOpRows(terms, "LE", rhs - ONE, negGuard)
            else -> emptyList()
        }
        return held + failed
    }

    private fun cardinalityRows(payload: JsonObject, boolCount: Int): List<ReplayRow> {
        val literals = payload["literals"]?.jsonArray?.map { it.jsonPrimitive.int } ?: return emptyList()
        val min = payload["min"]?.jsonPrimitive?.int ?: return emptyList()
        val max = payload["max"]?.jsonPrimitive?.int ?: return emptyList()
        if (literals.isEmpty()) return emptyList()
        val (terms, negShift) = booleanTerms(literals, List(literals.size) { ONE }, boolCount) ?: return emptyList()
        val lower = if (min > 0) {
            ReplayRow.of(terms.map { (v, c) -> v to -c }, negShift - bigIntOf(min.toLong()), NO_GUARD)
        } else {
            null
        }
        val upper = if (max < literals.size) {
            ReplayRow.of(terms, bigIntOf(max.toLong()) - negShift, NO_GUARD)
        } else {
            null
        }
        return listOfNotNull(upper, lower)
    }

    private fun clauseRows(payload: JsonObject, boolCount: Int): List<ReplayRow> {
        val literals = payload["literals"]?.jsonArray?.map { it.jsonPrimitive.int } ?: return emptyList()
        if (literals.isEmpty()) return emptyList()
        val (terms, negShift) = booleanTerms(literals, List(literals.size) { ONE }, boolCount) ?: return emptyList()
        return listOfNotNull(ReplayRow.of(terms.map { (v, c) -> v to -c }, negShift - ONE, NO_GUARD))
    }

    private fun booleanTerms(
        literals: List<Int>,
        coefficients: List<BigInt>,
        boolCount: Int,
    ): Pair<List<Pair<Int, BigInt>>, BigInt>? {
        val terms = ArrayList<Pair<Int, BigInt>>(literals.size)
        var negShift = ZERO
        for (index in literals.indices) {
            val lit = literals[index]
            val boolVar = lit ushr 1
            if (boolVar !in 0 until boolCount) return null
            val weight = coefficients[index]
            if ((lit and 1) == 0) {
                terms += boolVar.inv() to weight
            } else {
                terms += boolVar.inv() to -weight
                negShift += weight
            }
        }
        return terms to negShift
    }

    private fun pbOpRows(terms: List<Pair<Int, BigInt>>, op: String, rhs: BigInt, guard: Int): List<ReplayRow> {
        val negated = terms.map { (v, c) -> v to -c }
        return when (op) {
            "LE" -> listOfNotNull(ReplayRow.of(terms, rhs, guard))
            "GE" -> listOfNotNull(ReplayRow.of(negated, -rhs, guard))
            "EQ" -> listOfNotNull(ReplayRow.of(terms, rhs, guard), ReplayRow.of(negated, -rhs, guard))
            else -> emptyList()
        }
    }
}

private class ReplayFailure(message: String) : Exception(message)

private fun fail(message: String): Nothing = throw ReplayFailure(message)

private fun bigInteger(element: JsonElement): BigInt = parseBigInt(element.jsonPrimitive.content)

private class TraceEvent(val kind: String, val data: List<BigInt>) {
    fun int(index: Int): Int = data[index].toString().toInt()
}

// Replays the rows one captured native session admitted.
private class SessionReplay(private val capture: JsonObject) {
    private val events = capture.obj("trace")?.get("events")?.jsonArray?.map { event ->
        TraceEvent(event.jsonObject.getValue("kind").jsonPrimitive.content,
            event.jsonObject.getValue("data").jsonArray.map(::bigInteger))
    }.orEmpty()
    private val preparedText = capture.string("prepared")
    private val prepared = preparedText?.let { ModelRows(Json.parseToJsonElement(it).jsonObject) }
    private val original = capture.string("original")?.let { ModelRows(Json.parseToJsonElement(it).jsonObject) }
    private val rederived = HashMap<Int, ReplayRow>()

    // Rederived rows whose premise closure holds no objective cutoff: a cutoff is valid only beside an incumbent the
    // capture does not carry, so a row resting on one is no replay from original premises.
    private val cutoffFree = HashSet<Int>()

    fun rows(): List<JsonObject> {
        val integrity = when {
            preparedText == null || prepared == null -> "capture has no prepared model"
            sha256(preparedText.encodeToByteArray()) != capture.string("preparedSha256") ->
                "prepared model differs from its digest"
            else -> null
        }
        val factorIds = HashMap<Int, Int>()
        val laterUses = HashSet<Int>()
        val admitted = ArrayList<Triple<Int, Int, Int>>()
        var windowStart = 0
        val windowIds = HashMap<Int, Int>()
        val outcomes = HashMap<Int, Pair<JsonObject?, String?>>()
        for ((index, event) in events.withIndex()) {
            when (event.kind) {
                "analysis.begin" -> {
                    windowStart = index
                    windowIds.clear()
                    windowIds.putAll(factorIds)
                }
                "integer.stored" -> {
                    val id = event.int(0)
                    val factor = event.int(1)
                    admitted += Triple(id, factor, index)
                    outcomes[id] = if (integrity != null) null to integrity else try {
                        replay(id, windowStart, index, windowIds) to null
                    } catch (failure: ReplayFailure) {
                        null to failure.message
                    }
                    factorIds[factor] = id
                }
                "store.remap" -> {
                    val moved = HashMap<Int, Int>()
                    for (slot in 0 until event.data.size / 3) {
                        val id = event.int(slot * 3)
                        val next = event.int(slot * 3 + 2)
                        if (next >= 0) moved[next] = id
                    }
                    factorIds.clear()
                    factorIds.putAll(moved)
                }
                "consumer.later" -> laterUses += event.int(0)
            }
        }
        return admitted.map { (id, factor, _) ->
            val (derivation, failure) = outcomes.getValue(id)
            val row = rederived[id]
            val models = listOfNotNull(prepared, original)
            // Novelty against the source needs its rows over the integer columns the prepared rows index.
            val noveltyGap = when {
                original == null -> "capture has no original model for the novelty check"
                original.columns != prepared?.columns -> "original and prepared models index different integer columns"
                row != null && models.any { model ->
                    model.opaque.any { it.contentEquals(row.variables) }
                } -> "a source or prepared row over the same variables cannot be stated"
                else -> null
            }
            val novel = row != null && noveltyGap == null && models.none { model ->
                model.rows.any { candidates -> candidates.any { it.impliesAlone(row) } }
            }
            val laterUse = id in laterUses
            val free = row != null && id in cutoffFree
            val reason = failure ?: noveltyGap ?: when {
                !novel -> "admitted row is a source or prepared row"
                !free -> "admitted row rests on an objective cutoff"
                !laterUse -> "admitted row has no later use"
                else -> null
            }
            buildJsonObject {
                put("session", capture["session"]?.jsonPrimitive?.int)
                put("worker", capture.string("worker"))
                put("id", id)
                put("factor", factor)
                put("rederived", derivation != null)
                put("laterUse", laterUse)
                put("novel", novel)
                put("cutoffFree", free)
                put("qualifies", reason == null)
                put("failure", reason)
                derivation?.let {
                    put("derivation", it)
                    put("rules", summary(it, "steps", "rule"))
                    put("premiseKinds", summary(it, "premises", "kind"))
                }
            }
        }
    }

    private fun summary(derivation: JsonObject, list: String, key: String): JsonArray =
        JsonArray(derivation.getValue(list).jsonArray.map { it.jsonObject.getValue(key) })

    // A single model row with the same terms, a compatible guard and no weaker bound implies the admitted row.
    private fun ReplayRow.impliesAlone(admitted: ReplayRow): Boolean =
        sameDirection(admitted) && (guard == NO_GUARD || guard == admitted.guard) && bound <= admitted.bound

    private fun recordedRow(index: Int): ReplayRow {
        val kind = events[index].kind
        val guard = events.getOrNull(index + 1)?.takeIf { it.kind == "$kind.guard" }
            ?: fail("$kind has no guard record")
        val terms = ArrayList<Pair<Int, BigInt>>()
        var cursor = index + 2
        while (cursor < events.size && events[cursor].kind.startsWith("$kind.")) {
            if (events[cursor].kind == "$kind.endpoint") terms += events[cursor].int(0) to events[cursor].data[1]
            cursor++
        }
        val variables = terms.map { it.first }
        if (variables != variables.sorted().distinct()) fail("$kind is unsorted")
        return ReplayRow(terms.map { it.first }.toIntArray(), terms.map { it.second }, events[index].data[0],
            guard.int(0))
    }

    private fun liveBox(index: Int): Map<Int, Pair<BigInt, BigInt>> {
        val kind = events[index].kind
        val box = HashMap<Int, Pair<BigInt, BigInt>>()
        var cursor = index + 1
        while (cursor < events.size && events[cursor].kind.startsWith("$kind.")) {
            if (events[cursor].kind == "$kind.endpoint") {
                box[events[cursor].int(0)] = events[cursor].data[2] to events[cursor].data[3]
            }
            cursor++
        }
        return box
    }

    private fun replay(id: Int, start: Int, stored: Int, factorIds: Map<Int, Int>): JsonObject {
        val model = checkNotNull(prepared)
        val window = (start until stored)
        fun first(kind: String) = window.firstOrNull { events[it].kind == kind }
        val seedEvent = first("analysis.seed") ?: fail("derivation has no seed")
        val seedRow = first("integer.seed-row") ?: fail("derivation has no seed row")
        val derived = first("integer.derived") ?: fail("derivation has no derived row")
        val cutoffs = window.filter { events[it].kind == "integer.cutoff-source" }.map { events[it].int(0) }.toSet()
        val premises = ArrayList<JsonObject>()
        var free = true
        fun premise(factor: Int, recorded: ReplayRow, label: String): ReplayRow {
            val (kind, row) = when {
                factor in 0 until model.factorCount -> "prepared" to model.rows[factor].firstOrNull { it == recorded }
                    .let { it ?: elementRow(factor, recorded, model) }
                factor in cutoffs -> "objective-cutoff" to cutoffRow(recorded)
                else -> "learned" to factorIds[factor]?.let { learned ->
                    rederived[learned]?.takeIf { it == recorded }
                }
            }
            row ?: fail("$label premise from factor $factor is not a $kind row")
            if (kind == "objective-cutoff" || (kind == "learned" && factorIds[factor] !in cutoffFree)) free = false
            premises += buildJsonObject {
                put("factor", factor)
                put("kind", kind)
                if (kind == "learned") put("id", factorIds[factor])
                put("row", row.json())
            }
            return row
        }
        var row = premise(events[seedEvent].int(0), recordedRow(seedRow), "seed")
        val steps = ArrayList<JsonObject>()
        var liveIndex: Int? = null
        for (index in seedRow until derived) {
            when (events[index].kind) {
                "integer.divide-box" -> liveIndex = index
                "integer.eliminate" -> {
                    val event = events[index]
                    val pivot = event.int(0)
                    val rounding = event.int(3)
                    val reasonIndex = (index + 1 until derived).firstOrNull { events[it].kind == "integer.pivot-row" }
                        ?: fail("step ${steps.size + 1} has no reason row")
                    val reason = premise(event.int(1), recordedRow(reasonIndex), "step ${steps.size + 1}")
                    val operand = when (rounding) {
                        0 -> reason
                        1 -> ReplayArithmetic.rounded(reason, reason.coefficient(pivot).abs(), model.box)
                            ?.takeIf { it !== reason }
                        2 -> ReplayArithmetic.divided(reason, pivot, model.box,
                            liveIndex?.let(::liveBox) ?: fail("step ${steps.size + 1} has no live box"))
                            ?.takeIf { it !== reason }
                        else -> null
                    } ?: fail("step ${steps.size + 1} rounding $rounding does not apply")
                    val combination = ReplayArithmetic.combine(row, operand, pivot)
                        ?: fail("step ${steps.size + 1} has no combination at variable $pivot")
                    row = ReplayArithmetic.rounded(combination, ONE, model.box) ?: combination
                    liveIndex = null
                    steps += buildJsonObject {
                        put("pivot", pivot)
                        put("rule", listOf("exact", "rounded-reason", "divided-reason")[rounding])
                        put("row", row.json())
                    }
                }
            }
        }
        if (steps.isEmpty()) fail("derivation eliminated no endpoint")
        if (row != recordedRow(derived)) fail("rederived row differs from the derived row")
        val admittedIndex = (stored + 1 until events.size).firstOrNull { events[it].kind == "integer.stored-row" }
            ?.takeIf { it == stored + 1 } ?: fail("capture has no admitted row")
        if (row != recordedRow(admittedIndex)) fail("rederived row differs from the admitted row")
        rederived[id] = row
        if (free) cutoffFree += id
        return buildJsonObject {
            put("row", row.json())
            put("cutoffFree", free)
            put("premises", JsonArray(premises))
            put("steps", JsonArray(steps))
        }
    }

    // A selected variable-array Element supplies `result - cell = 0` under the index-equality atom. Its serialized
    // payload names `index`, `result` and `vars`, with `indexOffset` defaulting to 1.
    private fun elementRow(factor: Int, recorded: ReplayRow, model: ModelRows): ReplayRow? {
        val element = model.element(factor) ?: return null
        val literal = (0 until events.size).firstOrNull {
            events[it].kind.endsWith(".guard-literal") && events[it].int(0) == recorded.guard
        }?.let { events[it] } ?: return null
        if (element.flag("real")) return null
        val index = element["index"]?.jsonPrimitive?.int ?: return null
        val result = element["result"]?.jsonPrimitive?.int ?: return null
        val offset = element["indexOffset"]?.jsonPrimitive?.int ?: 1
        val cells = element["vars"]?.jsonArray?.map { it.jsonPrimitive.long } ?: return null
        // Atom payload: literal, level, integer variable, kind ordinal (EQ is 2) and threshold.
        if (literal.int(2) != index || literal.int(3) != 2 || recorded.guard and 1 != 0) return null
        val cell = cells.getOrNull((literal.data[4].toString().toLong() - offset).toInt())?.toInt() ?: return null
        return listOfNotNull(
            ReplayRow.of(listOf(result to ONE, cell to -ONE), ZERO, recorded.guard),
            ReplayRow.of(listOf(result to -ONE, cell to ONE), ZERO, recorded.guard),
        ).firstOrNull { it == recorded }
    }

    // The objective cutoff is the prepared objective over Boolean and integer terms at the incumbent bound.
    private fun cutoffRow(recorded: ReplayRow): ReplayRow? {
        val objective = capture.obj("preparedObjective") ?: return null
        if (objective["realTerms"]?.jsonPrimitive?.int != 0) return null
        val boolTerms = objective["boolWeights"]?.jsonArray?.map(::bigInteger)?.withIndex()
            ?.map { (variable, c) -> variable.inv() to c }.orEmpty()
        val intTerms = objective["intCoefficients"]?.jsonArray?.map(::bigInteger)?.withIndex()
            ?.map { (variable, c) -> variable to c }.orEmpty()
        val direction = ReplayRow.of(boolTerms + intTerms, ZERO, NO_GUARD) ?: return null
        return recorded.takeIf { it.guard == NO_GUARD && it.sameDirection(direction) }
    }
}
