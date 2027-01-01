package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.SparseLongRow
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
enum class CutSourceKind { INTEGER, BOOLEAN, REAL, TERM, AUXILIARY }

@InternalKlauseApi
data class CutSource(val kind: CutSourceKind, val id: Int) {
    init {
        require(id >= 0)
    }
}

@InternalKlauseApi
class CutExpression private constructor(
    private val coefficients: Map<CutSource, BigFraction>,
    val constant: BigFraction,
    @Suppress("UNUSED_PARAMETER") prefiltered: Boolean,
) {
    constructor(terms: Map<CutSource, BigFraction>, constant: BigFraction = BigFraction.ZERO) :
        this(terms.filterValues { !it.isZero }.toMap(), constant, prefiltered = true)

    private val hash = 31 * coefficients.hashCode() + constant.hashCode()
    val storageUnits: Long get() = coefficients.size.toLong() * 3L + 1L
    val terms: Map<CutSource, BigFraction> get() = coefficients.toMap()

    override fun equals(other: Any?): Boolean =
        other is CutExpression && hash == other.hash && coefficients == other.coefficients && constant == other.constant

    override fun hashCode(): Int = hash

    fun value(assignment: (CutSource) -> BigFraction): BigFraction =
        coefficients.entries.fold(constant) { value, (source, coefficient) -> value + coefficient * assignment(source) }

    fun remapSources(mapping: Map<CutSource, CutSource>): CutExpression {
        if (coefficients.keys.none { mapping[it]?.let { next -> next != it } == true }) return this
        val remapped = LinkedHashMap<CutSource, BigFraction>()
        for ((source, coefficient) in coefficients) {
            val next = mapping[source] ?: source
            remapped[next] = (remapped[next] ?: BigFraction.ZERO) + coefficient
        }
        return CutExpression(remapped, constant)
    }

    @InternalKlauseApi
    companion object {
        fun singleton(
            source: CutSource,
            coefficient: BigFraction,
            constant: BigFraction = BigFraction.ZERO,
        ): CutExpression = CutExpression(
            if (coefficient.isZero) emptyMap() else mapOf(source to coefficient),
            constant,
            prefiltered = true,
        )
    }
}

@InternalKlauseApi
sealed interface CutPremise {
    @InternalKlauseApi
    data class Bound(
        val expression: CutExpression,
        val upper: Boolean,
        val value: BigFraction,
        val strict: Boolean = false,
    ) : CutPremise {
        // Whether the expression staying on this side of `endpoint` implies this bound.
        fun followsFrom(endpoint: BigFraction, strict: Boolean = false): Boolean =
            (if (upper) endpoint < value else endpoint > value) || (endpoint == value && (strict || !this.strict))

        fun followsFrom(other: Bound): Boolean = other.expression == expression && other.upper == upper &&
            followsFrom(other.value, other.strict)
    }

    @InternalKlauseApi
    data class Integral(val expression: CutExpression) : CutPremise

    @InternalKlauseApi
    data class Excluded(val source: CutSource, val value: BigFraction) : CutPremise

    @InternalKlauseApi
    data class Fixed(val source: CutSource, val value: BigFraction) : CutPremise {
        fun side(upper: Boolean): Bound = Bound(CutExpression(mapOf(source to BigFraction.ONE)), upper, value)
    }

    @InternalKlauseApi
    data class ObjectiveCutoff(val expression: CutExpression, val upper: BigFraction) : CutPremise

    @InternalKlauseApi
    data class Literal(val literal: Int) : CutPremise

    @InternalKlauseApi
    class SchedulingResource(val factor: Int, tasks: IntArray) : CutPremise {
        private val taskIds = tasks.copyOf()
        val taskCount: Int get() = taskIds.size

        fun selectsTasksIn(arity: Int): Boolean = taskCount >= 2 && taskIds.indices.all {
            taskIds[it] in 0 until arity && (it == 0 || taskIds[it - 1] < taskIds[it])
        }

        override fun equals(other: Any?): Boolean = other is SchedulingResource && factor == other.factor &&
            taskIds.contentEquals(other.taskIds)

        override fun hashCode(): Int = 31 * factor + taskIds.contentHashCode()
    }

    @InternalKlauseApi
    data class Row(val expression: CutExpression, val relation: Relation, val rhs: BigFraction) : CutPremise
}

@InternalKlauseApi
fun CutPremise.remapSources(mapping: Map<CutSource, CutSource>): CutPremise = when (this) {
    is CutPremise.Bound -> copy(expression = expression.remapSources(mapping))
    is CutPremise.Integral -> copy(expression = expression.remapSources(mapping))
    is CutPremise.Excluded -> copy(source = mapping[source] ?: source)
    is CutPremise.Fixed -> copy(source = mapping[source] ?: source)
    is CutPremise.ObjectiveCutoff -> copy(expression = expression.remapSources(mapping))
    is CutPremise.Literal -> this
    is CutPremise.SchedulingResource -> this
    is CutPremise.Row -> copy(expression = expression.remapSources(mapping))
}

@InternalKlauseApi
fun ExactLpPremises.toCutPremises(): List<CutPremise> = boundEntries().map {
    CutPremise.Bound(
        CutExpression.singleton(CutSource(CutSourceKind.INTEGER, it.variable), BigFraction.ONE),
        it.upper, it.threshold.value,
    )
} + literalEntries().map(CutPremise::Literal)

@InternalKlauseApi
data class CutProofFact(val premise: CutPremise, val global: Boolean)

@InternalKlauseApi
data class CutWeightedRow(val row: CutPremise.Row, val multiplier: Long)

@InternalKlauseApi
class CutRoundingRule(val divisor: Long, val mir: Boolean, val reduction: Long, rows: List<CutWeightedRow>) {
    private val snapshot = rows.toList()
    val storageUnits: Long = 3L + snapshot.sumOf { it.row.storageUnits() + 1L }
    val rows: List<CutWeightedRow> get() = snapshot.toList()
}

@InternalKlauseApi
class CutAuxiliaryDefinition(
    role: List<Long>,
    required: List<Long>,
    val presentUpper: Long,
    val integralExtension: Boolean,
) {
    private val roleSnapshot = role.toList()
    private val requiredSnapshot = required.toList()
    private val hash = listOf(roleSnapshot, requiredSnapshot, presentUpper, integralExtension).hashCode()
    val storageUnits: Long get() = roleSnapshot.size.toLong() + requiredSnapshot.size + 2L
    val role: List<Long> get() = roleSnapshot.toList()
    val required: List<Long> get() = requiredSnapshot.toList()

    override fun equals(other: Any?): Boolean = other is CutAuxiliaryDefinition &&
        roleSnapshot == other.roleSnapshot && requiredSnapshot == other.requiredSnapshot &&
        presentUpper == other.presentUpper && integralExtension == other.integralExtension
    override fun hashCode(): Int = hash
}

@InternalKlauseApi
class CutProvenance(
    val model: Any,
    val epoch: Long,
    facts: List<CutProofFact>,
    assumptions: Set<String> = emptySet(),
    rules: List<CutRoundingRule> = emptyList(),
    val conclusion: CutPremise.Row? = null,
    auxiliaryDefinitions: Map<CutSource, CutAuxiliaryDefinition> = emptyMap(),
    val family: CutFamily = CutFamily.UNSPECIFIED,
) {
    private val factSnapshot = facts.distinct().toList()
    private val assumptionSnapshot = assumptions.toSet()
    private val ruleSnapshot = rules.toList()
    private val auxiliarySnapshot = auxiliaryDefinitions.toMap()
    val storageUnits: Long = factSnapshot.sumOf { it.premise.storageUnits() + 1L } +
        assumptionSnapshot.sumOf { it.length.toLong() } + ruleSnapshot.sumOf { it.storageUnits } +
        auxiliarySnapshot.values.sumOf { it.storageUnits + 2L } + (conclusion?.storageUnits() ?: 0L) + 4L
    val facts: List<CutProofFact> get() = factSnapshot.toList()
    val assumptions: Set<String> get() = assumptionSnapshot.toSet()
    val rules: List<CutRoundingRule> get() = ruleSnapshot.toList()
    val auxiliaryDefinitions: Map<CutSource, CutAuxiliaryDefinition> get() = auxiliarySnapshot.toMap()
    val global: Boolean get() = assumptionSnapshot.isEmpty() && factSnapshot.all { it.global }

    fun remapSources(mapping: Map<CutSource, CutSource>): CutProvenance {
        if (mapping.all { (previous, next) -> previous == next }) return this
        val definitions = LinkedHashMap<CutSource, CutAuxiliaryDefinition>()
        for ((source, definition) in auxiliarySnapshot) {
            val next = mapping[source] ?: source
            require(definitions[next]?.let { it == definition } != false) { "incompatible auxiliary definitions" }
            definitions[next] = definition
        }
        return CutProvenance(
            model, epoch,
            factSnapshot.map { it.copy(premise = it.premise.remapSources(mapping)) },
            assumptionSnapshot,
            ruleSnapshot.map { rule ->
                CutRoundingRule(rule.divisor, rule.mir, rule.reduction, rule.rows.map {
                    it.copy(row = it.row.copy(expression = it.row.expression.remapSources(mapping)))
                })
            },
            conclusion?.let { it.copy(expression = it.expression.remapSources(mapping)) },
            definitions,
            family,
        )
    }

    fun withFamily(value: CutFamily): CutProvenance =
        CutProvenance(model, epoch, facts, assumptions, rules, conclusion, auxiliaryDefinitions, value)
}

private fun CutPremise.storageUnits(): Long = when (this) {
    is CutPremise.Bound -> expression.storageUnits + 3L
    is CutPremise.Integral -> expression.storageUnits + 1L
    is CutPremise.Row -> expression.storageUnits + 3L
    is CutPremise.ObjectiveCutoff -> expression.storageUnits + 2L
    is CutPremise.Fixed, is CutPremise.Excluded -> 3L
    is CutPremise.Literal -> 1L
    is CutPremise.SchedulingResource -> 1L + taskCount
}

@InternalKlauseApi
data class CutColumnPremise(val column: Int, val lower: Long, val integral: Boolean)

@InternalKlauseApi
class CutInputRow private constructor(
    val index: Int,
    val global: Boolean,
    val multiplier: Long,
    val rhs: BigFraction,
    val relation: Relation,
    val terms: SparseLongRow,
    private val premiseSnapshot: LpRowPremises?,
    val exactPremises: ExactLpPremises?,
) {
    constructor(
        index: Int,
        global: Boolean,
        multiplier: Long,
        rhs: BigFraction,
        relation: Relation,
        columns: IntArray,
        coefficients: LongArray,
        premises: LpRowPremises?,
        exactPremises: ExactLpPremises? = null,
    ) : this(
        SparseLongRow.snapshot(columns, coefficients), index, global, multiplier, rhs, relation, premises,
        exactPremises,
    )

    constructor(
        terms: SparseLongRow,
        index: Int,
        global: Boolean,
        multiplier: Long,
        rhs: BigFraction,
        relation: Relation,
        premises: LpRowPremises?,
        exactPremises: ExactLpPremises? = null,
    ) : this(index, global, multiplier, rhs, relation, terms, premises?.snapshot(), exactPremises)

    val premises: LpRowPremises? get() = premiseSnapshot?.snapshot()

    fun remap(index: Int, column: (Int) -> Int): CutInputRow = CutInputRow(
        index, global, multiplier, rhs, relation, terms.remappedTerms(column), premiseSnapshot, exactPremises,
    )
}

@InternalKlauseApi
class TableauCutProvenance(
    val model: LpModel,
    columns: List<CutColumnPremise>,
    rows: List<CutInputRow>,
    val divisor: Long,
    val mir: Boolean,
    val reduction: Long = 1,
) {
    private val columnSnapshot = columns.toList()
    private val rowSnapshot = rows.toList()
    val columns: List<CutColumnPremise> get() = columnSnapshot.toList()
    val rows: List<CutInputRow> get() = rowSnapshot.toList()
    fun reduced(divisor: Long): TableauCutProvenance = TableauCutProvenance(
        model,
        columnSnapshot,
        rowSnapshot,
        this.divisor,
        mir,
        divisor,
    )
}
