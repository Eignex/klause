package com.eignex.klause.lp.cut

import com.eignex.klause.lp.commonRowDenominator
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutInterval
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProofFact
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutRoundingRule
import com.eignex.klause.lp.engine.CutRowKey
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.CutVector
import com.eignex.klause.lp.engine.CutWeightedRow
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.exactRhs
import com.eignex.klause.lp.engine.exactShift
import com.eignex.klause.lp.engine.remapSources
import com.eignex.klause.lp.relaxation.CutColumnBinding
import com.eignex.klause.lp.relaxation.CutColumnLayout
import com.eignex.klause.lp.relaxation.CutSourceMap
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.layoutFor
import com.eignex.klause.lp.rowDivisor
import com.eignex.klause.lp.scaledRowCoefficient
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.sortedNonzeroRowColumns
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.toLongExact

internal enum class CutMappingDecline {
    MISSING_SOURCE,
    MISSING_PROVENANCE,
    MODEL_SCOPE,
    INACTIVE_GUARD,
    ARITHMETIC_LIMIT,
    LONG_RANGE,
}

internal sealed interface CutMapping<out T> {
    data class Mapped<T>(val value: T) : CutMapping<T>
    data class Declined(val reason: CutMappingDecline) : CutMapping<Nothing>
}

internal fun <T> CutMapping<T>.orNull(): T? = (this as? CutMapping.Mapped)?.value

internal fun CutProvenance.retainReferencedDefinitions(additional: CutExpression? = null): CutProvenance? {
    val referenced = HashSet<CutSource>()
    fun expression(value: CutExpression) {
        referenced.addAll(value.terms.keys.filter { it.kind == CutSourceKind.AUXILIARY })
    }
    additional?.let(::expression)
    conclusion?.let { expression(it.expression) }
    for (fact in facts) {
        when (val premise = fact.premise) {
            is CutPremise.Bound -> expression(premise.expression)
            is CutPremise.Row -> expression(premise.expression)
            is CutPremise.Integral -> expression(premise.expression)
            is CutPremise.ObjectiveCutoff -> expression(premise.expression)
            is CutPremise.Fixed -> if (premise.source.kind == CutSourceKind.AUXILIARY) referenced.add(premise.source)
            is CutPremise.Literal, is CutPremise.Excluded, is CutPremise.SchedulingResource -> Unit
        }
    }
    for (rule in rules) for (row in rule.rows) expression(row.row.expression)
    val definitions = auxiliaryDefinitions
    if (referenced.any { it !in definitions }) return null
    if (definitions.keys == referenced) return this
    return CutProvenance(
        model,
        epoch,
        facts,
        assumptions,
        rules,
        conclusion,
        definitions.filterKeys { it in referenced },
        family,
    )
}

internal class CutMappingLimits(val terms: Int = 4096, val bits: Int = 4096) {
    init {
        require(terms > 0 && bits > 0)
    }
    fun accepts(value: BigFraction): Boolean =
        value.num.magnitudeBitLength() <= bits && value.den.magnitudeBitLength() <= bits

    fun accepts(proof: CutProvenance): Boolean {
        var remaining = terms
        val definitions = proof.auxiliaryDefinitions
        fun expression(value: CutExpression): Boolean {
            val coefficients = value.terms
            remaining -= coefficients.size + 1
            return remaining >= 0 && accepts(value.constant) && coefficients.values.all { accepts(it) } &&
                coefficients.keys.all { it.kind != CutSourceKind.AUXILIARY || it in definitions }
        }
        for ((source, definition) in definitions) {
            remaining -= definition.role.size + definition.required.size + 1
            if (remaining < 0 || source.kind != CutSourceKind.AUXILIARY || definition.role.isEmpty() ||
                definition.required.size % 2 != 0 || definition.presentUpper < 0L ||
                definition.required.indices.step(
                    2,
                ).any { definition.required[it] !in 0L..Int.MAX_VALUE.toLong() }
            ) {
                return false
            }
        }
        proof.conclusion?.let { if (!expression(it.expression) || !accepts(it.rhs)) return false }
        for (fact in proof.facts) {
            if (--remaining < 0) return false
            val valid = when (val premise = fact.premise) {
                is CutPremise.Bound -> expression(premise.expression) && accepts(premise.value)

                is CutPremise.Integral -> expression(premise.expression)

                is CutPremise.Fixed -> accepts(premise.value) &&
                    (premise.source.kind != CutSourceKind.AUXILIARY || premise.source in definitions)

                is CutPremise.Excluded -> premise.source.kind == CutSourceKind.INTEGER && accepts(premise.value)

                is CutPremise.Literal -> true

                is CutPremise.SchedulingResource -> {
                    remaining -= premise.taskCount
                    remaining >= 0
                }

                is CutPremise.Row -> expression(premise.expression) && accepts(premise.rhs)

                is CutPremise.ObjectiveCutoff -> expression(premise.expression) && accepts(premise.upper)
            }
            if (!valid) return false
        }
        for (rule in proof.rules) {
            if (--remaining < 0) return false
            for (row in rule.rows) {
                if (!expression(row.row.expression) || !accepts(row.row.rhs)) return false
            }
        }
        return true
    }
}

internal sealed interface SourceCutPreparation {
    val storageUnits: Long
    val projection: Boolean get() = false
    val supportsProjection: Boolean get() = false

    companion object {
        const val STORAGE_UNITS = 16L
    }
}

private open class PreparedSourceCutInput(val source: SourceCut, val terms: Int, val bits: Int) : SourceCutPreparation {
    override val storageUnits: Long get() = SourceCutPreparation.STORAGE_UNITS
    override val supportsProjection: Boolean = source.provenance.auxiliaryDefinitions.isEmpty() &&
        source.projectedPreparationUnits <= source.preparationExtent
}

private class PreparedSourceCutProjection(
    val input: PreparedSourceCutInput,
    val layout: CutColumnLayout,
    cut: Cut,
) : PreparedSourceCutInput(input.source, input.terms, input.bits) {
    private val cutTerms = cut.terms
    private val bound = cut.rhs
    override val projection: Boolean get() = true
    override val storageUnits: Long get() = source.projectedPreparationUnits

    fun cut(proof: CutProvenance): Cut = Cut(cutTerms, source.relation, bound,
        global = proof.global, provenance = proof, family = source.family)
}

internal fun SourceCutPreparation.withoutProjection(): SourceCutPreparation =
    (this as? PreparedSourceCutProjection)?.input ?: this

internal class SourceCutScope(
    private val model: Any,
    private val guards: Set<CutProofFact>,
    private val assumptions: Set<String>,
    private val definitions: Map<CutSource, CutAuxiliaryDefinition>,
) {
    private val hash = (((model.hashCode() * 31 + guards.hashCode()) * 31) + assumptions.hashCode()) * 31 +
        definitions.hashCode()

    override fun hashCode(): Int = hash

    override fun equals(other: Any?): Boolean = this === other || (other is SourceCutScope &&
        model === other.model && guards == other.guards && assumptions == other.assumptions &&
        definitions == other.definitions)
}

internal data class SourceCutKey(val scope: SourceCutScope, val row: CutRowKey<CutSource>)

internal class SourceCut(
    val expression: CutExpression,
    val relation: Relation,
    val rhs: BigFraction,
    val provenance: CutProvenance,
    val family: CutFamily = provenance.family,
) {
    internal val preparationExtent: Long get() = provenance.storageUnits + expression.storageUnits + 1L
    internal val projectedPreparationUnits: Long
        get() = SourceCutPreparation.STORAGE_UNITS + expression.storageUnits + 8L

    private val rowKey: CutRowKey<CutSource> by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val ordered = expression.terms.entries.sortedWith(compareBy({ it.key.kind }, { it.key.id }))
            .map { it.key to it.value }
        CutRowKey(CutVector(ordered), CutInterval.of(relation, rhs - expression.constant))
    }

    private val scope by lazy(LazyThreadSafetyMode.PUBLICATION) {
        // A layout may bind two source IDs with the same auxiliary definition to distinct columns.
        SourceCutScope(provenance.model, provenance.facts.filter { it.requiresActiveCheck() }.toSet(),
            provenance.assumptions, provenance.auxiliaryDefinitions)
    }

    val key by lazy(LazyThreadSafetyMode.PUBLICATION) { SourceCutKey(scope, rowKey) }
    val intervalKey by lazy(LazyThreadSafetyMode.PUBLICATION) { SourceCutKey(scope, rowKey.normalized()) }

    fun toCut(
        map: CutSourceMap,
        limits: CutMappingLimits = CutMappingLimits(),
        preparation: SourceCutPreparation? = null,
        onPrepared: ((SourceCutPreparation) -> Unit)? = null,
        columnBinding: CutColumnBinding? = null,
    ): CutMapping<Cut> {
        val prepared = (preparation as? PreparedSourceCutInput)?.takeIf {
            it.source === this && it.terms == limits.terms && it.bits == limits.bits
        }
        val original = if (prepared != null) provenance else provenance.retainReferencedDefinitions(expression)
            ?: return CutMapping.Declined(CutMappingDecline.MISSING_SOURCE)
        if (original.model !== map.model || !map.assumptions.containsAll(original.assumptions)) {
            return CutMapping.Declined(CutMappingDecline.MODEL_SCOPE)
        }
        if (prepared == null && (expression.terms.size > limits.terms || !limits.accepts(original) ||
                !limits.accepts(rhs) || !limits.accepts(expression.constant) ||
                expression.terms.values.any { !limits.accepts(it) })
        ) {
            return CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT)
        }
        if (prepared is PreparedSourceCutProjection && columnBinding?.layoutFor(map) === prepared.layout) {
            if (original.facts.any { it.requiresActiveCheck() && !map.isActive(it.premise) }) {
                return CutMapping.Declined(CutMappingDecline.INACTIVE_GUARD)
            }
            return CutMapping.Mapped(prepared.cut(original))
        }
        val mapping = LinkedHashMap<CutSource, CutSource>()
        for ((source, definition) in original.auxiliaryDefinitions) {
            mapping[source] = map.auxiliarySource(source, definition)
                ?: return CutMapping.Declined(CutMappingDecline.MISSING_SOURCE)
        }
        val provenance = original.remapSources(mapping)
        val expression = this.expression.remapSources(mapping)
        if (provenance.facts.any { it.requiresActiveCheck() && !map.isActive(it.premise) }) {
            return CutMapping.Declined(CutMappingDecline.INACTIVE_GUARD)
        }
        val coefficients = LinkedHashMap<Int, BigFraction>()
        var bound = rhs - expression.constant
        val facts = provenance.facts.toMutableList()
        val structuralScheduling = family == CutFamily.SCHEDULING_COMPLETION
        val columns = if (structuralScheduling) emptyList() else map.columns
        for ((source, coefficient) in expression.terms) {
            val col = if (structuralScheduling) {
                map.columnIndex(source)
            } else {
                columns.indexOfFirst { it?.source == source }
            }
            if (col >= 0) {
                val definition = checkNotNull(map.column(col))
                if (!limits.accepts(definition.scale) || !limits.accepts(definition.offset)) {
                    return CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT)
                }
                val scaled = coefficient * definition.scale.reciprocal()
                coefficients[col] = (coefficients[col] ?: BigFraction.ZERO) + scaled
                bound += scaled * definition.offset
            } else {
                val fixed = map.fixed[source] ?: return CutMapping.Declined(CutMappingDecline.MISSING_SOURCE)
                if (!limits.accepts(fixed)) return CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT)
                val premise = CutPremise.Fixed(source, fixed)
                if (!map.isActive(premise)) return CutMapping.Declined(CutMappingDecline.INACTIVE_GUARD)
                facts.add(CutProofFact(premise, map.isGlobal(premise)))
                bound -= coefficient * fixed
            }
            if (coefficients.size > limits.terms || !limits.accepts(bound) ||
                coefficients.values.any { !limits.accepts(it) }
            ) {
                return CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT)
            }
        }
        val rowColumns = sortedNonzeroRowColumns(coefficients, BigFraction::isZero)
        val all = List(rowColumns.size + 1) { index ->
            if (index < rowColumns.size) coefficients.getValue(rowColumns[index]) else bound
        }
        val scale = commonRowDenominator(all, accept = { it.magnitudeBitLength() <= limits.bits })
            ?: return CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT)
        val scaledIntegers = all.map { it.scaledRowCoefficient(scale) }
        val min = bigIntOf(Long.MIN_VALUE)
        val max = bigIntOf(Long.MAX_VALUE)
        fun representable(value: BigInt): Boolean =
            value >= min && value <= max && (relation != Relation.GE || value != min)
        // Absolute slack drives pool aging, so retain representable input scaling.
        val integers = if (scaledIntegers.all { representable(it) }) {
            scaledIntegers
        } else {
            val divisor = rowDivisor(scaledIntegers, coefficient = { it })
            if (divisor.isZero()) scaledIntegers else scaledIntegers.map { it / divisor }
        }
        if (integers.any { !representable(it) }) {
            return CutMapping.Declined(CutMappingDecline.LONG_RANGE)
        }
        val conclusion = CutPremise.Row(expression, relation, rhs)
        val proof = if (provenance.conclusion == conclusion && facts == provenance.facts) provenance else CutProvenance(
            map.model,
            provenance.epoch,
            facts,
            provenance.assumptions,
            provenance.rules,
            conclusion,
            provenance.auxiliaryDefinitions,
            family,
        )
        if (proof !== original && !limits.accepts(proof)) return CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT)
        val terms = SparseLongRow.takeSorted(rowColumns, LongArray(rowColumns.size) { integers[it].toLongExact() })
        val result = CutMapping.Mapped(
            Cut(
                terms,
                relation,
                integers.last().toLongExact(),
                global = proof.global,
                provenance = proof,
                family = family,
            ),
        )
        if (onPrepared != null && original === this.provenance) {
            val layout = columnBinding?.layoutFor(map)
            val next = if (layout != null && proof === this.provenance &&
                this.provenance.auxiliaryDefinitions.isEmpty() && projectedPreparationUnits <= preparationExtent
            ) {
                val input = (prepared as? PreparedSourceCutProjection)?.input ?: prepared
                    ?: PreparedSourceCutInput(this, limits.terms, limits.bits)
                PreparedSourceCutProjection(input, layout, result.value)
            } else if (prepared == null) PreparedSourceCutInput(this, limits.terms, limits.bits) else null
            if (next != null) onPrepared(next)
        }
        return result
    }

    companion object {
        fun fromCut(
            cut: Cut,
            relaxation: LpRelaxation,
            limits: CutMappingLimits = CutMappingLimits(),
        ): CutMapping<SourceCut> {
            val map = relaxation.sourceMap ?: return CutMapping.Declined(CutMappingDecline.MISSING_SOURCE)
            return try {
                SourceCutMapper(relaxation.model, map, limits).map(cut)
            } catch (decline: CutMappingFailure) {
                CutMapping.Declined(decline.reason)
            }
        }
    }
}

private fun CutProofFact.requiresActiveCheck(): Boolean = !global || premise is CutPremise.SchedulingResource

private class CutMappingFailure(val reason: CutMappingDecline) : RuntimeException()

private class SourceCutMapper(
    private val model: LpModel,
    private val sources: CutSourceMap,
    private val limits: CutMappingLimits,
) {
    private var remaining = limits.terms
    private fun charge(amount: Int = 1) {
        remaining -= amount
        if (remaining < 0) decline(CutMappingDecline.ARITHMETIC_LIMIT)
    }
    private fun decline(reason: CutMappingDecline): Nothing = throw CutMappingFailure(reason)
    private fun checked(value: BigFraction): BigFraction {
        if (!limits.accepts(value)) decline(CutMappingDecline.ARITHMETIC_LIMIT)
        return value
    }

    private fun expression(
        columns: List<Int>,
        coefficients: List<BigFraction>,
        constant: BigFraction = BigFraction.ZERO,
    ): CutExpression = expression(columns.size, { columns[it] }, { coefficients[it] }, constant)

    private inline fun expression(
        size: Int,
        columnAt: (Int) -> Int,
        coefficientAt: (Int) -> BigFraction,
        constant: BigFraction = BigFraction.ZERO,
    ): CutExpression {
        charge(size)
        val terms = LinkedHashMap<CutSource, BigFraction>()
        var offset = checked(constant)
        for (k in 0 until size) {
            val coefficient = checked(coefficientAt(k))
            if (coefficient.isZero) continue
            val definition = sources.column(columnAt(k)) ?: decline(CutMappingDecline.MISSING_SOURCE)
            terms[definition.source] = checked(
                (terms[definition.source] ?: BigFraction.ZERO) + coefficient * checked(definition.scale),
            )
            offset = checked(offset + coefficient * checked(definition.offset))
        }
        return CutExpression(terms, offset)
    }

    private fun entries(column: Int): List<Pair<Int, BigFraction>> {
        charge()
        model.exactState?.model?.let {
            val entries = it.entries(column)
            charge(entries.size)
            return entries.map { e -> e.row to checked(e.number.value) }
        }
        val view = model.doubleView
        if (view != null) {
            charge(view.colPtr[column + 1] - view.colPtr[column])
            return (view.colPtr[column] until view.colPtr[column + 1]).map {
                view.rowIdx[it] to (
                    BigFraction.ofDouble(
                        view.colVal[it],
                    ) ?: decline(CutMappingDecline.ARITHMETIC_LIMIT)
                    )
            }
        }
        charge(model.csc.colPtr[column + 1] - model.csc.colPtr[column])
        return (model.csc.colPtr[column] until model.csc.colPtr[column + 1]).map {
            model.csc.rowIdx[it] to BigFraction.ofLong(model.csc.colVal[it])
        }
    }

    fun map(cut: Cut): CutMapping<SourceCut> {
        val structuralScheduling = cut.family == CutFamily.SCHEDULING_COMPLETION && cut.tableau == null &&
            (0 until cut.terms.size).all { cut.terms.columnAt(it) in 0 until model.n }
        if (cut.terms.size > limits.terms || (model.n > limits.terms && !structuralScheduling)) {
            decline(CutMappingDecline.ARITHMETIC_LIMIT)
        }
        val columns = LinkedHashMap<Int, BigFraction>()
        var constant = BigFraction.ZERO
        for (k in 0 until cut.terms.size) {
            val col = cut.terms.columnAt(k)
            val coefficient = BigFraction.ofLong(cut.terms.coefficientAt(k))
            if (col in 0 until model.n) {
                columns[col] = checked((columns[col] ?: BigFraction.ZERO) + coefficient)
            } else if (col in model.n until model.numVars) {
                val row = col - model.n
                constant = checked(constant + coefficient * checked(model.exactRhs(row)))
                for (j in 0 until model.n) {
                    for ((r, value) in entries(j)) {
                        if (r != row) continue
                        columns[j] = checked((columns[j] ?: BigFraction.ZERO) - coefficient * value)
                        constant = checked(constant + coefficient * value * checked(model.exactShift(j)))
                    }
                }
            } else {
                decline(CutMappingDecline.MISSING_SOURCE)
            }
        }
        val inequality = expression(columns.keys.toList(), columns.values.toList(), constant)
        val facts = ArrayList<CutProofFact>()
        val rules = ArrayList<CutRoundingRule>()
        val auxiliary = sources.auxiliaryDefinitions.toMutableMap()
        fun inheritDefinitions(definitions: Map<CutSource, CutAuxiliaryDefinition>) {
            for ((source, definition) in definitions) {
                if (auxiliary[source]?.let { it != definition } == true) decline(CutMappingDecline.MODEL_SCOPE)
                auxiliary[source] = definition
            }
        }
        val inherited = cut.provenance
        val tableau = cut.tableau
        if (inherited != null) {
            if (inherited.model !== sources.model) decline(CutMappingDecline.MODEL_SCOPE)
            if (!cut.global && inherited.global) decline(CutMappingDecline.MISSING_PROVENANCE)
            facts.addAll(inherited.facts)
            rules.addAll(inherited.rules)
            inheritDefinitions(inherited.auxiliaryDefinitions)
        } else if (tableau != null) {
            if (tableau.model !== model) decline(CutMappingDecline.MODEL_SCOPE)
            for (column in tableau.columns) {
                val expr = expression(listOf(column.column), listOf(BigFraction.ONE))
                val bound = CutPremise.Bound(expr, false, BigFraction.ofLong(column.lower))
                facts.add(CutProofFact(bound, sources.isGlobal(bound)))
                if (column.integral) {
                    val integral = CutPremise.Integral(expr)
                    if (!sources.isGlobal(
                            integral,
                        ) && !sources.isActive(integral)
                    ) {
                        decline(CutMappingDecline.MISSING_PROVENANCE)
                    }
                    facts.add(CutProofFact(integral, sources.isGlobal(integral)))
                }
            }
            val weightedRows = ArrayList<CutWeightedRow>()
            if (tableau.rows.size > limits.terms) decline(CutMappingDecline.ARITHMETIC_LIMIT)
            for (row in tableau.rows) {
                val terms = row.terms
                val rowExpression = expression(
                    terms.size, terms::columnAt, { BigFraction.ofLong(terms.coefficientAt(it)) },
                )
                val rowFact = CutPremise.Row(rowExpression, row.relation, row.rhs)
                val parent = sources.parent(row.index)
                if (parent != null) {
                    if (!row.global && parent.global) decline(CutMappingDecline.MISSING_PROVENANCE)
                    if (parent.model !== sources.model || !sources.assumptions.containsAll(
                            parent.assumptions,
                        )
                    ) {
                        decline(CutMappingDecline.MODEL_SCOPE)
                    }
                    if (facts.size + parent.facts.size > limits.terms) decline(CutMappingDecline.ARITHMETIC_LIMIT)
                    facts.addAll(parent.facts)
                    if (rules.size + parent.rules.size > limits.terms) decline(CutMappingDecline.ARITHMETIC_LIMIT)
                    rules.addAll(parent.rules)
                    inheritDefinitions(parent.auxiliaryDefinitions)
                } else if (row.global) {
                    facts.add(CutProofFact(rowFact, true))
                } else {
                    val premises = row.exactPremises ?: run {
                        val integer = row.premises ?: decline(CutMappingDecline.MISSING_PROVENANCE)
                        if (integer.vars.size != integer.isUpper.size || integer.vars.size != integer.thresholds.size ||
                            integer.vars.any { it < 0 }
                        ) {
                            decline(CutMappingDecline.MISSING_PROVENANCE)
                        }
                        integer.toExact()
                    }
                    if (premises.size == 0L) decline(CutMappingDecline.MISSING_PROVENANCE)
                    for (premise in premises.boundEntries()) {
                        val expr = CutExpression(
                            mapOf(CutSource(CutSourceKind.INTEGER, premise.variable) to BigFraction.ONE),
                        )
                        facts.add(
                            CutProofFact(
                                CutPremise.Bound(expr, premise.upper, premise.threshold.value),
                                false,
                            ),
                        )
                    }
                    for (literal in premises.literalEntries()) {
                        facts.add(CutProofFact(
                            CutPremise.Literal(literal),
                            false,
                        ))
                    }
                }
                weightedRows.add(CutWeightedRow(rowFact, row.multiplier))
            }
            rules.add(CutRoundingRule(tableau.divisor, tableau.mir, tableau.reduction, weightedRows))
        } else if (cut.global) {
            facts.add(CutProofFact(CutPremise.Row(inequality, cut.rel, BigFraction.ofLong(cut.rhs)), true))
        } else {
            decline(CutMappingDecline.MISSING_PROVENANCE)
        }
        if (facts.size > limits.terms) decline(CutMappingDecline.ARITHMETIC_LIMIT)
        val assumptions = sources.assumptions + (inherited?.assumptions ?: emptySet())
        val proof = CutProvenance(
            sources.model,
            sources.epoch,
            facts,
            assumptions,
            rules,
            CutPremise.Row(inequality, cut.rel, BigFraction.ofLong(cut.rhs)),
            auxiliary,
            cut.family,
        ).retainReferencedDefinitions(inequality) ?: decline(CutMappingDecline.MISSING_SOURCE)
        if (!limits.accepts(proof)) decline(CutMappingDecline.ARITHMETIC_LIMIT)
        return CutMapping.Mapped(SourceCut(inequality, cut.rel, BigFraction.ofLong(cut.rhs), proof, cut.family))
    }
}
