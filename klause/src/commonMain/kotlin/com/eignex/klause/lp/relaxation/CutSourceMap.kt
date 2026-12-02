package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.LpLayoutWeight
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.exactBounds
import com.eignex.klause.lp.engine.exactShift
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal data class CutColumnSource(
    val source: CutSource,
    val scale: BigFraction = BigFraction.ONE,
    val offset: BigFraction = BigFraction.ZERO,
) {
    init {
        require(!scale.isZero)
    }
    private val sourceExpression = CutExpression(mapOf(source to scale), offset)
    fun expression(): CutExpression = sourceExpression
}

internal class LpAuxiliarySources {
    private var identities = HashMap<CutAuxiliaryDefinition, CutSource>()
    private var nextIdentity = 0L
    var generation: Long = 0L
        private set
    var storageUnits: Long = 0L
        private set
    val size: Int get() = identities.size
    fun matches(source: CutSource, definition: CutAuxiliaryDefinition): Boolean = identities[definition] == source
    fun source(definition: CutAuxiliaryDefinition): CutSource = identities.getOrPut(definition) {
        check(nextIdentity <= Int.MAX_VALUE.toLong()) { "auxiliary source identity exhausted" }
        check(generation < Long.MAX_VALUE)
        generation++
        storageUnits += definition.storageUnits + 2L
        CutSource(CutSourceKind.AUXILIARY, (nextIdentity++).toInt())
    }

    fun retain(definitions: Set<CutAuxiliaryDefinition>) {
        if (identities.keys.all { it in definitions }) return
        check(generation < Long.MAX_VALUE)
        val retained = HashMap<CutAuxiliaryDefinition, CutSource>(minOf(identities.size, definitions.size))
        for ((definition, source) in identities) if (definition in definitions) retained[definition] = source
        identities = retained
        storageUnits = identities.keys.sumOf { it.storageUnits + 2L }
        generation++
    }

    fun storageWeight(definitions: Set<CutAuxiliaryDefinition>): LpLayoutWeight {
        val kept = identities.keys.sumOf { if (it in definitions) it.storageUnits + 2L else 0L }
        return LpLayoutWeight(kept, storageUnits - kept)
    }
}

private class CutSourceDefinition(
    columns: List<CutColumnSource?>,
    globalPremises: Set<CutPremise>,
    fixed: Map<CutSource, BigFraction>,
    assumptions: Set<String>,
    auxiliaryDefinitions: Map<CutSource, CutAuxiliaryDefinition>,
) {
    val columns = columns.toList()
    val globals = globalPremises.toSet()
    val fixed = fixed.toMap()
    val assumptions = assumptions.toSet()
    val auxiliaryDefinitions = auxiliaryDefinitions.toMap()
    val columnIndexes: Map<CutSource, Int> by lazy(LazyThreadSafetyMode.PUBLICATION) {
        buildMap {
            for ((index, definition) in this@CutSourceDefinition.columns.withIndex()) {
                val source = definition?.source ?: continue
                if (source !in this) put(source, index)
            }
        }
    }
}

internal class CutSourceMap private constructor(
    val model: Any,
    val epoch: Long,
    private val sourceDefinition: CutSourceDefinition,
    private val activeSnapshot: Set<CutPremise>,
    private val parentSnapshot: Map<Int, CutProvenance>,
    private val cpBounds: CpCutBounds?,
    private val lpBoundFacts: Lazy<Set<CutPremise>>? = null,
) {
    constructor(
        model: Any,
        epoch: Long,
        columns: List<CutColumnSource?>,
        globalPremises: Set<CutPremise> = emptySet(),
        activePremises: Set<CutPremise> = emptySet(),
        fixed: Map<CutSource, BigFraction> = emptyMap(),
        assumptions: Set<String> = emptySet(),
        parentRows: Map<Int, CutProvenance> = emptyMap(),
        auxiliaryDefinitions: Map<CutSource, CutAuxiliaryDefinition> = emptyMap(),
    ) : this(model, epoch, CutSourceDefinition(columns, globalPremises, fixed, assumptions, auxiliaryDefinitions),
        activePremises.toSet(), parentRows.toMap(), null)

    private val auxiliaryByDefinition: Map<CutAuxiliaryDefinition, CutSource?> by lazy(
        LazyThreadSafetyMode.PUBLICATION,
    ) {
        val unique = HashMap<CutAuxiliaryDefinition, CutSource?>()
        for ((source, definition) in sourceDefinition.auxiliaryDefinitions) {
            if (source.kind != CutSourceKind.AUXILIARY) continue
            unique[definition] = if (definition in unique) null else source
        }
        unique
    }
    val auxiliaryDefinitions: Map<CutSource, CutAuxiliaryDefinition>
        get() = sourceDefinition.auxiliaryDefinitions.toMap()
    val columns: List<CutColumnSource?> get() = sourceDefinition.columns.toList()
    val columnCount: Int get() = sourceDefinition.columns.size
    val fixed: Map<CutSource, BigFraction> get() = sourceDefinition.fixed.toMap()
    val assumptions: Set<String> get() = sourceDefinition.assumptions.toSet()
    fun column(index: Int): CutColumnSource? = sourceDefinition.columns.getOrNull(index)
    fun columnIndex(source: CutSource): Int = sourceDefinition.columnIndexes[source] ?: -1
    fun columnForInt(variable: Int): CutColumnSource? = sourceDefinition.columns.firstOrNull {
        it?.source == CutSource(CutSourceKind.INTEGER, variable)
    }
    fun parent(row: Int): CutProvenance? = parentSnapshot[row]
    fun parentFamilies(): Map<Int, CutFamily> = parentSnapshot.mapValues { it.value.family }
    fun auxiliarySource(source: CutSource, definition: CutAuxiliaryDefinition): CutSource? = when {
        source.kind != CutSourceKind.AUXILIARY -> null
        sourceDefinition.auxiliaryDefinitions[source] == definition -> source
        else -> auxiliaryByDefinition[definition]
    }
    fun isGlobal(premise: CutPremise): Boolean {
        if (premise is CutPremise.SchedulingResource) return (model as? Problem)?.owns(premise) == true
        return implied(premise, sourceDefinition.globals) ||
            (
                premise is CutPremise.Integral && premise.expression.constant.den == BIG_ONE &&
                    premise.expression.terms.all { (source, coefficient) ->
                        coefficient.den == BIG_ONE &&
                            (source.kind == CutSourceKind.INTEGER || source.kind == CutSourceKind.BOOLEAN)
                    }
                )
    }
    fun isActive(premise: CutPremise): Boolean = isGlobal(premise) || impliedActive(premise)

    private fun impliedActive(premise: CutPremise): Boolean {
        if (premise in activeSnapshot) return true
        if (premise is CutPremise.Fixed) {
            val expression = CutExpression(mapOf(premise.source to BigFraction.ONE))
            return impliedActive(CutPremise.Bound(expression, false, premise.value)) &&
                impliedActive(CutPremise.Bound(expression, true, premise.value))
        }
        if (cpBounds?.implies(premise) == true || implied(premise, activeSnapshot)) return true
        return (premise is CutPremise.Bound || premise is CutPremise.Literal) &&
            lpBoundFacts?.value?.let { implied(premise, it) } == true
    }

    fun presenceGuard(premise: CutPremise.Bound): CutPremise.Excluded? {
        val term = premise.expression.terms.entries.singleOrNull() ?: return null
        if (term.value != BigFraction.ONE || !premise.expression.constant.isZero || !premise.upper ||
            !premise.value.isZero || premise.strict
        ) {
            return null
        }
        val definition = sourceDefinition.auxiliaryDefinitions[term.key] ?: return null
        for (index in definition.required.indices step 2) {
            val absent = CutPremise.Excluded(
                CutSource(CutSourceKind.INTEGER, definition.required[index].toInt()),
                BigFraction.ofLong(definition.required[index + 1]),
            )
            if (isActive(absent)) return absent
        }
        return null
    }

    private fun implied(premise: CutPremise, facts: Set<CutPremise>): Boolean {
        if (premise in facts) return true
        if (premise is CutPremise.Fixed) {
            val expression = CutExpression(mapOf(premise.source to BigFraction.ONE))
            return implied(CutPremise.Bound(expression, false, premise.value), facts) &&
                implied(CutPremise.Bound(expression, true, premise.value), facts)
        }
        if (premise !is CutPremise.Bound) return false
        return facts.filterIsInstance<CutPremise.Bound>().any {
            val matching = it.expression == premise.expression && it.upper == premise.upper
            val stronger = if (it.upper) it.value < premise.value else it.value > premise.value
            matching && (stronger || (it.value == premise.value && (!premise.strict || it.strict)))
        }
    }

    fun withBounds(bounds: LpModel, active: Set<CutPremise> = emptySet()): CutSourceMap = CutSourceMap(
        model,
        epoch + 1,
        sourceDefinition,
        active.toSet(),
        parentSnapshot,
        null,
        captureColumnBounds(bounds, sourceDefinition.columns),
    )

    fun withParentRows(parents: Map<Int, CutProvenance>): CutSourceMap = CutSourceMap(
        model, epoch, sourceDefinition, activeSnapshot, parents.toMap(), cpBounds, lpBoundFacts,
    )

    fun withActivePremises(premises: Set<CutPremise>): CutSourceMap = CutSourceMap(
        model, epoch, sourceDefinition, activeSnapshot + premises, parentSnapshot, cpBounds, lpBoundFacts,
    )

    fun withLpBounds(bound: (Int) -> Pair<ExactLpBounds, BigFraction>): CutSourceMap = CutSourceMap(
        model, epoch, sourceDefinition, activeSnapshot, parentSnapshot, cpBounds,
        captureColumnBounds(sourceDefinition.columns, bound),
    )

    fun withCpBounds(
        bounds: LpModel,
        session: com.eignex.klause.propagation.PropagationSession,
    ): CutSourceMap {
        val facts = HashSet<CutPremise>()
        val cp = CpCutBounds.capture(session)
        for (definition in sourceDefinition.auxiliaryDefinitions.values) {
            for (index in definition.required.indices step 2) {
                val variable = definition.required[index].toInt()
                val value = definition.required[index + 1]
                if (!session.intDomain(variable).contains(value)) {
                    facts.add(
                        CutPremise.Excluded(CutSource(CutSourceKind.INTEGER, variable), BigFraction.ofLong(value)),
                    )
                }
            }
        }
        return CutSourceMap(
            model, epoch + 1, sourceDefinition, facts, parentSnapshot, cp,
            captureColumnBounds(bounds, sourceDefinition.columns),
        )
    }
}

internal fun cpCutSources(
    model: LpModel,
    problem: Problem,
    vars: IntArray,
    booleans: BooleanArray,
    realIds: IntArray,
    realSigns: IntArray,
    parents: Map<Int, CutProvenance>,
    presence: List<CutAuxiliaryDefinition?> = List(model.n) { null },
    auxiliarySources: LpAuxiliarySources = LpAuxiliarySources(),
    domains: RelaxationDomains? = null,
): CutSourceMap = cpCutSources(
    problem, vars, booleans, realIds, realSigns, parents, presence, auxiliarySources, domains,
) { column -> model.exactBounds(column) to model.exactShift(column) }

internal fun cpCutSources(
    problem: com.eignex.klause.ir.Problem,
    vars: IntArray,
    booleans: BooleanArray,
    realIds: IntArray,
    realSigns: IntArray,
    parents: Map<Int, CutProvenance>,
    presence: List<CutAuxiliaryDefinition?>,
    auxiliarySources: LpAuxiliarySources,
    domains: RelaxationDomains?,
    bound: (Int) -> Pair<ExactLpBounds, BigFraction>,
): CutSourceMap {
    val globals = HashSet<CutPremise>()
    val auxiliary = HashMap<CutSource, CutAuxiliaryDefinition>()
    val realCounts = realIds.filter { it >= 0 }.groupingBy { it }.eachCount()
    val columns = List(vars.size) { col ->
        val real = realIds[col]
        val source = when {
            vars[col] >= 0 -> CutSource(if (booleans[col]) CutSourceKind.BOOLEAN else CutSourceKind.INTEGER, vars[col])

            real >= 0 && realSigns[col] == 1 && realCounts[real] == 1 -> CutSource(CutSourceKind.REAL, real)

            presence[col] != null -> auxiliarySources.source(requireNotNull(presence[col])).also {
                auxiliary[it] = requireNotNull(presence[col])
            }

            else -> null
        }
        source?.let { CutColumnSource(it) }
    }
    for (column in columns.filterNotNull()) {
        val source = column.source
        val expression = column.expression()
        when (source.kind) {
            CutSourceKind.INTEGER -> {
                globals.add(CutPremise.Integral(expression))
                if (problem.intBounds.hasLower(source.id)) {
                    globals.add(
                        CutPremise.Bound(expression, false, BigFraction.ofLong(problem.intBounds.lower(source.id))),
                    )
                }
                if (problem.intBounds.hasUpper(source.id)) {
                    globals.add(
                        CutPremise.Bound(expression, true, BigFraction.ofLong(problem.intBounds.upper(source.id))),
                    )
                }
            }

            CutSourceKind.BOOLEAN -> {
                globals.add(CutPremise.Integral(expression))
                globals.add(CutPremise.Bound(expression, false, BigFraction.ZERO))
                globals.add(CutPremise.Bound(expression, true, BigFraction.ONE))
            }

            CutSourceKind.REAL -> {
                BigFraction.ofDouble(
                    problem.realLower[source.id],
                )?.let { globals.add(CutPremise.Bound(expression, false, it)) }
                BigFraction.ofDouble(
                    problem.realUpper[source.id],
                )?.let { globals.add(CutPremise.Bound(expression, true, it)) }
            }

            CutSourceKind.TERM -> Unit

            CutSourceKind.AUXILIARY -> {
                val definition = requireNotNull(auxiliary[source])
                globals.add(CutPremise.Bound(expression, false, BigFraction.ZERO))
                globals.add(CutPremise.Bound(expression, true, BigFraction.ofLong(definition.presentUpper)))
                if (definition.integralExtension) globals.add(CutPremise.Integral(expression))
            }
        }
    }
    val active = HashSet<CutPremise>()
    if (domains != null) {
        for (definition in auxiliary.values) {
            for (index in definition.required.indices step 2) {
                val variable = definition.required[index].toInt()
                val value = definition.required[index + 1]
                if (!domains.intDomain(variable).contains(value)) {
                    active.add(
                        CutPremise.Excluded(CutSource(CutSourceKind.INTEGER, variable), BigFraction.ofLong(value)),
                    )
                }
            }
        }
    }
    return CutSourceMap(problem, 0, columns, globals, active, parentRows = parents, auxiliaryDefinitions = auxiliary)
        .withLpBounds(bound)
}

private fun captureColumnBounds(model: LpModel, columns: List<CutColumnSource?>): Lazy<Set<CutPremise>> =
    captureColumnBounds(columns) { column -> model.exactBounds(column) to model.exactShift(column) }

private fun captureColumnBounds(
    columns: List<CutColumnSource?>,
    bound: (Int) -> Pair<ExactLpBounds, BigFraction>,
): Lazy<Set<CutPremise>> {
    val geometry = arrayOfNulls<Pair<ExactLpBounds, BigFraction>>(columns.size)
    for (index in columns.indices) {
        if (columns[index] == null) continue
        val pair = bound(index)
        if (pair.first.lower != null || pair.first.upper != null) geometry[index] = pair
    }
    return lazy(LazyThreadSafetyMode.PUBLICATION) { columnBounds(columns, geometry) }
}

private fun columnBounds(
    columns: List<CutColumnSource?>,
    geometry: Array<Pair<ExactLpBounds, BigFraction>?>,
): Set<CutPremise> {
    val active = HashSet<CutPremise>()
    for (index in geometry.indices) {
        val (bounds, origin) = geometry[index] ?: continue
        val column = checkNotNull(columns[index])
        val expression = column.expression()
        bounds.lower?.let {
            active.add(
                CutPremise.Bound(expression, false, it.number.value + origin, it.strict),
            )
        }
        bounds.upper?.let {
            active.add(
                CutPremise.Bound(expression, true, it.number.value + origin, it.strict),
            )
        }
        if (column.source.kind == CutSourceKind.BOOLEAN) {
            if (bounds.lower?.number?.value?.plus(origin) == BigFraction.ONE) {
                active.add(CutPremise.Literal(column.source.id shl 1))
            }
            if (bounds.upper?.number?.value?.plus(origin) == BigFraction.ZERO) {
                active.add(CutPremise.Literal((column.source.id shl 1) or 1))
            }
        }
    }
    return active
}

internal fun cutProofApplies(
    proof: CutProvenance,
    problem: com.eignex.klause.ir.Problem,
    domains: RelaxationDomains,
): Boolean {
    if (proof.model !== problem || proof.assumptions.isNotEmpty()) return false
    return proof.facts.all { fact ->
        val premise = fact.premise
        if (premise is CutPremise.SchedulingResource) {
            return@all problem.owns(premise)
        }
        fact.global || when (premise) {
            is CutPremise.Bound -> {
                val endpoint = sourceEndpoint(premise.expression, premise.upper, problem, domains)
                endpoint != null && if (premise.upper) {
                    endpoint < premise.value || (!premise.strict && endpoint == premise.value)
                } else {
                    endpoint > premise.value || (!premise.strict && endpoint == premise.value)
                }
            }

            is CutPremise.Fixed -> {
                val expression = CutExpression(mapOf(premise.source to BigFraction.ONE))
                sourceEndpoint(expression, false, problem, domains) == premise.value &&
                    sourceEndpoint(expression, true, problem, domains) == premise.value
            }

            is CutPremise.Excluded -> {
                val value = ExactLpNumber.of(premise.value).exactLong()
                premise.source.kind == CutSourceKind.INTEGER && premise.source.id in 0 until problem.numIntVars &&
                    value != null && !domains.intDomain(premise.source.id).contains(value)
            }

            is CutPremise.Literal -> (premise.literal ushr 1) in 0 until problem.numBoolVars &&
                domains.boolValue(premise.literal ushr 1) == (premise.literal and 1 == 0)

            else -> false
        }
    }
}

private fun Problem.owns(premise: CutPremise.SchedulingResource): Boolean =
    (factors.getOrNull(premise.factor) as? Cumulative)?.let { premise.selectsTasksIn(it.starts.size) } == true

private fun sourceEndpoint(
    expression: CutExpression,
    upper: Boolean,
    problem: com.eignex.klause.ir.Problem,
    domains: RelaxationDomains,
): BigFraction? {
    var value = expression.constant
    for ((source, coefficient) in expression.terms) {
        val high = upper == (coefficient.signum() > 0)
        val endpoint = when (source.kind) {
            CutSourceKind.INTEGER -> {
                if (source.id !in 0 until problem.numIntVars) return null
                val domain = domains.intDomain(source.id)
                BigFraction.ofLong(if (high) domain.max else domain.min)
            }

            CutSourceKind.BOOLEAN -> {
                if (source.id !in 0 until problem.numBoolVars) return null
                val pinned = domains.boolValue(source.id)
                if (pinned == true || (pinned == null && high)) BigFraction.ONE else BigFraction.ZERO
            }

            CutSourceKind.REAL -> {
                if (source.id !in problem.realLower.indices) return null
                BigFraction.ofDouble(
                    if (high) problem.realUpper[source.id] else problem.realLower[source.id],
                ) ?: return null
            }

            CutSourceKind.TERM, CutSourceKind.AUXILIARY -> return null
        }
        value += coefficient * endpoint
    }
    return value
}
