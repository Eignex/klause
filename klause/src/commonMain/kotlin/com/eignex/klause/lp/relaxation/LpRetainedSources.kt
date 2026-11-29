package com.eignex.klause.lp.relaxation

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.cut.CircuitArcModel
import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpLayoutRemap
import com.eignex.klause.lp.engine.LpLayoutStorage
import com.eignex.klause.lp.engine.LpLayoutWeight
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedRows
import com.eignex.klause.lp.engine.LpStructuralColumn
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.compareStrength
import com.eignex.klause.lp.engine.exactBounds
import com.eignex.klause.lp.engine.exactShift
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.BigFraction

internal class LpSourceEdit(
    val sourceState: LpExactState,
    val retired: Set<Long>,
    val columns: List<LpStructuralColumn>,
    val rows: List<LpScopedRow>,
    val permanentRows: Set<Long>,
    val objective: ExactLpObjective?,
    val bounds: List<ExactLpBounds>,
    val emittedExtent: Long,
    val guardedRows: Set<Long> = emptySet(),
    val guardActivity: Map<Long, Boolean> = emptyMap(),
    private val identify: (Int) -> CutSource?,
    private val valid: () -> Boolean,
    private val publish: () -> Unit,
) {
    fun source(column: Int): CutSource? = identify(column)
    fun isCurrent(): Boolean = valid()
    fun commit() = publish()

    class Tightening(val column: Int, val upper: Boolean, val side: ExactLpSide)
    class BoundsPlan(val weakenedDepth: Int?, val tightened: List<Tightening> = emptyList())

    private var boundsPlan: BoundsPlan? = null

    fun planBounds(cancellation: ExecutionControl): BoundsPlan? {
        if (!isCurrent() || cancellation()) return null
        boundsPlan?.let { return it }
        val before = sourceState
        if (bounds.size != before.model.n + columns.size) return null
        var weakened: Int? = null
        val tightened = ArrayList<Tightening>()
        val stride = PollStride()
        for (column in bounds.indices) {
            if (stride.due() && cancellation()) return null
            val existing = column < before.model.n
            val previous = if (existing) {
                before.model.column(column).bounds
            } else {
                columns[column - before.model.n].column.bounds
            }
            val requested = bounds[column]
            if (requested === previous) continue
            for (sideIndex in 0..1) {
                val upper = sideIndex == 1
                val side = if (upper) requested.upper else requested.lower
                val active = if (upper) previous.upper else previous.lower
                val change = compareSides(side, active, upper)
                if (change < 0) {
                    val assertion = if (existing) before.activeSide(column, upper) else null
                    if (assertion == null || assertion.witness < 0L) return BoundsPlan(-1)
                    weakened = minOf(weakened ?: assertion.depth, assertion.depth)
                } else if (change > 0 && weakened == null) {
                    tightened.add(Tightening(column, upper, requireNotNull(side)))
                }
            }
        }
        if (cancellation()) return null
        return BoundsPlan(weakened, if (weakened == null) tightened else emptyList()).also { boundsPlan = it }
    }

    private fun compareSides(requested: ExactLpSide?, active: ExactLpSide?, upper: Boolean): Int = when {
        requested === active -> 0
        requested == null -> -1
        active == null -> 1
        else -> requested.compareStrength(active, upper)
    }

    fun boundAssertions(nextWitness: Long, cancellation: ExecutionControl =
        ExecutionControl.Never): List<LpBoundAssertion>? {
        if (nextWitness < 0L) return null
        val plan = planBounds(cancellation) ?: return null
        if (plan.weakenedDepth != null) return null
        val assertions = ArrayList<LpBoundAssertion>(plan.tightened.size)
        for (change in plan.tightened) {
            if (nextWitness > Long.MAX_VALUE - assertions.size - 1L || cancellation()) return null
            assertions.add(LpBoundAssertion(change.column, change.upper, change.side,
                nextWitness + assertions.size, sourceState.depth))
        }
        return assertions.takeUnless { cancellation() }
    }
}

internal class LpSourceCompaction(
    val sourceState: LpExactState,
    val remap: LpLayoutRemap,
    val extent: Long,
    private val valid: () -> Boolean,
    private val publish: () -> Unit,
) {
    fun isCurrent(): Boolean = valid()
    fun commit() = publish()
}

internal class LpRetainedSources(
    private val problem: Problem,
    private val relaxer: CpToLpRelaxation,
    private val auxiliarySources: LpAuxiliarySources = relaxer.auxiliarySources,
    private val retainIndicatorRows: Boolean = false,
) {
    private sealed interface ColumnKey {
        data class Source(val kind: CutSourceKind, val variable: Int, val sign: Int = 1) : ColumnKey
        data class Defined(val definition: CutAuxiliaryDefinition) : ColumnKey
        data class Anonymous(val epoch: Long, val column: Int) : ColumnKey
    }

    private class Column(
        val source: ExactLpColumn,
        val cost: ExactLpNumber,
        val variable: Int,
        val boolean: Boolean,
        val real: Int,
        val sign: Int,
        val required: LongArray?,
        val presentUpper: Long,
        val definition: CutAuxiliaryDefinition?,
    ) {
        // Live values key the last immutable pair, so a pop requires no cache trail or assertion authority.
        private var lastLower = 0L
        private var lastUpper = 0L
        private var lastOpenUpper = false
        private var lastBounds: ExactLpBounds? = null
        val storageUnits: Long = 16L + (required?.size ?: 0) + (definition?.storageUnits ?: 0L)

        fun bounds(lower: Long, upper: Long, openUpper: Boolean = false): ExactLpBounds {
            val finiteUpper = if (openUpper) 0L else upper
            val previous = lastBounds
            if (previous != null && lastLower == lower && lastUpper == finiteUpper && lastOpenUpper == openUpper) {
                return previous
            }
            val origin = if (variable >= 0) source.origin.value else BigFraction.ZERO
            val next = ExactLpBounds(
                if (previous != null && lastLower == lower) previous.lower else {
                    ExactLpSide(ExactLpNumber.of(BigFraction.ofLong(lower) - origin))
                },
                when {
                    openUpper -> null
                    previous != null && !lastOpenUpper && lastUpper == finiteUpper -> previous.upper
                    else -> ExactLpSide(ExactLpNumber.of(BigFraction.ofLong(upper) - origin))
                },
            )
            lastLower = lower
            lastUpper = finiteUpper
            lastOpenUpper = openUpper
            lastBounds = next
            return next
        }
    }

    private class Binding(val emission: LpEmission, val columns: IntArray, val rows: LongArray) {
        val storageUnits: Long = columns.size.toLong() + rows.size + emission.relaxation.model.let { model ->
            model.n.toLong() * 16L + model.m.toLong() * 16L +
                (model.doubleView?.colVal?.size ?: model.csc.rowIdx.size).toLong() * 3L +
                model.rowPremises.sumOf { (it?.vars?.size ?: 0).toLong() * 3L + (it?.boolLits?.size ?: 0) }
        }
    }
    private class GuardedSource(val id: Long, val variable: Int, val value: Long, val emission: LpEmission)

    private class Change(val depth: Int, val index: Int, val previous: Binding?)
    private class SourceLayout(
        val columns: List<Column>,
        val presence: List<CutAuxiliaryDefinition?>,
        val catalogGeneration: Long,
        val map: CutSourceMap,
    ) {
        fun matches(columns: List<Column>, presence: List<CutAuxiliaryDefinition?>,
            catalogGeneration: Long, work: CutSourceWorkMeter): Boolean {
            work.structural(3L)
            if (this.catalogGeneration != catalogGeneration || this.columns.size != columns.size ||
                this.presence.size != presence.size
            ) return false
            for (index in columns.indices) {
                work.structural(2L)
                if (this.columns[index] !== columns[index] || this.presence[index] !== presence[index]) return false
            }
            return true
        }
    }
    private class CompactionView(
        val columns: List<Column>,
        val uses: IntArray,
        val rows: LpScopedRows,
        val storage: LpLayoutStorage,
        val kept: List<Int>,
        val weight: LpLayoutWeight,
        val removedDescriptors: Long,
        val definitions: Set<CutAuxiliaryDefinition>,
    ) {
        private var catalogGeneration = -1L
        private var catalogWeight = LpLayoutWeight(0L, 0L)

        fun weight(catalog: LpAuxiliarySources): LpLayoutWeight {
            if (catalogGeneration != catalog.generation) {
                catalogWeight = catalog.storageWeight(definitions)
                catalogGeneration = catalog.generation
            }
            return LpLayoutWeight(weight.retained + catalogWeight.retained, weight.retired + catalogWeight.retired)
        }
    }

    private val emissions = LpEmissionCache(relaxer, if (retainIndicatorRows) ::retainedIndicatorEmission else null)
    private var columns = emptyList<Column>()
    private var handles = emptyMap<ColumnKey, Int>()
    private var columnUses = IntArray(0)
    private var unusedColumns = 0
    private var ownedStorageUnits = 0L
    private var compactionView: CompactionView? = null
    private var realDefinitions = emptyMap<Int, Long>()
    private val bindings = arrayOfNulls<Binding>(relaxer.emissionRegions.size)
    private var guardedRows = emptyMap<Int, GuardedSource>()
    private val trail = ArrayList<Change>()
    private var generation = 0L
    private var columnEpoch = 0L
    private var cached: LpRelaxation? = null
    private var sourceLayout: SourceLayout? = null
    val depth: Int get() = emissions.depth
    val emittedRegions: Long get() = emissions.emittedRegions
    val hasFixedLayout: Boolean
        get() = emissions.domainIndependent && unusedColumns == 0 && auxiliarySources.size == 0

    fun retract(targetDepth: Int) {
        require(targetDepth in 0..depth)
        check(generation < Long.MAX_VALUE)
        while (trail.isNotEmpty() && trail.last().depth > targetDepth) {
            val change = trail.removeAt(trail.lastIndex)
            ownedStorageUnits -= (bindings[change.index]?.storageUnits ?: 0L) + 3L
            bindings[change.index]?.columns?.forEach { column ->
                check(columnUses[column] > 0)
                if (--columnUses[column] == 0 && columns[column].reclaimable()) unusedColumns++
            }
            bindings[change.index] = change.previous
        }
        emissions.retract(targetDepth)
        generation++
        cached = null
        compactionView = null
    }

    private fun retainedIndicatorEmission(index: Int, domains: RelaxationDomains): LpEmission? {
        val source = guardedRows[index] ?: return null
        return source.emission.takeIf { it.dependencies.matchesFixedInteger(domains, source.variable, source.value) }
    }

    fun prepare(
        state: LpExactState,
        domains: RelaxationDomains,
        cancellation: ExecutionControl = ExecutionControl.Never,
        onEmissionWork: ((Long) -> Unit)? = null,
    ): LpSourceEdit? {
        require(state.depth >= depth && state.model.n == columns.size)
        check(generation < Long.MAX_VALUE)
        val expectedGeneration = generation
        var charged = 0L
        val update = emissions.prepare(domains, state.depth, cancellation) {
            charged += it
            onEmissionWork?.invoke(it)
        }
        if (update.changed.isEmpty()) {
            return LpSourceEdit(
                state, emptySet(), emptyList(), emptyList(), emptySet(), null, liveBounds(domains), 0L,
                identify = { columns[it].cpSource() },
                valid = { generation == expectedGeneration },
            ) {
                check(generation == expectedGeneration) { "stale source edit" }
                update.commit()
                generation++
            }
        }
        val staged = columns.toMutableList()
        val keys = handles.toMutableMap()
        val definitions = realDefinitions.toMutableMap()
        val next = bindings.copyOf()
        val added = ArrayList<LpStructuralColumn>()
        val rows = ArrayList<LpScopedRow>()
        val permanent = HashSet<Long>()
        val newGuards = HashSet<Long>()
        val stagedGuards = guardedRows.toMutableMap()
        val guardActivity = HashMap<Long, Boolean>()
        val retired = HashSet<Long>()
        val changes = ArrayList<Change>()
        val saved = trail.asReversed().takeWhile { it.depth == state.depth }.mapTo(HashSet()) { it.index }
        var lastId = state.rows.lastId
        var epoch = columnEpoch
        var constant = state.model.objective.constant.value
        val emittedExtent = update.changed.sumOf { index ->
            val model = update.emissions[index].relaxation.model
            model.n.toLong() + model.m + (model.doubleView?.colVal?.size ?: model.csc.rowIdx.size)
        }
        // Cached emissions still need source mapping when their enclosing publication is restored.
        onEmissionWork?.invoke((emittedExtent - charged).coerceAtLeast(0L))
        var boundTemplates = 0
        for (index in update.changed) {
            if (cancellation()) throw LpAssemblyCancelled()
            check(epoch < Long.MAX_VALUE)
            val emission = update.emissions[index]
            val fragment = emission.relaxation
            val source = if (fragment.preparationTemplates != null &&
                fragment.model.exactState == null && fragment.model.doubleView == null
            ) {
                fragment.authoritativeWithTemplates(cancellation, onWork = relaxer::observeTemplateWork)
            } else {
                fragment.model.authoritativeModel()
            } ?: return null
            require(source.objective.scale.value == BigFraction.ONE && source.objective.externalConstant.value.isZero)
            val mapped = IntArray(source.n)
            for (local in mapped.indices) {
                val key = columnKey(fragment, local, epoch)
                val old = keys[key]
                if (old != null) {
                    // Integer and mixed emitters can encode the same coordinate in Long and IEEE forms.
                    check(staged[old].source.origin.value == source.column(local).origin.value)
                    check(staged[old].cost.value == source.objective.cost(local).value)
                    mapped[local] = old
                } else {
                    val definition = fragment.colPresence[local]
                    val column = if (fragment.colReq[local] == null) {
                        val current = source.column(local)
                        val prepared = if (!fragment.colIsBool[local] && fragment.colRealId[local] < 0) {
                            relaxer.preparationTemplates?.bound(fragment.colVarId[local])
                                ?.compatibleColumn(current, cancellation)
                        } else null
                        checkCancellation(cancellation)
                        if (prepared != null) boundTemplates++
                        prepared ?: current
                    } else {
                        source.column(local).copy(bounds = ExactLpBounds(
                            ExactLpSide(ExactLpNumber.of(0L)),
                            ExactLpSide(ExactLpNumber.of(fragment.colPresentUpper[local])),
                        ))
                    }
                    val cost = source.objective.cost(local)
                    mapped[local] = staged.size
                    keys[key] = staged.size
                    staged.add(Column(
                        column, cost, fragment.colVarId[local], fragment.colIsBool[local],
                        fragment.colRealId[local], fragment.colRealSign[local], fragment.colReq[local]?.copyOf(),
                        fragment.colPresentUpper[local], definition,
                    ))
                    added.add(LpStructuralColumn(column, cost))
                    constant += cost.value * column.origin.value
                }
            }
            epoch++
            val previous = bindings[index]
            val existingGuard = guardedRows[index]?.id
            if (existingGuard != null) {
                check(source.m <= 1)
                val row = state.rows.index(existingGuard)
                check(row >= 0)
                if ((source.m == 1) != state.rows.row(row).active) guardActivity[existingGuard] = source.m == 1
                if (state.depth > 0 && saved.add(index)) changes.add(Change(state.depth, index, previous))
                val ids = if (source.m == 1) longArrayOf(existingGuard) else LongArray(0)
                next[index] = Binding(emission, mapped, ids)
                continue
            }
            val indicator = if (retainIndicatorRows && state.depth > 0 && source.m == 1 &&
                previous?.rows?.isNotEmpty() != true && !source.row(0).global && source.row(0).premises != null &&
                !source.row(0).strict && source.objective.cost(source.n).value.isZero
            ) relaxer.retainedIndicator(emission.region) else null
            val trigger = if (indicator?.whenOne == true) 1L else 0L
            val rowTerms = Array(source.m) { ArrayList<Pair<Int, ExactLpNumber>>() }
            val rhs = List(source.m) { source.rhs(it) }.toMutableList()
            for (local in mapped.indices) {
                val global = mapped[local]
                val delta = source.column(local).origin.value - staged[global].source.origin.value
                for (entry in source.entries(local)) {
                    rowTerms[entry.row].add(global to entry.number)
                    if (!delta.isZero) {
                        rhs[entry.row] = ExactLpNumber.of(rhs[entry.row].value + entry.number.value * delta)
                    }
                }
            }
            val rowIds = LongArray(source.m)
            for (local in rowIds.indices) {
                val real = fragment.realUpperRows[local]
                val existing = real?.let(definitions::get)
                if (existing != null) {
                    rowIds[local] = existing
                    continue
                }
                check(lastId < Long.MAX_VALUE)
                val id = ++lastId
                val row = LpScopedRow(
                    id, rowTerms[local].sortedBy { it.first }, rhs[local], source.column(source.n + local),
                    source.row(local), source.objective.cost(source.n + local),
                )
                rows.add(row)
                rowIds[local] = id
                if (indicator != null && emission.dependencies.matchesFixedInteger(domains, indicator.indicator, trigger)) {
                    check(real == null)
                    stagedGuards[index] = GuardedSource(id, indicator.indicator, trigger, emission)
                    newGuards.add(id)
                }
                if (real != null) {
                    definitions[real] = id
                    permanent.add(id)
                }
            }
            previous?.let {
                for (local in it.rows.indices) {
                    if (local !in it.emission.relaxation.realUpperRows) retired.add(it.rows[local])
                }
            }
            if (state.depth > 0 && saved.add(index)) changes.add(Change(state.depth, index, previous))
            next[index] = Binding(emission, mapped, rowIds)
        }
        checkCancellation(cancellation)
        relaxer.observeBoundTemplates(boundTemplates)
        val uses = columnUses.copyOf(staged.size)
        var owned = ownedStorageUnits + staged.drop(columns.size).sumOf { it.storageUnits }
        for (index in update.changed) {
            val binding = requireNotNull(next[index])
            if (binding.rows.any { it in newGuards }) owned += 6L + binding.storageUnits
        }
        var unused = unusedColumns + (columns.size until staged.size).count { staged[it].reclaimable() }
        fun reference(binding: Binding?, delta: Int) {
            binding?.columns?.forEach { column ->
                val previous = uses[column]
                val next = previous + delta
                check(next >= 0)
                if (staged[column].reclaimable()) {
                    if (previous == 0) unused--
                    if (next == 0) unused++
                }
                uses[column] = next
            }
        }
        for (index in update.changed) {
            owned += requireNotNull(next[index]).storageUnits - (bindings[index]?.storageUnits ?: 0L)
            reference(bindings[index], -1)
            reference(next[index], 1)
        }
        changes.forEach { reference(it.previous, 1) }
        owned += changes.sumOf { (it.previous?.storageUnits ?: 0L) + 3L }
        val objective = if (added.isEmpty()) null else ExactLpObjective(
            List(state.model.n) { state.model.objective.cost(it) } + added.map { it.cost } +
                List(state.model.m) { state.model.objective.cost(state.model.n + it) } + rows.map { it.cost },
            ExactLpNumber.of(constant), sense = Sense.MINIMIZE,
        )
        return LpSourceEdit(
            state, retired, added, rows, permanent, objective, liveBounds(staged, domains), emittedExtent,
            guardedRows = newGuards,
            guardActivity = guardActivity,
            identify = { staged[it].cpSource() },
            valid = { generation == expectedGeneration },
        ) {
            check(generation == expectedGeneration) { "stale source edit" }
            update.commit()
            if (added.isNotEmpty()) sourceLayout = null
            columns = staged.toList()
            handles = keys.toMap()
            columnUses = uses
            unusedColumns = unused
            ownedStorageUnits = owned
            realDefinitions = definitions.toMap()
            guardedRows = stagedGuards
            next.copyInto(bindings)
            trail.addAll(changes)
            columnEpoch = epoch
            generation++
            cached = null
            compactionView = null
        }
    }

    private fun checkCancellation(cancellation: ExecutionControl) {
        if (cancellation()) throw LpAssemblyCancelled()
    }

    private fun Column.reclaimable(): Boolean = variable < 0 && real < 0 && cost.value.isZero

    fun prepareCompaction(
        state: LpExactState,
        cancellation: ExecutionControl = ExecutionControl.Never,
        retainedOverhead: Long = 0L,
    ): LpSourceCompaction? {
        require(state.model.n == columns.size && state.depth == depth)
        require(retainedOverhead >= 0L)
        val rows = state.rows
        if (rows.retiredCount == 0 && unusedColumns == 0 && auxiliarySources.size == 0) return null
        if (cancellation()) return null
        check(generation < Long.MAX_VALUE)
        val expectedGeneration = generation
        val catalogGeneration = auxiliarySources.generation
        val view = compactionView?.takeIf {
            it.columns === columns && it.uses === columnUses && it.rows === rows &&
                it.storage === state.model.layoutStorage
        } ?: compactionView(state, cancellation)?.also { compactionView = it } ?: return null
        val overhead = ownedStorageUnits - view.removedDescriptors + retainedOverhead + state.trailStorageUnits
        if (!view.weight(auxiliarySources).warrantsCompaction(overhead)) return null
        val kept = view.kept
        var extent = state.model.layoutStorage.total + ownedStorageUnits + retainedOverhead + state.trailStorageUnits +
            auxiliarySources.storageUnits
        val remap = LpLayoutRemap(columns.size, rows, kept)
        val indices = (0 until rows.size).associateBy { rows.row(it).id }
        fun binding(previous: Binding?): Binding? = previous?.let {
            extent += it.columns.size + it.rows.size
            check(it.rows.all { id -> indices[id]?.let { row -> remap.row(row) >= 0 } == true })
            Binding(it.emission, IntArray(it.columns.size) { index ->
                remap.column(it.columns[index]).also { column -> check(column >= 0) }
            }, it.rows)
        }
        val next = Array(bindings.size) { binding(bindings[it]) }
        val changes = trail.map { Change(it.depth, it.index, binding(it.previous)) }
        val descriptors = kept.map { columns[it] }
        val keys = handles.mapNotNull { (key, column) ->
            remap.column(column).takeIf { it >= 0 }?.let { key to it }
        }.toMap()
        val uses = kept.map { columnUses[it] }.toIntArray()
        val unused = descriptors.indices.count { descriptors[it].reclaimable() && uses[it] == 0 }
        if (cancellation()) return null
        return LpSourceCompaction(state, remap, extent, valid = {
            generation == expectedGeneration && auxiliarySources.generation == catalogGeneration
        }) {
            check(generation == expectedGeneration) { "stale source compaction" }
            check(auxiliarySources.generation == catalogGeneration) { "stale auxiliary compaction" }
            auxiliarySources.retain(view.definitions)
            sourceLayout = null
            columns = descriptors
            handles = keys
            columnUses = uses
            unusedColumns = unused
            ownedStorageUnits -= view.removedDescriptors
            next.copyInto(bindings)
            trail.clear()
            trail.addAll(changes)
            generation++
            cached = null
            compactionView = null
        }
    }

    private fun compactionView(state: LpExactState, cancellation: ExecutionControl): CompactionView? {
        val rows = state.rows
        val kept = ArrayList<Int>()
        var removed = 0L
        for (column in columns.indices) {
            if (cancellation()) return null
            if (!columns[column].reclaimable() || columnUses[column] > 0 || state.model.columnEntries(column).any {
                    !it.number.value.isZero && rows.row(it.row).retained
                }
            ) {
                kept.add(column)
            } else {
                removed += columns[column].storageUnits
            }
        }
        val storage = state.model.layoutStorage
        val numeric = rows.storageWeight(storage).retireColumns(columns.size - kept.size)
        return CompactionView(columns, columnUses, rows, storage, kept,
            LpLayoutWeight(numeric.retained, numeric.retired + removed), removed,
            kept.mapNotNullTo(HashSet()) { columns[it].definition })
    }

    private fun Column.cpSource(): CutSource? = if (variable < 0) null else {
        CutSource(if (boolean) CutSourceKind.BOOLEAN else CutSourceKind.INTEGER, variable)
    }

    private fun columnKey(fragment: LpRelaxation, column: Int, epoch: Long): ColumnKey = when {
        fragment.colVarId[column] >= 0 -> ColumnKey.Source(
            if (fragment.colIsBool[column]) CutSourceKind.BOOLEAN else CutSourceKind.INTEGER, fragment.colVarId[column],
        )
        fragment.colRealId[column] >= 0 -> ColumnKey.Source(
            CutSourceKind.REAL, fragment.colRealId[column], fragment.colRealSign[column],
        )
        fragment.colPresence[column] != null -> ColumnKey.Defined(requireNotNull(fragment.colPresence[column]))
        else -> ColumnKey.Anonymous(epoch, column)
    }

    fun liveBounds(domains: RelaxationDomains): List<ExactLpBounds> = liveBounds(columns, domains)

    private fun liveBounds(
        columns: List<Column>,
        domains: RelaxationDomains,
    ): List<ExactLpBounds> = columns.map { column ->
        when {
            column.variable >= 0 && column.boolean -> {
                val pin = domains.boolValue(column.variable)
                column.bounds(if (pin == true) 1L else 0L, if (pin == false) 0L else 1L)
            }
            column.variable >= 0 -> {
                val domain = domains.intDomain(column.variable)
                column.bounds(domain.min, domain.max, domains.honorsOpenSides && column.source.bounds.upper == null)
            }
            column.required != null -> {
                val present = column.required.indices.step(2).all {
                    domains.intDomain(column.required[it].toInt()).contains(column.required[it + 1])
                }
                column.bounds(0L, if (present) column.presentUpper else 0L)
            }
            else -> column.source.bounds
        }
    }

    fun relaxation(
        state: LpExactState,
        domains: RelaxationDomains,
        onWork: ((CutSourceWork) -> Unit)? = null,
    ): LpRelaxation = measureCutSourceWork(onWork) { work ->
        require(state.model.n == columns.size)
        val model = requireNotNull(state.ownerWorkingModel())
        work.structural()
        cached?.takeIf { sourceLayout?.catalogGeneration == auxiliarySources.generation }?.let {
            return@measureCutSourceWork it.withModel(model,
                it.sourceMap?.withDomainBounds(model, domains, onWork = work::add))
        }
        cached = null
        val vars = IntArray(columns.size) {
            work.structural()
            columns[it].variable
        }
        val bools = BooleanArray(columns.size) {
            work.structural()
            columns[it].boolean
        }
        val reals = IntArray(columns.size) {
            work.structural()
            columns[it].real
        }
        val signs = IntArray(columns.size) {
            work.structural()
            columns[it].sign
        }
        val integerColumns = IntArray(problem.numIntVars) {
            work.structural()
            -1
        }
        val booleanColumns = IntArray(problem.numBoolVars) {
            work.structural()
            -1
        }
        for (index in columns.indices) {
            work.structural()
            val column = columns[index]
            if (column.variable >= 0) {
                (if (column.boolean) booleanColumns else integerColumns)[column.variable] = index
            }
        }
        val factors = IntArray(state.model.m) {
            work.structural()
            -1
        }
        val indices = (0 until state.rows.size).associateBy {
            work.structural()
            state.rows.row(it).id
        }
        val producers = HashSet<Int>()
        val circuits = ArrayList<CircuitArcModel>()
        val hulls = LinkedHashSet<Int>()
        for (binding in bindings) {
            work.structural()
            if (binding == null) continue
            val fragment = binding.emission.relaxation
            work.structural(binding.columns.size.toLong() + binding.rows.size + fragment.hullFactorIds.size)
            binding.columns.forEach(producers::add)
            for (local in binding.rows.indices) {
                if (local !in fragment.realUpperRows) {
                    factors[requireNotNull(indices[binding.rows[local]])] = fragment.rowFactorIds[local]
                }
            }
            hulls.addAll(fragment.hullFactorIds.toList())
            for (circuit in fragment.circuitArcs) {
                work.structural(circuit.cols.size.toLong())
                circuits.add(CircuitArcModel(
                    circuit.n, circuit.tails, circuit.heads,
                    IntArray(circuit.cols.size) { binding.columns[circuit.cols[it]] },
                ))
            }
        }
        val presence = List(columns.size) {
            work.structural()
            if (it in producers) columns[it].definition else null
        }
        val constant = bindings.firstOrNull {
            work.structural()
            it != null
        }?.emission?.relaxation?.objectiveConstant ?: 0L
        val layout = sourceLayout?.takeIf { it.matches(columns, presence, auxiliarySources.generation, work) }?.map
            ?: cpCutSourceLayout(problem, vars, bools, reals, signs, presence, auxiliarySources, work::add).also {
                sourceLayout = SourceLayout(columns, presence, auxiliarySources.generation, it)
            }
        val sourceMap = layout.bindCpLayout(domains, emptyMap(), work::add,
            boundIdentity = state.boundSnapshotIdentity) { column ->
            model.exactBounds(column) to model.exactShift(column)
        }
        LpRelaxation(
            model, vars, bools, constant,
            integerColumns, booleanColumns, circuits,
            colReq = Array(columns.size) {
                work.structural(1L + (columns[it].required?.size ?: 0))
                columns[it].required?.copyOf()
            },
            colPresentUpper = LongArray(columns.size) {
                work.structural()
                columns[it].presentUpper
            }, hullFactorIds = hulls.toIntArray().also { work.structural(it.size.toLong()) },
            colRealId = reals, colRealSign = signs,
            sourceMap = sourceMap,
            colPresence = presence, rowFactorIds = factors,
            realUpperRows = realDefinitions.entries.associate {
                work.structural()
                requireNotNull(indices[it.value]) to it.key
            },
        ).also { cached = it }
    }

    companion object {
        fun emptyModel(): ExactLpModel = ExactLpModel(
            emptyList(), emptyList(), emptyList(), emptyList(), ExactLpObjective(emptyList()),
        )
    }
}
