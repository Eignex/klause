package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutInterval
import com.eignex.klause.lp.engine.CutRowKey
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutVector
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.relaxation.CutColumnBinding
import com.eignex.klause.lp.relaxation.CutColumnLayout
import com.eignex.klause.lp.relaxation.CutSourceMap
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.layoutFor
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.OriginCounts
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.linalg.SparseSlices
import kotlin.math.abs
import kotlin.math.sqrt

// Portable entries retain their source proof and are available only while their guards hold in remap's
// context; raw cuts belong to their original column layout and are unavailable after remapping. Eviction
// only loosens a relaxation.
@InternalKlauseApi
class CutPool(
    maxCuts: Int? = null,
    maxConsecutiveInactive: Int? = null,
    private val prepareSources: Boolean = false,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val onPreparationWork: (Long) -> Unit = {},
    private val observe: (CutFamily, String, String) -> Unit = { _, _, _ -> },
    private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    private val tuning: CutTuning = CutTuning.DEFAULT,
) {
    val maxCuts: Int = maxCuts ?: tuning.cutPoolMaxCuts
    private val maxConsecutiveInactive: Int = maxConsecutiveInactive ?: tuning.cutPoolMaxConsecutiveInactive
    private val sourceIntervals = IntervalIndex<ScopedVector>()
    private val activeSourceIntervals = IntervalIndex<ScopedVector>()
    private val rawIntervals = IntervalIndex<RawVector>()
    private val rawGlobals = HashMap<CutRowKey<Int>, Entry>()
    private val portableGlobals = IntervalIndex<CutVector<Int>>()
    private var activeSourcesIndexed = true
    private var portableGlobalsIndexed = false
    private val entries = ArrayList<Entry>()
    private var unexportedGlobalCount = 0
    private val cosineIndex = MutableIntLongMap()
    private var columnLayout: CutColumnLayout? = null
    private var projectionCandidates = 0
    var preparationStorageUnits: Long = 0L
        private set

    private class Entry(
        var cut: Cut?,
        var source: SourceCut? = null,
        // The source a shared cut was imported from, or `NO_ORIGIN` for one derived here.
        val origin: Int = NO_ORIGIN,
        var activity: Double = 0.0,
        var inactiveCount: Int = 0,
    ) {
        var mappedOnce = false
        var exported = false
        var preparation: SourceCutPreparation? = null
    }

    private data class ScopedVector(val scope: SourceCutScope, val vector: CutVector<CutSource>)
    private data class RawVector(val global: Boolean, val vector: CutVector<Int>)

    private class IntervalIndex<K> {
        private val intervals = HashMap<K, CutInterval>()

        fun implies(key: K, candidate: CutInterval): Boolean {
            val retained = intervals[key] ?: return false
            return candidate.contains(retained)
        }

        fun add(key: K, interval: CutInterval) {
            intervals[key] = intervals[key]?.intersect(interval) ?: interval
        }

        fun clear() = intervals.clear()
    }

    private data class ScoredCut(val cut: Cut, val norm: Double, val score: Double, val origin: Int)

    // Selections of imported cuts, by the source each came from.
    private val importUses = OriginCounts()

    val size: Int get() = entries.size

    fun add(cut: Cut, origin: Int = NO_ORIGIN): Boolean {
        val proof = cut.provenance
        val row = proof?.conclusion
        val source = if (row != null && cut.global == proof.global) {
            SourceCut(row.expression, row.relation, row.rhs, proof, cut.family)
        } else {
            null
        }
        return store(cut, source, origin)
    }

    fun add(cut: Cut, relaxation: LpRelaxation, origin: Int = NO_ORIGIN): Boolean =
        when (val mapped = SourceCut.fromCut(cut, relaxation)) {
            is CutMapping.Mapped -> add(mapped.value, checkNotNull(relaxation.sourceMap), origin)

            is CutMapping.Declined -> {
                observe(cut.family, "VERIFICATION", mapped.reason.name)
                val unscoped = cut.provenance == null && cut.tableau == null && cut.global
                if (unscoped && mapped.reason == CutMappingDecline.MISSING_SOURCE) add(cut, origin) else false
            }
        }

    fun add(cut: SourceCut, map: CutSourceMap, origin: Int = NO_ORIGIN): Boolean {
        if (cut.provenance.model !== map.model) {
            observe(cut.family, "VERIFICATION", CutMappingDecline.MODEL_SCOPE.name)
            return false
        }
        return store(cut.toCut(map).orNull(), cut, origin)
    }

    private fun store(cut: Cut?, source: SourceCut?, origin: Int): Boolean {
        val family = source?.family ?: checkNotNull(cut).family
        if (implied(cut, source)) {
            observe(family, "ADMISSION", "DUPLICATE")
            return false
        }
        if (source != null && cut?.global == true && rawGlobals.isNotEmpty()) {
            val raw = rawGlobals.remove(cut.intervalKey)
            if (raw != null) {
                // The indexed global interval is unchanged by replacing its layout-only witness.
                raw.source = source
                raw.cut = cut
                raw.exported = false
                index(raw)
                if (isPendingExport(raw)) unexportedGlobalCount++
                return false
            }
        }
        val entry = Entry(cut, source, origin)
        entries.add(entry)
        index(entry)
        if (isPendingExport(entry)) unexportedGlobalCount++
        observe(family, "ADMISSION", if (cut == null) "DORMANT" else "ADMITTED")
        return true
    }

    private fun implied(cut: Cut?, source: SourceCut?): Boolean {
        if (source != null) {
            val key = source.intervalKey
            val index = if (cut == null) sourceIntervals else activeSourceIndex()
            return index.implies(ScopedVector(key.scope, key.row.vector), key.row.interval)
        }
        val raw = checkNotNull(cut)
        val key = raw.intervalKey
        return rawIntervals.implies(RawVector(raw.global, key.vector), key.interval) ||
            (raw.global && portableGlobalIndex().implies(key.vector, key.interval))
    }

    private fun activeSourceIndex(): IntervalIndex<ScopedVector> {
        if (!activeSourcesIndexed) {
            for (entry in entries) {
                val key = entry.source?.intervalKey ?: continue
                if (entry.cut != null) activeSourceIntervals.add(ScopedVector(key.scope, key.row.vector),
                    key.row.interval)
            }
            activeSourcesIndexed = true
        }
        return activeSourceIntervals
    }

    private fun portableGlobalIndex(): IntervalIndex<CutVector<Int>> {
        if (!portableGlobalsIndexed) {
            for (entry in entries) {
                if (entry.source == null || entry.cut?.global != true) continue
                val projected = checkNotNull(entry.cut).intervalKey
                portableGlobals.add(projected.vector, projected.interval)
            }
            portableGlobalsIndexed = true
        }
        return portableGlobals
    }

    private fun index(entry: Entry) {
        val source = entry.source
        val cut = entry.cut
        if (source != null) {
            val key = source.intervalKey
            val vector = ScopedVector(key.scope, key.row.vector)
            sourceIntervals.add(vector, key.row.interval)
            if (activeSourcesIndexed && cut != null) activeSourceIntervals.add(vector, key.row.interval)
            if (portableGlobalsIndexed && cut?.global == true) {
                val projected = cut.intervalKey
                portableGlobals.add(projected.vector, projected.interval)
            }
        } else if (cut != null) {
            val key = cut.intervalKey
            rawIntervals.add(RawVector(cut.global, key.vector), key.interval)
            if (cut.global) rawGlobals[key] = entry
        }
    }

    fun remap(map: CutSourceMap): Map<CutMappingDecline, Int> {
        val declines = HashMap<CutMappingDecline, Int>()
        val columns = bindColumns(map)
        for (entry in entries) {
            val wasActive = entry.cut != null
            val mapped = remapEntry(entry, map, columns)
            entry.cut = mapped?.orNull()
            val family = entry.source?.family ?: CutFamily.UNSPECIFIED
            observe(family, "REMAP", when (mapped) {
                null -> "CANCELLED"
                is CutMapping.Declined -> mapped.reason.name
                is CutMapping.Mapped -> "MAPPED"
            })
            if (wasActive && entry.cut == null) observe(family, "RETRACTION", "UNAVAILABLE")
            if (!wasActive && entry.cut != null) observe(family, "RETRACTION", "REACTIVATED")
            if (mapped is CutMapping.Declined) declines[mapped.reason] = (declines[mapped.reason] ?: 0) + 1
        }
        entries.removeAll { it.source == null }
        rawIntervals.clear()
        rawGlobals.clear()
        invalidateProjections()
        return declines.toMap()
    }

    private fun bindColumns(map: CutSourceMap): CutColumnBinding? {
        if (!prepareSources || projectionCandidates == 0 || cancellation()) return null
        columnLayout?.let { previous ->
            val bound = previous.bind(map, cancellation, onPreparationWork)
            if (bound != null || cancellation()) return bound
            for (entry in entries) {
                val prepared = entry.preparation ?: continue
                if (!prepared.projection) continue
                onPreparationWork(1L)
                val input = prepared.withoutProjection()
                preparationStorageUnits += input.storageUnits - prepared.storageUnits
                entry.preparation = input
                observe(entry.source?.family ?: CutFamily.UNSPECIFIED, "PROJECTION", "INVALIDATED")
            }
            releaseColumnLayout()
            return null
        }
        val maxPreparationUnits = tuning.cutPoolMaxPreparationUnits
        val bound = CutColumnLayout.capture(
            map,
            maxPreparationUnits - preparationStorageUnits,
            cancellation,
            onPreparationWork,
        ) ?: return null
        val layout = requireNotNull(bound.layoutFor(map))
        if (layout.storageUnits > maxPreparationUnits - preparationStorageUnits || cancellation()) {
            return null
        }
        columnLayout = layout
        preparationStorageUnits += layout.storageUnits
        observe(CutFamily.UNSPECIFIED, "PROJECTION_LAYOUT", "RETAINED")
        return bound
    }

    private fun remapEntry(entry: Entry, map: CutSourceMap, columns: CutColumnBinding?): CutMapping<Cut>? {
        val source = entry.source ?: return CutMapping.Declined(CutMappingDecline.MISSING_PROVENANCE)
        if (prepareSources && cancellation()) return null
        val prepared = entry.preparation
        if (prepared != null) {
            onPreparationWork(1L)
            if (cancellation()) return null
        }
        val upgrade = columns != null && prepared?.supportsProjection == true && !prepared.projection
        val units = if (upgrade) source.projectedPreparationUnits else SourceCutPreparation.STORAGE_UNITS
        val eligible = prepareSources && entry.mappedOnce && (prepared == null || upgrade)
        val room = units <= tuning.cutPoolMaxPreparationUnits - preparationStorageUnits + (prepared?.storageUnits ?: 0L)
        val capture: ((SourceCutPreparation) -> Unit)? = if (eligible && room && source.preparationExtent >= units) {
            { next -> retainPreparation(entry, prepared, next) }
        } else null
        val binding = if (prepared?.projection == true || upgrade) columns else null
        val result = source.toCut(map, preparation = prepared, onPrepared = capture, columnBinding = binding)
        if (prepareSources && cancellation()) return null
        if (result is CutMapping.Mapped) {
            entry.mappedOnce = true
            if (prepared != null) {
                observe(source.family, if (prepared.projection) "PROJECTION" else "PREPARATION", "REUSED")
            }
        }
        return result
    }

    private fun retainPreparation(entry: Entry, previous: SourceCutPreparation?, next: SourceCutPreparation) {
        val family = entry.source?.family ?: CutFamily.UNSPECIFIED
        onPreparationWork(next.storageUnits)
        if (previous != null) onPreparationWork(1L)
        val available = tuning.cutPoolMaxPreparationUnits - preparationStorageUnits + (previous?.storageUnits ?: 0L)
        if (cancellation() || next.storageUnits > available) {
            observe(family, if (next.projection) "PROJECTION" else "PREPARATION", "CANCELLED")
            return
        }
        if (previous == null) {
            if (next.supportsProjection) projectionCandidates++
        } else {
            preparationStorageUnits -= previous.storageUnits
            observe(family, if (previous.projection) "PROJECTION" else "PREPARATION", "RETIRED")
        }
        entry.preparation = next
        preparationStorageUnits += next.storageUnits
        observe(family, if (next.projection) "PROJECTION" else "PREPARATION", "RETAINED")
    }

    private fun releasePreparation(entry: Entry) {
        val prepared = entry.preparation ?: return
        onPreparationWork(1L)
        preparationStorageUnits -= prepared.storageUnits
        entry.preparation = null
        if (prepared.supportsProjection) projectionCandidates--
        observe(entry.source?.family ?: CutFamily.UNSPECIFIED,
            if (prepared.projection) "PROJECTION" else "PREPARATION", "RETIRED")
        if (projectionCandidates == 0) releaseColumnLayout()
    }

    private fun releaseColumnLayout() {
        val layout = columnLayout ?: return
        onPreparationWork(1L)
        preparationStorageUnits -= layout.storageUnits
        columnLayout = null
        observe(CutFamily.UNSPECIFIED, "PROJECTION_LAYOUT", "RETIRED")
    }

    private fun isPendingExport(entry: Entry): Boolean =
        !entry.exported && entry.origin == NO_ORIGIN && entry.source?.provenance?.global == true

    fun exportGlobalCuts(): List<SharedCut> = entries.mapNotNull { entry ->
        entry.source?.takeIf { it.provenance.global }?.let { SharedCut(it) }
    }

    fun drainNewGlobalCuts(): List<SharedCut> {
        if (unexportedGlobalCount == 0) return emptyList()
        val exported = ArrayList<SharedCut>(unexportedGlobalCount)
        for (entry in entries) {
            if (!isPendingExport(entry)) continue
            entry.exported = true
            exported.add(SharedCut(checkNotNull(entry.source)))
        }
        unexportedGlobalCount = 0
        return exported
    }

    fun addAll(cuts: Iterable<Cut>): Int {
        var added = 0
        for (c in cuts) if (add(c)) added++
        return added
    }

    fun cuts(): List<Cut> = entries.mapNotNull { it.cut }

    fun constantContradiction(): Cut? = entries.firstNotNullOfOrNull { entry ->
        entry.cut?.takeIf { it.terms.size == 0 && efficacy(it, emptyDoubleArray(), 0.0) > 0.0 }
    }

    fun observe(primal: DoubleArray) {
        for (entry in entries) {
            val cut = entry.cut ?: continue
            val active = abs(cut.rhs - activity(cut, primal)) <= cutActiveTolerance(feasibilityTolerance)
            observe(cut.family, "AGING", if (active) "TIGHT" else "SLACK")
            entry.activity *= tuning.cutActivityDecay
            if (active) {
                entry.activity += 1.0
                entry.inactiveCount = 0
            } else {
                entry.inactiveCount++
            }
        }
        val retired = entries.removeAll {
            (it.inactiveCount >= maxConsecutiveInactive).also { retired ->
                if (retired) {
                    if (isPendingExport(it)) unexportedGlobalCount--
                    releasePreparation(it)
                    observe(it.source?.family ?: it.cut?.family ?: CutFamily.UNSPECIFIED,
                        "RETIREMENT", "INACTIVE")
                }
            }
        }
        if (retired) rebuildIndices()
    }

    // The stable sort lets insertion order break activity ties.
    fun retainMostActive(limit: Int = maxCuts) {
        if (entries.size <= limit) return
        entries.sortByDescending { it.activity }
        while (entries.size > limit) {
            val entry = entries.removeAt(entries.size - 1)
            if (isPendingExport(entry)) unexportedGlobalCount--
            releasePreparation(entry)
            observe(entry.source?.family ?: entry.cut?.family ?: CutFamily.UNSPECIFIED, "RETIREMENT", "CAPACITY")
        }
        rebuildIndices()
    }

    private fun rebuildIndices() {
        sourceIntervals.clear()
        rawIntervals.clear()
        rawGlobals.clear()
        invalidateProjections()
        for (entry in entries) index(entry)
    }

    private fun invalidateProjections() {
        activeSourceIntervals.clear()
        portableGlobals.clear()
        activeSourcesIndexed = false
        portableGlobalsIndexed = false
    }

    private fun activity(cut: Cut, values: DoubleArray): Double {
        var sum = 0.0
        for (k in 0 until cut.terms.size) {
            val col = cut.terms.columnAt(k)
            if (col in values.indices) sum += cut.terms.coefficientAt(k) * values[col]
        }
        return sum
    }

    // Score is efficacy plus objective parallelism (Achterberg, "Constraint Integer Programming", PhD thesis,
    // TU Berlin 2007, https://nbn-resolving.org/urn:nbn:de:kobv:83-opus-16117); greedy selection then skips
    // cuts near-parallel to one already chosen. Selecting a subset of the pool only loosens the bound.
    fun select(
        primal: DoubleArray,
        objective: DoubleArray,
        max: Int,
        minEfficacy: Double = minCutEfficacy(feasibilityTolerance, tuning.minCutEfficacy),
        minOrthogonality: Double = tuning.cutPoolMinOrthogonality,
    ): List<Cut> {
        if (max <= 0) return emptyList()
        val objectiveNorm = l2(objective)
        val scored = entries.mapNotNull { entry ->
            val cut = entry.cut ?: return@mapNotNull null
            val norm = l2(cut)
            val efficacy = efficacy(cut, primal, norm)
            observe(cut.family, "SELECTION", if (efficacy < minEfficacy) "LOW_EFFICACY" else "ELIGIBLE")
            if (efficacy < minEfficacy) {
                null
            } else {
                val score = efficacy + objectiveParallelism(cut, objective, norm, objectiveNorm)
                ScoredCut(cut, norm, score, entry.origin)
            }
        }.sortedByDescending { it.score }
        val selected = selectNonparallelCuts(scored, max, 1.0 - minOrthogonality, cosine = ::cosine)
        for (s in selected) {
            importUses.note(s.origin)
            observe(s.cut.family, "SELECTION", "SELECTED")
        }
        return selected.map { it.cut }
    }

    private fun objectiveParallelism(
        cut: Cut,
        objective: DoubleArray,
        cutNorm: Double,
        objectiveNorm: Double,
    ): Double {
        if (cutNorm == 0.0 || objectiveNorm == 0.0 || !cutNorm.isFinite() || !objectiveNorm.isFinite()) return 0.0
        return abs(activity(cut, objective)) / (cutNorm * objectiveNorm)
    }

    private fun efficacy(cut: Cut, primal: DoubleArray, norm: Double): Double {
        val lhs = activity(cut, primal)
        val violation = when (cut.rel) {
            Relation.GE -> cut.rhs - lhs

            Relation.LE -> lhs - cut.rhs

            Relation.EQ -> abs(lhs - cut.rhs)
        }
        if (violation <= 0.0) return 0.0
        // A violated constant row certifies infeasibility independently of the point's coordinates.
        return if (norm > 0.0) violation / norm else Double.POSITIVE_INFINITY
    }

    private fun l2(cut: Cut): Double {
        var s = 0.0
        for (index in 0 until cut.terms.size) {
            val coefficient = cut.terms.coefficientAt(index).toDouble()
            s += coefficient * coefficient
        }
        return sqrt(s)
    }

    private fun l2(values: DoubleArray): Double = SparseSlices.nrm2(values)

    private fun cosine(a: ScoredCut, b: ScoredCut): Double {
        val na = a.norm
        val nb = b.norm
        if (na == 0.0 || nb == 0.0) return 0.0
        val bIndex = cosineIndex
        bIndex.clear()
        val bTerms = b.cut.terms
        for (k in 0 until bTerms.size) bIndex.put(bTerms.columnAt(k), bTerms.coefficientAt(k))
        val aTerms = a.cut.terms
        var dot = 0.0
        for (k in 0 until aTerms.size) {
            val column = aTerms.columnAt(k)
            if (!bIndex.containsKey(column)) continue
            val bc = bIndex.getOrDefault(column, 0L)
            dot += aTerms.coefficientAt(k).toDouble() * bc.toDouble()
        }
        return abs(dot) / (na * nb)
    }

    fun drainImportUses(action: (origin: Int, uses: Long) -> Unit) = importUses.drain(action)

    internal companion object {
        const val NO_ORIGIN: Int = -1
    }
}
