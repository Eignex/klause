package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The session owns the stable slots. Integer lists keep insertion order, and a dropped slot is skipped.
internal class PresolveOccurrenceIndex(
    numIntVars: Int,
    private val numBoolVars: Int,
    private val factors: List<Factor?>,
    initialIntegers: SharedIntOccurrence? = null,
    visit: (() -> Unit)? = null,
) {
    private val intRows: Array<IntArrayList?> = arrayOfNulls(numIntVars)
    private var rootOffsets = initialIntegers?.offsets
    private var rootSlots = initialIntegers?.flat
    private var initialOrder = initialIntegers != null
    private var denseInt: SharedIntOccurrence? = null

    // A negative entry is a column whose live degree has not been requested.
    private var intUses: IntArray? = null
    private var boolUses: IntArray? = null
    private var boolRows: BooleanPresolveReaders? = null

    // The slot changes only when its factor changes. Rebuilding the dense order preserves its classification.
    private var classifiedRows: MutableIntObjectMap<Linear?>? = null

    init {
        if (initialIntegers == null) recordLiveRows(visit)
    }

    fun added(id: Int, factor: Factor, visit: (() -> Unit)? = null) {
        addIntRow(id, factor, visit)
        boolRows?.added(id, factor, visit)
        initialOrder = false
        denseInt = null
        boolUses?.let { uses ->
            for (v in factor.boolVars) {
                visit?.invoke()
                uses[v]++
            }
        }
    }

    fun dropped(id: Int, factor: Factor, visit: (() -> Unit)? = null) {
        initialOrder = false
        denseInt = null
        intUses?.let { uses ->
            for (v in factor.intVars) {
                visit?.invoke()
                if (uses[v] >= 0) uses[v]--
            }
        }
        boolUses?.let { uses ->
            for (v in factor.boolVars) {
                visit?.invoke()
                uses[v]--
            }
        }
        classifiedRows?.remove(id)
    }

    fun reseed() {
        intRows.forEach { it?.clear() }
        rootOffsets = null
        rootSlots = null
        initialOrder = false
        denseInt = null
        intUses = null
        boolUses = null
        boolRows = null
        classifiedRows = null
        recordLiveRows()
    }

    private fun recordLiveRows(visit: (() -> Unit)? = null) {
        for (i in factors.indices) {
            visit?.invoke()
            factors[i]?.let { addIntRow(i, it, visit) }
        }
    }

    private fun addIntRow(id: Int, factor: Factor, visit: (() -> Unit)?) {
        val uses = intUses
        for (v in factor.intVars) {
            visit?.invoke()
            (intRows[v] ?: IntArrayList(0).also { intRows[v] = it }).add(id)
            if (uses != null && uses[v] >= 0) uses[v]++
        }
    }

    inline fun forEachIntReader(v: Int, action: (Factor) -> Unit) {
        forEachIntSlot(v) { id ->
            factors[id]?.let(action)
        }
    }

    fun factorAt(id: Int): Factor? = factors[id]

    fun intReaderSlotCount(v: Int): Int {
        val offsets = rootOffsets
        val root = if (offsets == null) 0 else offsets[v + 1] - offsets[v]
        return root + (intRows[v]?.size ?: 0)
    }

    inline fun forEachIntSlot(v: Int, action: (Int) -> Unit) {
        val offsets = rootOffsets
        if (offsets != null) {
            val slots = checkNotNull(rootSlots)
            for (i in offsets[v] until offsets[v + 1]) action(slots[i])
        }
        val appended = intRows[v] ?: return
        for (i in 0 until appended.size) action(appended[i])
    }
    inline fun hasOneIntReader(v: Int, visit: (Long) -> Unit): Boolean {
        denseInt?.let { return it.count(v) == 1 }
        val offsets = rootOffsets
        if (initialOrder && offsets != null) return offsets[v + 1] - offsets[v] == 1
        if (intRows[v] == null && (offsets == null || offsets[v] == offsets[v + 1])) return false
        val uses = intUses ?: run {
            visit(intRows.size.toLong())
            IntArray(intRows.size) { -1 }.also { intUses = it }
        }
        val cached = uses[v]
        if (cached >= 0) return cached == 1
        var live = 0
        forEachIntSlot(v) { id ->
            visit(1L)
            if (factors[id] != null) live++
        }
        uses[v] = live
        return live == 1
    }

    // The returned counts are borrowed for one pass. Factor changes maintain them in place.
    fun booleanUses(): IntArray = checkNotNull(booleanUses(null))

    fun booleanUses(scan: ScanMeter?): IntArray? {
        boolUses?.let { return it }
        if (scan?.visit(numBoolVars.toLong()) == false) return null
        val uses = IntArray(numBoolVars)
        for (factor in factors) {
            if (scan?.visit(1L) == false) return null
            if (factor == null) continue
            for (v in factor.boolVars) {
                if (scan?.visit(1L) == false) return null
                uses[v]++
            }
        }
        if (scan?.check() == false) return null
        return uses.also { boolUses = it }
    }

    fun booleanReaders(): BooleanPresolveReaders? = boolRows

    fun newBooleanReaders(): BooleanPresolveReaders = BooleanPresolveReaders(factors, numBoolVars)

    fun retainBooleanReaders(readers: BooleanPresolveReaders) {
        boolRows = readers
    }

    fun captureBooleanReaders(scan: ScanMeter): BooleanPresolveReaders? {
        boolRows?.let { return it }
        if (!scan.visit(numBoolVars.toLong())) return null
        val readers = newBooleanReaders()
        if (numBoolVars == 0) return readers.also(::retainBooleanReaders)
        for (id in factors.indices) {
            if (!scan.visit(1L)) return null
            val factor = factors[id] ?: continue
            for (v in factor.boolVars) {
                if (!scan.visit(1L)) return null
                readers.record(v, id)
            }
        }
        if (!scan.check()) return null
        return readers.also(::retainBooleanReaders)
    }

    fun retainedIntegerRows(liveFactors: Array<Factor>): IndexedIntegerRows? =
        denseInt?.retainedIntegerRows(liveFactors)

    fun retainedDenseIntegers(liveFactors: Array<Factor>, numIntVars: Int): SharedIntOccurrence? =
        denseInt?.takeIf { it.ownsLayout(liveFactors, numIntVars) }

    // Both the pass input and this dense view visit live slots in stable order.
    fun denseIntegers(liveFactors: Array<Factor>): SharedIntOccurrence =
        checkNotNull(denseIntegers(liveFactors, null))

    fun denseIntegers(liveFactors: Array<Factor>, scan: ScanMeter?): SharedIntOccurrence? {
        denseInt?.let { return it }
        if (initialOrder) {
            return bindDenseView(checkNotNull(rootOffsets), checkNotNull(rootSlots), liveFactors)
        }
        if (scan?.visit(2L * factors.size + intRows.size + 1L + liveFactors.size) == false) return null
        var next = 0
        val denseOf = IntArray(factors.size)
        val stableOf = IntArray(liveFactors.size)
        for (i in factors.indices) {
            if (scan?.visit(1L) == false) return null
            if (factors[i] == null) {
                denseOf[i] = -1
            } else {
                stableOf[next] = i
                denseOf[i] = next++
            }
        }
        val offsets = IntArray(intRows.size + 1)
        for (v in intRows.indices) {
            if (scan?.visit(1L) == false) return null
            var live = 0
            forEachIntSlot(v) { id ->
                if (scan?.visit(1L) == false) return null
                if (denseOf[id] >= 0) live++
            }
            offsets[v + 1] = offsets[v] + live
        }
        if (scan?.visit(offsets.last().toLong()) == false) return null
        val flat = IntArray(offsets.last())
        for (v in intRows.indices) {
            if (scan?.visit(1L) == false) return null
            var cursor = offsets[v]
            forEachIntSlot(v) { id ->
                if (scan?.visit(1L) == false) return null
                val dense = denseOf[id]
                if (dense >= 0) flat[cursor++] = dense
            }
        }
        if (scan?.check() == false) return null
        return bindDenseView(offsets, flat, liveFactors, stableOf)
    }

    private fun bindDenseView(
        offsets: IntArray,
        flat: IntArray,
        liveFactors: Array<Factor>,
        stableOf: IntArray? = null,
    ): SharedIntOccurrence {
        val classified = classifiedRows ?: MutableIntObjectMap<Linear?>().also { classifiedRows = it }
        return SharedIntOccurrence(offsets, flat, liveFactors) { dense, visit ->
            val id = stableOf?.get(dense) ?: dense
            val factor = liveFactors[dense]
            if (classified.containsKey(id)) {
                classified[id]
            } else {
                factor.equivalentLinear(visit)?.takeIf { it.integerConstants != null }.also {
                    if (factors.getOrNull(id) === factor) classified.put(id, it)
                }
            }
        }.also { denseInt = it }
    }
}

internal fun booleanFactorUses(numBoolVars: Int, factors: Iterable<Factor?>): IntArray {
    val uses = IntArray(numBoolVars)
    for (factor in factors) {
        if (factor != null) for (v in factor.boolVars) uses[v]++
    }
    return uses
}
