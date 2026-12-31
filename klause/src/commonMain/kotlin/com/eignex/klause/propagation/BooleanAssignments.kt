package com.eignex.klause.propagation

import com.eignex.util.collections.Bits
import com.eignex.util.collections.ContiguousColumnPromotion
import com.eignex.util.collections.PagedByteColumn

internal class BooleanAssignments private constructor(
    private var assigned: Bits?,
    private var values: Bits?,
    val nativeTruth: PagedByteColumn?,
    denseTruth: ByteArray? = null,
) {
    internal var denseTruth: ByteArray? = denseTruth
        private set
    constructor(size: Int, mirror: Boolean, promotion: ContiguousColumnPromotion?) : this(
        size,
        mirror,
        if (mirror && promotion != null && promotion.supports(size, Byte.SIZE_BYTES)) ByteArray(size) else null,
        promotion,
    )

    private constructor(
        size: Int,
        mirror: Boolean,
        dense: ByteArray?,
        promotion: ContiguousColumnPromotion?,
    ) : this(
        assigned = if (dense != null) null else Bits(size),
        values = if (dense != null) null else Bits(size),
        nativeTruth = when {
            dense != null -> PagedByteColumn.dense(dense)
            mirror -> PagedByteColumn(size, promotion)
            else -> null
        },
        denseTruth = dense,
    )

    var assignedCount: Int = 0
        private set

    fun grow(newSize: Int) {
        if (denseTruth != null) {
            val truth = checkNotNull(nativeTruth)
            truth.grow(newSize)
            denseTruth = truth.borrowContiguous()
            return
        }
        val curAssigned = checkNotNull(assigned)
        val curValues = checkNotNull(values)
        if (newSize > curAssigned.size) {
            val nextCap = maxOf(newSize, curAssigned.size * 2)
            val nextAssigned = Bits(nextCap)
            val nextValues = Bits(nextCap)
            curAssigned.forEachSet { v ->
                nextAssigned.set(v)
                if (curValues.get(v)) nextValues.set(v)
            }
            assigned = nextAssigned
            values = nextValues
        }
        nativeTruth?.grow(newSize)
    }

    internal fun decrementAssignedCount(delta: Int) {
        assignedCount -= delta
    }

    fun assignedAt(v: Int): Boolean {
        val dense = denseTruth
        return if (dense != null) dense[v] != 0.toByte() else checkNotNull(assigned).get(v)
    }

    fun valueAt(v: Int): Boolean {
        val dense = denseTruth
        return if (dense != null) dense[v] == 2.toByte() else checkNotNull(values).get(v)
    }

    operator fun get(v: Int): Boolean? {
        val dense = denseTruth
        if (dense != null) {
            val code = dense[v].toInt()
            return if (code == 0) null else code == 2
        }
        return if (checkNotNull(assigned).get(v)) checkNotNull(values).get(v) else null
    }

    fun writeDirect(v: Int, value: Boolean?) {
        if (value == null) return clear(v)
        if (!assignedAt(v)) assignedCount++
        store(v, value)
    }

    fun assignFresh(v: Int, value: Boolean) {
        assignedCount++
        store(v, value)
    }

    private fun store(v: Int, value: Boolean) {
        val dense = denseTruth
        if (dense != null) {
            dense[v] = if (value) 2 else 1
            return
        }
        val vals = checkNotNull(values)
        if (value) vals.set(v) else vals.clear(v)
        checkNotNull(assigned).set(v)
        nativeTruth?.set(v, (if (value) 2 else 1).toByte())
    }

    fun clear(v: Int) {
        val dense = denseTruth
        if (dense != null) {
            if (dense[v] != 0.toByte()) {
                dense[v] = 0
                assignedCount--
            }
            return
        }
        val a = checkNotNull(assigned)
        if (a.get(v)) {
            a.clear(v)
            assignedCount--
        }
        nativeTruth?.set(v, 0)
    }

    inline fun forEachAssigned(action: (Int, Boolean) -> Unit) {
        val dense = denseTruth
        if (dense != null) {
            for (v in dense.indices) {
                val code = dense[v].toInt()
                if (code != 0) action(v, code == 2)
            }
            return
        }
        val bits = checkNotNull(values)
        checkNotNull(assigned).forEachSet { v -> action(v, bits.get(v)) }
    }

    // Export borrows just the packed bits after the root fixpoint, releasing the native mirror.
    fun rootPins(): RootPins {
        val dense = denseTruth
        if (dense == null) return RootPins(checkNotNull(assigned), checkNotNull(values))
        val a = Bits(dense.size)
        val vals = Bits(dense.size)
        for (v in dense.indices) {
            val code = dense[v].toInt()
            if (code != 0) {
                a.set(v)
                if (code == 2) vals.set(v)
            }
        }
        return RootPins(a, vals)
    }

    class RootPins(private val assigned: Bits, private val values: Bits) {
        fun count(): Int = assigned.cardinality()

        inline fun forEach(action: (Int, Boolean) -> Unit) {
            val bits = values
            assigned.forEachSet { v -> action(v, bits.get(v)) }
        }
    }

    companion object {
        fun preparation(size: Int, mirror: Boolean): Sequence<BooleanAssignments?> = sequence {
            val assigned = Bits(size)
            yield(null)
            val values = Bits(size)
            yield(BooleanAssignments(assigned, values, if (mirror) PagedByteColumn(size) else null))
        }
    }
}
