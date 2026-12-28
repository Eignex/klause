package com.eignex.klause.propagation

import com.eignex.klause.util.ContiguousColumnPromotion
import com.eignex.klause.util.PagedByteColumn
import com.eignex.util.collections.Bits

internal class BooleanAssignments private constructor(
    private var assigned: Bits,
    private var values: Bits,
    val nativeTruth: PagedByteColumn?,
) {
    constructor(size: Int, mirror: Boolean, promotion: ContiguousColumnPromotion?) : this(
        Bits(size),
        Bits(size),
        if (mirror) PagedByteColumn(size, promotion) else null,
    )

    var assignedCount: Int = 0
        private set

    fun grow(newSize: Int) {
        if (newSize > assigned.size) {
            val nextCap = maxOf(newSize, assigned.size * 2)
            val nextAssigned = Bits(nextCap)
            val nextValues = Bits(nextCap)
            val oldValues = values
            assigned.forEachSet { v ->
                nextAssigned.set(v)
                if (oldValues.get(v)) nextValues.set(v)
            }
            assigned = nextAssigned
            values = nextValues
        }
        nativeTruth?.grow(newSize)
    }

    fun assignedAt(v: Int): Boolean = assigned.get(v)

    fun valueAt(v: Int): Boolean = values.get(v)

    operator fun get(v: Int): Boolean? = if (assigned.get(v)) values.get(v) else null

    fun writeDirect(v: Int, value: Boolean?) {
        if (value == null) clear(v) else assign(v, value)
    }

    fun assign(v: Int, value: Boolean) {
        if (value) values.set(v) else values.clear(v)
        if (!assigned.get(v)) {
            assigned.set(v)
            assignedCount++
        }
        nativeTruth?.set(v, (if (value) 2 else 1).toByte())
    }

    fun clear(v: Int) {
        if (assigned.get(v)) {
            assigned.clear(v)
            assignedCount--
        }
        nativeTruth?.set(v, 0)
    }

    inline fun forEachAssigned(action: (Int, Boolean) -> Unit) {
        val bits = values
        assigned.forEachSet { v -> action(v, bits.get(v)) }
    }

    // Export borrows just the packed bits after the root fixpoint, releasing the native mirror.
    fun rootPins(): RootPins = RootPins(assigned, values)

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
