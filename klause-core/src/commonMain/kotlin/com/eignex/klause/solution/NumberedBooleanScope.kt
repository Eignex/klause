package com.eignex.klause.solution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.hash.splitmix64

@InternalKlauseApi
class NumberedBooleanScope(val layout: BooleanSourceLayout, assumptions: Assumptions) {
    private val pins = assumptions.snapshot()
    private val pinnedTrue: IntArray
    val compact: Assumptions
    val free: Int

    init {
        val columns = IntArrayList()
        val values = BooleanArray(pins.numBools)
        val extra = IntArrayList()
        pins.forEachBool { id, value ->
            val column = layout.column(id)
            if (column >= 0) {
                values[columns.size] = value
                columns.add(column)
            } else if (value) {
                extra.add(id)
            }
        }
        compact = Assumptions(
            columns.toIntArray(), values.copyOf(columns.size), pins.intKeys, pins.intValues, pins.deductions,
        )
        pinnedTrue = extra.toIntArray()
        free = layout.free - (pins.numBools - columns.size)
    }

    fun isFree(id: Int): Boolean = layout.column(id) < 0 && !pins.isFrozenBool(id)

    fun lift(sample: Sample): Sample = sample.inSourceOrder(layout, pinnedTrue)

    // Index the random stream by source id so a single lookup never materializes intervening bits.
    fun draw(sample: Sample, seed: Long): Sample = sample.inSourceOrder(layout, pinnedTrue) { id ->
        !pins.isFrozenBool(id) && splitmix64(seed + id) < 0
    }

    // Increment just the low-order free coordinates reached by the consumer.
    fun enumerate(sample: Sample, cancellation: ExecutionControl): Sequence<Sample> = sequence {
        val ones = IntArrayDeque()
        while (!cancellation()) {
            yield(sample.inSourceOrder(layout, pinnedTrue + ones.toIntArray()))
            var id = 0
            while (id < layout.declared) {
                if (cancellation()) return@sequence
                if (isFree(id)) {
                    if (ones.isEmpty() || ones[0] != id) break
                    ones.removeFirst()
                }
                id++
            }
            if (id == layout.declared) return@sequence
            ones.addFirst(id)
        }
    }
}
