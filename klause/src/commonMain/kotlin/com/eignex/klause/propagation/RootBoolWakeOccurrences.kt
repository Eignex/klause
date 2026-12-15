package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem

private const val BLOCK_SHIFT = 18
private const val BLOCK_SIZE = 1 shl BLOCK_SHIFT
private const val BLOCK_MASK = BLOCK_SIZE - 1
private const val PAYLOAD_BITS = 7
private const val CONTINUATION = 1 shl PAYLOAD_BITS
private const val PAYLOAD = CONTINUATION - 1

// Sorted factor IDs admit unsigned deltas, including zero for a repeated occurrence.
internal class RootBoolWakeOccurrences private constructor(
    private val ends: LongArray,
    private val blocks: Array<ByteArray>,
) {
    inline fun forEach(variable: Int, wake: (Int) -> Unit) {
        val end = ends[variable]
        var position = if (variable == 0) 0L else ends[variable - 1]
        var fid = 0
        while (position < end) {
            var delta = 0
            var shift = 0
            do {
                val byte = blocks[(position ushr BLOCK_SHIFT).toInt()][position.toInt() and BLOCK_MASK].toInt()
                position++
                delta = delta or ((byte and PAYLOAD) shl shift)
                shift += PAYLOAD_BITS
            } while (byte < 0)
            fid += delta
            wake(fid)
        }
    }

    companion object {
        fun build(problem: Problem, propagators: Array<out Propagator>): RootBoolWakeOccurrences {
            val offsets = LongArray(problem.numBoolVars)
            val previous = IntArray(problem.numBoolVars)
            forEachOccurrence(problem, propagators) { variable, fid ->
                val delta = fid - previous[variable]
                val bits = Int.SIZE_BITS - (delta or 1).countLeadingZeroBits()
                offsets[variable] += ((bits + PAYLOAD_BITS - 1) / PAYLOAD_BITS).toLong()
                previous[variable] = fid
            }
            // Reuse the byte counts as write cursors. The second pass leaves the exclusive ends.
            var total = 0L
            for (variable in offsets.indices) {
                val bytes = offsets[variable]
                offsets[variable] = total
                total += bytes
            }
            val blockCount = (total + BLOCK_MASK) ushr BLOCK_SHIFT
            check(blockCount <= Int.MAX_VALUE)
            val blocks = Array(blockCount.toInt()) { block ->
                ByteArray(minOf(BLOCK_SIZE.toLong(), total - (block.toLong() shl BLOCK_SHIFT)).toInt())
            }
            previous.fill(0)
            forEachOccurrence(problem, propagators) { variable, fid ->
                var delta = fid - previous[variable]
                var position = offsets[variable]
                while (delta >= CONTINUATION) {
                    blocks[(position ushr BLOCK_SHIFT).toInt()][position.toInt() and BLOCK_MASK] =
                        ((delta and PAYLOAD) or CONTINUATION).toByte()
                    position++
                    delta = delta ushr PAYLOAD_BITS
                }
                blocks[(position ushr BLOCK_SHIFT).toInt()][position.toInt() and BLOCK_MASK] = delta.toByte()
                offsets[variable] = position + 1
                previous[variable] = fid
            }
            return RootBoolWakeOccurrences(offsets, blocks)
        }

        private inline fun forEachOccurrence(
            problem: Problem,
            propagators: Array<out Propagator>,
            visit: (variable: Int, fid: Int) -> Unit,
        ) {
            for (fid in propagators.indices) {
                val propagator = propagators[fid]
                if (propagator === NoPropagator || propagator.initialBoolWatchers != null) continue
                for (variable in problem.factors[fid].boolVars) visit(variable, fid)
            }
        }
    }
}
