package com.eignex.klause.presolve.structural

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveScan
import com.eignex.util.numbers.subExactOrNull

internal class AffineDistinctGroup(val vars: IntArray, val offsets: LongArray, val sourceRows: IntArray)

internal class AffineDistinctness {
    private val edges = linkedMapOf<Int, MutableMap<Int, MutableMap<Long, MutableList<Int>>>>()

    fun record(row: MatrixRow.LongRow, slot: Int) {
        if (!row.excluded || !row.isUnconditional || row.size != 2 || row.lower == Long.MIN_VALUE) return
        val positive = row.coeffs.indexOf(1L)
        val negative = row.coeffs.indexOf(-1L)
        if (positive < 0 || negative < 0) return
        val first = Term.intVar(row.refs[positive])
        val second = Term.intVar(row.refs[negative])
        val forward = edges.getOrPut(first) { linkedMapOf() }.getOrPut(second) { linkedMapOf() }
        val existing = forward[row.lower]
        if (existing != null) {
            existing.add(slot)
            return
        }
        val sources = arrayListOf(slot)
        forward[row.lower] = sources
        edges.getOrPut(second) { linkedMapOf() }.getOrPut(first) { linkedMapOf() }[-row.lower] = sources
    }

    fun groups(cancellation: PresolveScan): List<AffineDistinctGroup> {
        val result = ArrayList<AffineDistinctGroup>()
        val visited = HashSet<Int>()
        for (root in edges.keys) {
            if (!spend(cancellation)) break
            if (!visited.add(root)) continue
            val component = arrayListOf(root)
            var cursor = 0
            while (cursor < component.size) {
                for (next in edges.getValue(component[cursor++]).keys) {
                    if (!spend(cancellation)) return result
                    if (visited.add(next)) component.add(next)
                }
            }
            if (component.size < 3 || component.any { edges.getValue(it).size != component.size - 1 }) continue
            component.sort()
            val vars = component.toIntArray()
            val anchor = edges.getValue(vars[0])
            val pivot = edges.getValue(vars[1])
            for (seed in anchor.getValue(vars[1]).keys) {
                val offsets = LongArray(vars.size)
                offsets[1] = seed
                var consistent = true
                for (i in 2 until vars.size) {
                    var selected: Long? = null
                    for (offset in anchor.getValue(vars[i]).keys) {
                        if (!spend(cancellation)) return result
                        val difference = subExactOrNull(offset, seed) ?: continue
                        if (difference !in pivot.getValue(vars[i])) continue
                        // Ambiguous triangles need a search; this bounded recognizer declines them.
                        if (selected != null) {
                            selected = null
                            break
                        }
                        selected = offset
                    }
                    if (selected == null) {
                        consistent = false
                        break
                    }
                    offsets[i] = selected
                }
                if (!consistent) continue
                val sourceRows = ArrayList<Int>()
                for (i in vars.indices) {
                    for (j in i + 1 until vars.size) {
                        if (!spend(cancellation)) return result
                        val difference = subExactOrNull(offsets[j], offsets[i])
                        if (difference == null || difference !in edges.getValue(vars[i]).getValue(vars[j])) {
                            consistent = false
                            break
                        }
                        val matches = edges.getValue(vars[i]).getValue(vars[j]).getValue(difference)
                        cancellation.charge(matches.size.toLong())
                        if (cancellation.poll()) return result
                        sourceRows.addAll(matches)
                    }
                    if (!consistent) break
                }
                if (consistent) result.add(AffineDistinctGroup(vars, offsets, sourceRows.toIntArray()))
            }
        }
        return result
    }

    private fun spend(scan: PresolveScan): Boolean {
        scan.charge(1)
        return !scan.poll()
    }
}
