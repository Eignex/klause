package com.eignex.klause.localsearch

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

internal class RepairChainDegrees {
    private val baseline = MutableIntIntMap()
    private val touched = IntArrayList()

    fun clear() {
        touched.forEach { baseline.remove(it) }
        touched.clear()
    }

    fun record(fid: Int, degree: Int) {
        if (baseline.containsKey(fid)) return
        baseline.put(fid, degree)
        touched.add(fid)
    }

    // A wide walk must not make every subsequent clear and scan pay for its table capacity.
    fun worstRegressed(degrees: IntArray, weights: DoubleArray): Int {
        var worst = -1
        var worstScore = 0.0
        touched.forEach { fid ->
            val increase = degrees[fid] - baseline.getOrDefault(fid, degrees[fid])
            if (increase > 0) {
                val score = weights[fid] * increase
                if (score > worstScore) {
                    worstScore = score
                    worst = fid
                }
            }
        }
        return worst
    }
}
