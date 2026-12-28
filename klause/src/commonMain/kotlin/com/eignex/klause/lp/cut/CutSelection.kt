package com.eignex.klause.lp.cut

import kotlin.math.sqrt

internal fun <T> selectNonparallelCuts(
    candidates: List<T>,
    maximum: Int,
    maximumCosine: Double,
    forced: List<T> = emptyList(),
    cosine: (T, T) -> Double,
): List<T> {
    if (maximum <= 0) return emptyList()
    val selected = ArrayList<T>()
    for (candidate in candidates) {
        if (selected.size >= maximum) break
        if (forced.none { cosine(it, candidate) > maximumCosine } &&
            selected.none { cosine(it, candidate) > maximumCosine }) selected += candidate
    }
    return selected
}

// The cosine between two rows whose columns ascend; 0 when either row is zero.
internal inline fun sparseCosine(
    aColumns: IntArray,
    bColumns: IntArray,
    aCoefficient: (Int) -> Double,
    bCoefficient: (Int) -> Double,
): Double {
    var normA = 0.0
    var normB = 0.0
    for (k in aColumns.indices) normA += aCoefficient(k) * aCoefficient(k)
    for (k in bColumns.indices) normB += bCoefficient(k) * bCoefficient(k)
    val denominator = sqrt(normA * normB)
    if (denominator <= 0.0) return 0.0
    var i = 0
    var j = 0
    var dot = 0.0
    while (i < aColumns.size && j < bColumns.size) {
        when {
            aColumns[i] < bColumns[j] -> i++
            bColumns[j] < aColumns[i] -> j++
            else -> dot += aCoefficient(i++) * bCoefficient(j++)
        }
    }
    return dot / denominator
}
