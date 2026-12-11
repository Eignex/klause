package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction

internal class PointActivityLocality {
    private class Snapshot(
        val state: LpExactState,
        val query: Int,
        val rhs: List<BigFraction>,
        val origins: List<BigFraction>,
        val bounds: List<ExactLpBounds>,
        val coordinates: List<BigFraction>,
    )

    private var sequence = 0
    private var previous: Snapshot? = null

    fun open(state: LpExactState): Query = Query(state, ++sequence)

    fun clear() {
        previous = null
    }

    inner class Query(private val state: LpExactState, private val sequence: Int) {
        private var checks = 0

        fun observe(
            authority: ReconstructionAuthority,
            candidate: List<BigFraction>,
            elapsed: Long,
            accepted: Boolean,
            rejection: LpPointRejection?,
        ) {
            val prior = previous
            val comparable = prior != null && state.sameMatrix(prior.state) &&
                candidate.size == prior.coordinates.size && authority.rhs == prior.rhs &&
                authority.origins == prior.origins && authority.bounds.size == prior.bounds.size
            var foldEntries = 0L
            var changedCoordinates = 0
            var deltaEntries = 0L
            val touchedRows = BooleanArray(authority.m)
            for (column in candidate.indices) {
                val entries = authority.matrix[column]
                if (!candidate[column].isZero) foldEntries += entries.size
                if (comparable && candidate[column] != checkNotNull(prior).coordinates[column]) {
                    changedCoordinates++
                    deltaEntries += entries.size
                    for ((row, _) in entries) touchedRows[row] = true
                }
            }
            val changedBounds = if (comparable) {
                authority.bounds.indices.count { column ->
                    val old = checkNotNull(prior).bounds[column]
                    val current = authority.bounds[column]
                    !sameSide(old.lower, current.lower) || !sameSide(old.upper, current.upper)
                }
            } else -1
            println(
                "POINT_ACTIVITY owner=${this@PointActivityLocality.hashCode()} query=$sequence check=${++checks} " +
                    "priorQuery=${prior?.query ?: -1} n=${authority.n} m=${authority.m} " +
                    "sameMatrixOriginRhs=$comparable changedColumns=${if (comparable) changedCoordinates else -1} " +
                    "deltaEntries=${if (comparable) deltaEntries else -1} changedRows=${touchedRows.count { it }} " +
                    "changedBounds=$changedBounds foldEntries=$foldEntries activityNs=$elapsed " +
                    "accepted=$accepted rejection=${rejection?.name ?: "NONE"}",
            )
            if (accepted) {
                previous = Snapshot(state, sequence, authority.rhs, authority.origins, authority.bounds, candidate.toList())
            }
        }

        private fun sameSide(left: ExactLpSide?, right: ExactLpSide?): Boolean =
            left?.number?.value == right?.number?.value && left?.strict == right?.strict
    }
}
