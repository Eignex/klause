package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision

internal class FiniteRestartedSibling(
    private val apply: Boolean,
    private val pay: (Long) -> Boolean,
    private val observe: (String) -> Unit,
) {
    internal data class Split(val variable: Int, val floor: Long, val lowerFirst: Boolean) {
        companion object {
            fun of(alternatives: List<SearchDecision>): Split? {
                if (alternatives.size != 2) return null
                val first = alternatives[0]
                val second = alternatives[1]
                val lower = (first as? SearchDecision.IntAtMost ?: second as? SearchDecision.IntAtMost) ?: return null
                val upper = (first as? SearchDecision.IntAtLeast ?: second as? SearchDecision.IntAtLeast) ?: return null
                if (lower.variable != upper.variable || lower.upper == Long.MAX_VALUE ||
                    lower.upper + 1 != upper.lower
                ) return null
                return Split(lower.variable, lower.upper, first === lower)
            }
        }

        fun contains(point: Double): Boolean = point > floor.toDouble() && point < (floor + 1).toDouble()
    }

    private data class Frame(
        val id: Int,
        val split: Split,
        val cutoff: Double,
        val epoch: Int,
        val improvement: Int,
        val work: Long,
        val offeredFrom: Int?,
        var firstCharged: Boolean = false,
    )

    private val live = arrayOfNulls<Frame>(64)
    private val abandoned = arrayOfNulls<Frame>(live.size)
    private var improvement = 0
    private var offeredEpoch = -1

    fun witness() {
        improvement++
    }

    fun opened(
        id: Int,
        depth: Int,
        split: Split,
        cutoff: Double,
        epoch: Int,
        work: Long,
        alternatives: List<SearchDecision>,
    ): List<SearchDecision> {
        if (depth !in live.indices || !cutoff.isFinite() || !pay(16L)) return alternatives
        val earlier = abandoned[depth]
        val offer = earlier != null && earlier.epoch == epoch - 1 && earlier.improvement == improvement &&
            earlier.split == split && earlier.cutoff == cutoff && offeredEpoch != epoch
        val source = if (offer) earlier?.id else null
        live[depth] = Frame(id, split, cutoff, epoch, improvement, work, source)
        if (source == null) return alternatives
        offeredEpoch = epoch
        val reversed = listOf(alternatives[1], alternatives[0])
        observe("offer id=$id from=$source trial=$apply charge=16 epoch=$epoch depth=$depth " +
            "x=${split.variable} floor=${split.floor} lowerFirst=${split.lowerFirst} cutoff=$cutoff")
        return if (apply) reversed else alternatives
    }

    fun child(id: Int, depth: Int, next: Int, disposition: String, work: Long) {
        val frame = live.getOrNull(depth)?.takeIf { it.id == id } ?: return
        when (disposition) {
            "charged" -> if (next == 1) {
                frame.firstCharged = true
                frame.offeredFrom?.let {
                    observe("offer-commit id=$id from=$it trial=$apply work=$work")
                }
            }

            "chronological" -> frame.firstCharged = false

            "restart" -> {
                if (next == 1 && frame.firstCharged && frame.improvement == improvement && pay(8L)) {
                    abandoned[depth] = frame
                    observe("deferred id=$id depth=$depth epoch=${frame.epoch} duration=${work - frame.work}")
                }
                live[depth] = null
            }

            "reset", "model-block", "backjump", "exhausted-frame" -> live[depth] = null
        }
    }
}
