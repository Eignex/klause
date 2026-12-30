package com.eignex.klause.solver.search

import com.eignex.util.collections.DynamicBits

internal enum class TrailAdvance {
    Expanded,
    Paused,
    Cancelled,
    Exhausted,
    Budget,
}

// Each frame owns the untried siblings at one level. An interrupted assertion is retracted and
// must claim the same alternative again.
internal class TrailedFrontier(private val session: SearchSession) {
    internal class Frame(var level: Int, var decisions: List<SearchDecision>, var next: Int = 0) {
        private var completedMask = 0L
        private var completedExtra: DynamicBits? = null

        fun markCompleted(index: Int) {
            if (index < Long.SIZE_BITS) {
                completedMask = completedMask or (1L shl index)
            } else {
                val bits = completedExtra ?: DynamicBits().also { completedExtra = it }
                bits.set(index - Long.SIZE_BITS)
            }
        }

        fun hasCompletedMatching(limit: Int, predicate: (SearchDecision) -> Boolean): Boolean {
            var mask = completedMask
            while (mask != 0L) {
                val index = mask.countTrailingZeroBits()
                if (index < limit && predicate(decisions[index])) return true
                mask = mask and (mask - 1L)
            }
            val extra = completedExtra ?: return false
            for (index in Long.SIZE_BITS until limit) {
                if (extra[index - Long.SIZE_BITS] && predicate(decisions[index])) return true
            }
            return false
        }

        fun reset(level: Int, decisions: List<SearchDecision>) {
            this.level = level
            this.decisions = decisions
            this.next = 0
            completedMask = 0L
            completedExtra?.clear()
        }

        fun clear() {
            decisions = emptyList()
            completedMask = 0L
            completedExtra?.clear()
        }
    }

    private val frames = ArrayList<Frame>()
    private var depth = 0

    val empty: Boolean get() = depth == 0

    fun split(decisions: List<SearchDecision>) {
        if (depth == frames.size) {
            frames += Frame(session.decisionLevel, decisions)
        } else {
            frames[depth].reset(session.decisionLevel, decisions)
        }
        depth++
    }

    private fun discardLast() {
        // Reuse the slot without keeping a discarded branch's alternatives alive.
        frames[--depth].clear()
    }

    inline fun advance(
        fresh: Boolean,
        before: () -> TrailAdvance?,
        enter: (Frame, index: Int, SearchDecision, level: Int) -> TrailAdvance?,
    ): TrailAdvance {
        while (depth > 0) {
            val frame = frames[depth - 1]
            if (!fresh && session.decisionLevel > frame.level) session.popTo(frame.level)
            while (frame.next < frame.decisions.size) {
                before()?.let { return it }
                val level = session.decisionLevel
                val index = frame.next++
                val result = enter(frame, index, frame.decisions[index], level)
                when (result) {
                    TrailAdvance.Cancelled -> frame.next--
                    TrailAdvance.Expanded, TrailAdvance.Paused, TrailAdvance.Budget -> Unit
                    TrailAdvance.Exhausted -> break
                    null -> {
                        if (depth == 0 || frames[depth - 1] !== frame) break
                        continue
                    }
                }
                return result
            }
            if (depth > 0 && frames[depth - 1] === frame) discardLast()
            if (fresh) break
        }
        return TrailAdvance.Exhausted
    }

    fun backjump(target: Int) {
        session.popTo(target)
        while (depth > 0 && frames[depth - 1].level >= target) discardLast()
    }

    fun retainBooleanRoot(literal: Int, root: Int): Boolean {
        if (empty) return false
        val frame = frames.first()
        if (frame.level != root || session.decisionLevel <= frame.level || frame.decisions.size != 2) return false
        val selected = frame.decisions.getOrNull(frame.next - 1) as? SearchDecision.Bool ?: return false
        val opposite = frame.decisions.getOrNull(2 - frame.next) as? SearchDecision.Bool ?: return false
        if (selected.literal != literal || opposite.literal != (literal xor 1) ||
            session.boolValue(literal ushr 1) != (literal and 1 == 0)) return false
        // The peer owns the complementary region; descendant frames and their charged work stay here.
        frames.removeAt(0)
        depth--
        return true
    }

    fun clear() {
        while (depth > 0) discardLast()
    }
}
