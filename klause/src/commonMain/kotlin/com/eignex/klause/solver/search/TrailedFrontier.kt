package com.eignex.klause.solver.search

internal enum class TrailAdvance {
    Expanded,
    Paused,
    Cancelled,
    Exhausted,
    Budget,
}

// Each frame owns the untried siblings at one level. A suspended check keeps the pushed level,
// whereas an interrupted assertion is retracted and must claim the same alternative again.
internal class TrailedFrontier(private val session: SearchSession) {
    internal class Frame(val level: Int, val decisions: List<SearchDecision>, var next: Int = 0)

    private val frames = ArrayList<Frame>()
    private var unfinished: SearchDecision? = null

    val empty: Boolean get() = frames.isEmpty()
    val checking: Boolean get() = unfinished != null

    fun split(decisions: List<SearchDecision>) {
        frames += Frame(session.decisionLevel, decisions)
    }

    inline fun advance(
        fresh: Boolean,
        before: (resuming: Boolean) -> TrailAdvance?,
        enter: (SearchDecision, level: Int, resuming: Boolean) -> TrailAdvance?,
    ): TrailAdvance {
        while (frames.isNotEmpty()) {
            val frame = frames.last()
            if (!fresh && !checking && session.decisionLevel > frame.level) session.popTo(frame.level)
            while (checking || frame.next < frame.decisions.size) {
                val pending = unfinished
                before(pending != null)?.let { return it }
                val level = if (pending == null) session.decisionLevel else frame.level
                val decision = pending ?: frame.decisions[frame.next++]
                unfinished = null
                val result = enter(decision, level, pending != null)
                when (result) {
                    TrailAdvance.Paused -> unfinished = decision
                    TrailAdvance.Cancelled -> frame.next--
                    TrailAdvance.Expanded, TrailAdvance.Budget -> Unit
                    TrailAdvance.Exhausted -> break
                    null -> {
                        if (frames.lastOrNull() !== frame) break
                        continue
                    }
                }
                return result
            }
            if (frames.lastOrNull() === frame) frames.removeLast()
            if (fresh) break
        }
        return TrailAdvance.Exhausted
    }

    fun backjump(target: Int) {
        session.popTo(target)
        while (frames.isNotEmpty() && frames.last().level >= target) frames.removeLast()
    }

    fun retainBooleanRoot(literal: Int, root: Int): Boolean {
        val frame = frames.firstOrNull() ?: return false
        if (frame.level != root || session.decisionLevel <= frame.level || frame.decisions.size != 2) return false
        val selected = frame.decisions.getOrNull(frame.next - 1) as? SearchDecision.Bool ?: return false
        val opposite = frame.decisions.getOrNull(2 - frame.next) as? SearchDecision.Bool ?: return false
        if (selected.literal != literal || opposite.literal != (literal xor 1) ||
            session.boolValue(literal ushr 1) != (literal and 1 == 0)) return false
        // The peer owns the complementary region; descendant frames and their charged work stay here.
        frames.removeAt(0)
        return true
    }

    fun clear() {
        frames.clear()
        unfinished = null
    }
}
