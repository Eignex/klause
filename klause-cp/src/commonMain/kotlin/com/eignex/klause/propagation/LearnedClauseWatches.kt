package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ClausePages
import com.eignex.klause.solver.search.LearnedPolicyRows
import com.eignex.klause.solver.search.LearnedRecheckQueue

// A false watch must retract with the deepest premise. Otherwise a backjump can leave it false while
// an unwatched premise becomes open, and assigning that premise again misses a unit.
private inline fun IntArray.deepestWatch(excluded: Int, levelOf: (Int) -> Int): Int {
    var best = -1
    var bestLevel = -1
    for (index in indices) {
        if (index == excluded) continue
        val level = levelOf(this[index])
        if (best < 0 || level > bestLevel) {
            best = index
            bestLevel = level
        }
    }
    return best
}

// Select the first two non-false literals, filling any empty slots with the deepest false premises.
internal inline fun selectTwoWatches(
    literals: IntArray,
    isFalse: (Int) -> Boolean,
    levelOf: (Int) -> Int,
    selected: (first: Int, second: Int, openCount: Int) -> Unit,
) {
    var first = -1
    for (index in literals.indices) {
        if (isFalse(literals[index])) continue
        if (first >= 0) {
            selected(first, index, 2)
            return
        }
        first = index
    }
    val open = if (first < 0) 0 else 1
    if (first < 0) first = literals.deepestWatch(-1, levelOf)
    selected(first, literals.deepestWatch(first, levelOf), open)
}

// Scan at most one turn in two flat spans. A stopped caller can request just the next [count] positions
// before its next poll. The result is a relative index, or -1 when the spans have no replacement.
@Suppress("LongParameterList")
internal inline fun findCircularWatchReplacement(
    literals: IntArray,
    start: Int,
    len: Int,
    watchA: Int,
    watchB: Int,
    scanStart: Int,
    count: Int = len,
    isFalse: (Int) -> Boolean,
): Int {
    val mid = start + scanStart
    val tail = minOf(count, len - scanStart)
    val end = mid + tail
    val posA = start + watchA
    val posB = start + watchB
    var p = mid
    while (p < end) {
        if (p != posA && p != posB && !isFalse(literals[p])) return p - start
        p++
    }
    p = start
    val wrapEnd = start + (count - tail)
    while (p < wrapEnd) {
        if (p != posA && p != posB && !isFalse(literals[p])) return p - start
        p++
    }
    return -1
}

// Native conflicts stay at the queue head. A mixed-domain conflict decides whether to requeue itself
// from the second deepest false premise. A pin always consumes the item before it can enqueue a new one.
@Suppress("LongParameterList")
internal inline fun LearnedRecheckQueue.drainClauses(
    rows: LearnedPolicyRows,
    base: Int,
    payloads: ClausePages,
    retainConflict: Boolean,
    admit: (Int) -> Boolean,
    truth: (Int) -> Int,
    levelOf: (Int) -> Int,
    asserted: (Int) -> Unit,
    conflict: (item: Int, secondFalseLevel: Int) -> Unit,
    pin: (item: Int, slab: IntArray, start: Int, len: Int, unitIndex: Int, maxFalseLevel: Int) -> Boolean,
): Boolean {
    while (isNotEmpty) {
        val item = ids[head]
        if (!admit(item)) {
            head++
            continue
        }
        val index = item - base
        val live = payloads.withLiveClause(index) { slab, start, len ->
            asserted(item)
            evaluateClause(slab, start, len, truth, levelOf) { open, unit, deepest, second ->
                if (open != 0 || !retainConflict) {
                    clearQueued(rows, index)
                    head++
                }
                if (open == 0) {
                    conflict(item, second)
                    return false
                }
                if (open == 1 && !pin(item, slab, start, len, unit, deepest)) return false
            }
        }
        if (!live) {
            clearQueued(rows, index)
            head++
        }
    }
    clear()
    return true
}

// Truth is 1 for true, 0 for false and negative for unassigned. Two open literals or a true one
// settle the clause without a deduction.
@Suppress("LongParameterList")
private inline fun evaluateClause(
    literals: IntArray,
    start: Int,
    len: Int,
    truth: (Int) -> Int,
    levelOf: (Int) -> Int,
    evaluated: (open: Int, unit: Int, deepest: Int, second: Int) -> Unit,
) {
    var unit = -1
    var open = 0
    var maxFalseLevel = 0
    var secondFalseLevel = 0
    for (pos in 0 until len) {
        val lit = literals[start + pos]
        val value = truth(lit)
        if (value == 1) {
            open = 2
            break
        }
        if (value < 0) {
            unit = pos
            if (++open == 2) break
        } else {
            val level = levelOf(lit)
            if (level >= maxFalseLevel) {
                secondFalseLevel = maxFalseLevel
                maxFalseLevel = level
            } else if (level > secondFalseLevel) {
                secondFalseLevel = level
            }
        }
    }
    evaluated(open, unit, maxFalseLevel, secondFalseLevel)
}
