package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal fun resolveSearchClauses(left: IntArray, right: IntArray, pivot: Int): IntArray? {
    val complement = pivot xor 1
    var leftHasPivot = false
    for (literal in left) {
        if (literal == pivot) leftHasPivot = true else if (literal == complement) return null
    }
    if (!leftHasPivot) return null
    var rightHasComplement = false
    for (literal in right) {
        if (literal == complement) rightHasComplement = true else if (literal == pivot) return null
    }
    if (!rightHasComplement) return null
    val seen = IntHashSet(left.size + right.size)
    val resolved = IntArrayList(left.size + right.size)
    for (literal in left) {
        if (literal != pivot) {
            if (seen.contains(literal xor 1)) return null
            if (seen.add(literal)) resolved.add(literal)
        }
    }
    for (literal in right) {
        if (literal != complement) {
            if (seen.contains(literal xor 1)) return null
            if (seen.add(literal)) resolved.add(literal)
        }
    }
    return resolved.toIntArray()
}

// Reusable primitive scratchpad for first-UIP conflict analysis in [SearchSession] (Zhang, Madigan,
// Moskewicz and Malik, "Efficient Conflict Driven Learning in a Boolean Satisfiability Solver",
// ICCAD 2001, https://doi.org/10.1109/ICCAD.2001.968634).
internal class SearchConflictAnalyzer {
    private var seenStamps = EMPTY_INT_ARRAY
    private var sparseSeen: IntHashSet? = null
    private var seenStamp = 0
    private val currentLevelLiterals = IntArrayList()
    private val lowerLevelLiterals = IntArrayList()
    private var levelStamps = EMPTY_INT_ARRAY
    private var levelStamp = 0
    private val distinctLevels = IntArrayList()

    private var conflictLevel = 0
    private var atConflictLevel = 0
    private var backjump = 0
    private var levelStart = 0
    private var cursor = -1
    private var activeStamp = 0

    sealed interface Outcome {
        data object Invalid : Outcome
        data object Exhausted : Outcome
        class Asserting(val clause: IntArray, val backjump: Int, val levels: IntArray) : Outcome
        class Unasserting(val clause: IntArray) : Outcome
    }

    fun release() {
        seenStamps = EMPTY_INT_ARRAY
        sparseSeen = null
        currentLevelLiterals.clear()
        lowerLevelLiterals.clear()
        levelStamps = EMPTY_INT_ARRAY
        distinctLevels.clear()
    }

    fun analyze(
        raw: IntArray,
        trail: SearchTrail,
        bindingTop: Int,
        reasonOf: (Int, Int) -> SearchExplanation?,
    ): Outcome {
        if (raw.isEmpty()) return Outcome.Exhausted
        val maxLevel = initialConflictLevel(raw, trail)
        if (maxLevel < 0) return Outcome.Invalid
        if (maxLevel <= bindingTop) return Outcome.Exhausted
        beginAnalysis(raw, maxLevel, trail, bindingTop)
        var remaining = trail.booleanCount
        while (atConflictLevel > 1) {
            if (remaining-- == 0) return Outcome.Unasserting(materializeClause())
            val resolved = resolveOneStep(trail, bindingTop, reasonOf)
            if (!resolved) return Outcome.Unasserting(materializeClause())
        }
        return Outcome.Asserting(
            clause = materializeClause(),
            backjump = backjump,
            levels = distinctSortedLevels(trail),
        )
    }

    private fun initialConflictLevel(raw: IntArray, trail: SearchTrail): Int {
        var maxLevel = 0
        for (literal in raw) {
            if (!trail.isFalseLiteral(literal)) return -1
            val level = trail.levelOf(literal)
            if (level > maxLevel) maxLevel = level
        }
        return maxLevel
    }

    private fun beginAnalysis(raw: IntArray, initialLevel: Int, trail: SearchTrail, bindingTop: Int) {
        activeStamp = nextSeenStamp()
        currentLevelLiterals.clear()
        lowerLevelLiterals.clear()
        conflictLevel = initialLevel
        atConflictLevel = 0
        backjump = 0
        levelStart = trail.levelStart(conflictLevel)
        cursor = -1
        ingestLiterals(raw, skipLiteral = -1, trail = trail, bindingTop = bindingTop)
    }

    private fun resolveOneStep(
        trail: SearchTrail,
        bindingTop: Int,
        reasonOf: (Int, Int) -> SearchExplanation?,
    ): Boolean {
        val boolTrail = trail.boolTrail
        var pivotImplied = -1
        var pivotReason: SearchExplanation? = null
        while (cursor >= levelStart) {
            val implied = boolTrail[cursor--]
            val variable = implied ushr 1
            if (!contains(variable)) continue
            val reason = reasonOf(variable, implied) ?: continue
            pivotImplied = implied
            pivotReason = reason
            break
        }
        val reasonLiterals = pivotReason?.literals ?: return false
        val pivotFalsified = pivotImplied xor 1
        val maxReasonLevel = validatedReasonMaxLevel(reasonLiterals, pivotFalsified, pivotImplied, trail)
        if (maxReasonLevel < 0) return false
        remove(pivotImplied ushr 1)
        atConflictLevel--
        if (maxReasonLevel > conflictLevel) promoteConflictLevel(maxReasonLevel, trail)
        ingestLiterals(reasonLiterals, skipLiteral = pivotImplied, trail = trail, bindingTop = bindingTop)
        return true
    }

    private fun validatedReasonMaxLevel(
        reasonLiterals: IntArray,
        pivotFalsified: Int,
        implied: Int,
        trail: SearchTrail,
    ): Int {
        var hasImplied = false
        var maxLevel = conflictLevel
        for (literal in reasonLiterals) {
            if (literal == implied) {
                hasImplied = true
                continue
            }
            if (literal == pivotFalsified || !trail.isFalseLiteral(literal)) return -1
            val level = trail.levelOf(literal)
            if (level > maxLevel) maxLevel = level
        }
        return if (hasImplied) maxLevel else -1
    }

    private fun promoteConflictLevel(nextLevel: Int, trail: SearchTrail) {
        for (i in 0 until currentLevelLiterals.size) {
            val literal = currentLevelLiterals[i]
            if (contains(literal ushr 1)) lowerLevelLiterals.add(literal)
        }
        if (conflictLevel > backjump) backjump = conflictLevel
        currentLevelLiterals.clear()
        conflictLevel = nextLevel
        atConflictLevel = 0
        levelStart = trail.levelStart(conflictLevel)
        cursor = -1
    }

    private fun ingestLiterals(literals: IntArray, skipLiteral: Int, trail: SearchTrail, bindingTop: Int) {
        for (literal in literals) {
            if (literal == skipLiteral) continue
            val level = trail.levelOf(literal)
            if (bindingTop > 0 && level <= bindingTop) continue
            val variable = literal ushr 1
            if (!add(variable)) continue
            if (level == conflictLevel) {
                atConflictLevel++
                currentLevelLiterals.add(literal)
                val position = trail.trailPosition(variable)
                if (position > cursor) cursor = position
            } else {
                lowerLevelLiterals.add(literal)
                if (level > backjump) backjump = level
            }
        }
    }

    private fun nextSeenStamp(): Int {
        sparseSeen?.clear()
        var stamp = ++seenStamp
        if (stamp == 0) {
            seenStamps.fill(0)
            stamp = ++seenStamp
        }
        return stamp
    }

    private fun contains(variable: Int): Boolean {
        val stamps = seenStamps
        if (variable in stamps.indices) return stamps[variable] == activeStamp
        return sparseSeen?.contains(variable) == true
    }

    private fun add(variable: Int): Boolean {
        if (variable in 0 until TRAIL_DENSE_BOOL_LIMIT) {
            var stamps = seenStamps
            if (variable >= stamps.size) {
                val grown = maxOf(variable + 1, stamps.size + (stamps.size ushr 1) + 16)
                    .coerceAtMost(TRAIL_DENSE_BOOL_LIMIT)
                stamps = stamps.copyOf(grown)
                seenStamps = stamps
            }
            if (stamps[variable] == activeStamp) return false
            stamps[variable] = activeStamp
            return true
        }
        val sparse = sparseSeen ?: IntHashSet().also { sparseSeen = it }
        return sparse.add(variable)
    }

    private fun remove(variable: Int) {
        val stamps = seenStamps
        if (variable in stamps.indices) {
            stamps[variable] = 0
        } else {
            sparseSeen?.remove(variable)
        }
    }

    private fun materializeClause(): IntArray {
        var liveCurrent = 0
        for (i in 0 until currentLevelLiterals.size) {
            if (contains(currentLevelLiterals[i] ushr 1)) liveCurrent++
        }
        val out = IntArray(lowerLevelLiterals.size + liveCurrent)
        var write = 0
        for (i in 0 until lowerLevelLiterals.size) {
            out[write++] = lowerLevelLiterals[i]
        }
        for (i in 0 until currentLevelLiterals.size) {
            val literal = currentLevelLiterals[i]
            if (contains(literal ushr 1)) out[write++] = literal
        }
        return out
    }

    private fun distinctSortedLevels(trail: SearchTrail): IntArray {
        val required = trail.decisionLevel + 1
        var stamps = levelStamps
        if (required > stamps.size) {
            stamps = IntArray(maxOf(required, stamps.size + (stamps.size ushr 1) + 16))
            levelStamps = stamps
            levelStamp = 0
        }
        var stamp = ++levelStamp
        if (stamp == 0) {
            stamps.fill(0)
            stamp = ++levelStamp
        }
        distinctLevels.clear()
        stamps[conflictLevel] = stamp
        distinctLevels.add(conflictLevel)
        for (i in 0 until lowerLevelLiterals.size) {
            val level = trail.levelOf(lowerLevelLiterals[i])
            if (stamps[level] != stamp) {
                stamps[level] = stamp
                distinctLevels.add(level)
            }
        }
        return distinctLevels.toIntArray().apply { sort() }
    }

    private companion object {
        val EMPTY_INT_ARRAY = IntArray(0)
    }
}
