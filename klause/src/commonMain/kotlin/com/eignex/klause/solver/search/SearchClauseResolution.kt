package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap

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

// Reusable primitive scratchpad for first-UIP conflict analysis (Zhang, Madigan, Moskewicz and Malik,
// "Efficient Conflict Driven Learning in a Boolean Satisfiability Solver", ICCAD 2001,
// https://doi.org/10.1109/ICCAD.2001.968634) with recursive self-subsuming clause minimization (Sörensson and Biere,
// "Minimizing Learned Clauses", SAT 2009, https://doi.org/10.1007/978-3-642-02777-2_23).
internal class SearchConflictAnalyzer(private val step: () -> Unit = NO_STEP) {
    private var seenStamps = EMPTY_INT_ARRAY
    private var sparseSeen: IntHashSet? = null
    private var seenStamp = 0
    private val currentLevelLiterals = IntArrayList()
    private val lowerLevelLiterals = IntArrayList()
    private var levelStamps = EMPTY_INT_ARRAY
    private var levelStamp = 0
    private val distinctLevels = IntArrayList()

    // Per-conflict minimization memo (0 = unknown, 1 = onPath, 2 = redundant, 3 = poison) plus explicit DFS stacks.
    private var minDenseState = EMPTY_BYTE_ARRAY
    private var minSparseState: MutableIntIntMap? = null
    private val minTouched = IntArrayList()
    private val minVarStack = IntArrayList()
    private val minPosStack = IntArrayList()
    private val minIdxStack = IntArrayList()
    private val minReasonStack = ArrayList<IntArray>()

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
        minDenseState = EMPTY_BYTE_ARRAY
        minSparseState = null
        minTouched.clear()
        minVarStack.clear()
        minPosStack.clear()
        minIdxStack.clear()
        minReasonStack.clear()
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
        minimizeLowerLiterals(trail, bindingTop, reasonOf)
        return Outcome.Asserting(
            clause = materializeClause(),
            backjump = backjump,
            levels = distinctSortedLevels(trail),
        )
    }

    private fun initialConflictLevel(raw: IntArray, trail: SearchTrail): Int {
        var maxLevel = 0
        for (literal in raw) {
            step()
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
            step()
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
            step()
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
            step()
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
            step()
            if (literal == skipLiteral) continue
            val level = trail.levelOf(literal)
            if (level <= bindingTop) continue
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

    // Drops any lower-level literal whose antecedents all resolve into literals already in the learned clause or
    // at-or-below bindingTop, enforcing strictly decreasing trail positions so the checked reason graph is acyclic.
    private fun minimizeLowerLiterals(
        trail: SearchTrail,
        bindingTop: Int,
        reasonOf: (Int, Int) -> SearchExplanation?,
    ) {
        val count = lowerLevelLiterals.size
        if (count == 0) return
        var abstractLevels = 0L
        for (i in 0 until count) {
            step()
            abstractLevels = abstractLevels or (1L shl (trail.levelOf(lowerLevelLiterals[i]) and 63))
        }
        var write = 0
        var nextBackjump = 0
        try {
            for (i in 0 until count) {
                step()
                val literal = lowerLevelLiterals[i]
                if (!isRedundant(literal, trail, bindingTop, abstractLevels, reasonOf)) {
                    lowerLevelLiterals[write++] = literal
                    val level = trail.levelOf(literal)
                    if (level > nextBackjump) nextBackjump = level
                }
            }
            if (write < count) {
                lowerLevelLiterals.truncateTo(write)
                backjump = nextBackjump
            }
        } finally {
            clearMinState()
        }
    }

    private fun isRedundant(
        rootLiteral: Int,
        trail: SearchTrail,
        bindingTop: Int,
        abstractLevels: Long,
        reasonOf: (Int, Int) -> SearchExplanation?,
    ): Boolean {
        val rootVar = rootLiteral ushr 1
        val cached = getMinState(rootVar)
        if (cached == MIN_REDUNDANT) return true
        if (cached == MIN_POISON) return false
        val rootPos = trail.trailPosition(rootVar)
        val rootImplied = rootLiteral xor 1
        val rootReason = validatedMinReason(rootVar, rootImplied, rootPos, trail, reasonOf) ?: run {
            setMinState(rootVar, MIN_POISON)
            return false
        }
        minVarStack.clear()
        minPosStack.clear()
        minIdxStack.clear()
        minReasonStack.clear()
        minVarStack.add(rootVar)
        minPosStack.add(rootPos)
        minIdxStack.add(0)
        minReasonStack.add(rootReason)
        setMinState(rootVar, MIN_ON_PATH)

        while (minVarStack.size > 0) {
            val top = minVarStack.size - 1
            val v = minVarStack[top]
            val vPos = minPosStack[top]
            val reason = minReasonStack[top]
            var idx = minIdxStack[top]
            var failed = false
            var pushed = false
            while (idx < reason.size) {
                step()
                val lit = reason[idx++]
                val u = lit ushr 1
                if (u == v) continue
                val uLevel = trail.levelOf(lit)
                if (uLevel <= bindingTop) continue
                if (contains(u)) continue
                val uState = getMinState(u)
                if (uState == MIN_REDUNDANT) continue
                if (uState == MIN_POISON || uState == MIN_ON_PATH || uLevel >= conflictLevel ||
                    (abstractLevels and (1L shl (uLevel and 63))) == 0L
                ) {
                    failed = true
                    break
                }
                val uPos = trail.trailPosition(u)
                if (uPos < 0 || uPos >= vPos) {
                    failed = true
                    break
                }
                val uReason = validatedMinReason(u, lit xor 1, uPos, trail, reasonOf)
                if (uReason == null) {
                    setMinState(u, MIN_POISON)
                    failed = true
                    break
                }
                minIdxStack[top] = idx
                minVarStack.add(u)
                minPosStack.add(uPos)
                minIdxStack.add(0)
                minReasonStack.add(uReason)
                setMinState(u, MIN_ON_PATH)
                pushed = true
                break
            }
            if (pushed) continue
            if (failed) {
                for (k in 0 until minVarStack.size) setMinState(minVarStack[k], MIN_POISON)
                minVarStack.clear()
                minPosStack.clear()
                minIdxStack.clear()
                minReasonStack.clear()
                return false
            }
            setMinState(v, MIN_REDUNDANT)
            minVarStack.truncateTo(top)
            minPosStack.truncateTo(top)
            minIdxStack.truncateTo(top)
            minReasonStack.removeAt(top)
        }
        return true
    }

    private fun validatedMinReason(
        variable: Int,
        implied: Int,
        variablePos: Int,
        trail: SearchTrail,
        reasonOf: (Int, Int) -> SearchExplanation?,
    ): IntArray? {
        val literals = reasonOf(variable, implied)?.literals ?: return null
        val falsified = implied xor 1
        var hasImplied = false
        for (lit in literals) {
            step()
            if (lit == implied) {
                hasImplied = true
                continue
            }
            if (lit == falsified || !trail.isFalseLiteral(lit)) return null
            val pos = trail.trailPosition(lit ushr 1)
            if (pos < 0 || pos >= variablePos) return null
        }
        return if (hasImplied) literals else null
    }

    private fun getMinState(variable: Int): Int {
        if (variable in minDenseState.indices) return minDenseState[variable].toInt()
        return minSparseState?.getOrDefault(variable, MIN_UNKNOWN) ?: MIN_UNKNOWN
    }

    private fun setMinState(variable: Int, state: Int) {
        if (variable in 0 until TRAIL_DENSE_BOOL_LIMIT) {
            if (variable >= minDenseState.size) {
                val grown = maxOf(variable + 1, minDenseState.size + (minDenseState.size ushr 1) + 16)
                    .coerceAtMost(TRAIL_DENSE_BOOL_LIMIT)
                minDenseState = minDenseState.copyOf(grown)
            }
            if (minDenseState[variable].toInt() == MIN_UNKNOWN) minTouched.add(variable)
            minDenseState[variable] = state.toByte()
            return
        }
        val sparse = minSparseState ?: MutableIntIntMap().also { minSparseState = it }
        sparse.put(variable, state)
    }

    private fun clearMinState() {
        for (i in 0 until minTouched.size) minDenseState[minTouched[i]] = 0
        minTouched.clear()
        minSparseState?.clear()
        minVarStack.clear()
        minPosStack.clear()
        minIdxStack.clear()
        minReasonStack.clear()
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
            step()
            if (contains(currentLevelLiterals[i] ushr 1)) liveCurrent++
        }
        val out = IntArray(lowerLevelLiterals.size + liveCurrent)
        var write = 0
        for (i in 0 until lowerLevelLiterals.size) {
            step()
            out[write++] = lowerLevelLiterals[i]
        }
        for (i in 0 until currentLevelLiterals.size) {
            step()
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
            step()
            val level = trail.levelOf(lowerLevelLiterals[i])
            if (stamps[level] != stamp) {
                stamps[level] = stamp
                distinctLevels.add(level)
            }
        }
        return distinctLevels.toIntArray().apply { sort() }
    }

    private companion object {
        const val MIN_UNKNOWN = 0
        const val MIN_ON_PATH = 1
        const val MIN_REDUNDANT = 2
        const val MIN_POISON = 3
        val EMPTY_INT_ARRAY = IntArray(0)
        val EMPTY_BYTE_ARRAY = ByteArray(0)
        val NO_STEP: () -> Unit = {}
    }
}
