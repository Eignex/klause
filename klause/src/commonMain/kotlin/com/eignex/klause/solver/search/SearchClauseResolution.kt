package com.eignex.klause.solver.search

import com.eignex.klause.util.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap

internal fun resolveSearchClauses(left: IntArray, right: IntArray, pivot: Int): IntArray? {
    val complement = pivot xor 1
    if (!holdsOneSide(left, pivot) || !holdsOneSide(right, complement)) return null
    val seen = IntHashSet(left.size + right.size)
    val resolved = IntArrayList(left.size + right.size)
    fun addAllBut(dropped: Int, literals: IntArray): Boolean {
        for (literal in literals) {
            if (literal == dropped) continue
            if (seen.contains(literal xor 1)) return false
            if (seen.add(literal)) resolved.add(literal)
        }
        return true
    }
    if (!addAllBut(pivot, left) || !addAllBut(complement, right)) return null
    return resolved.toIntArray()
}

private fun holdsOneSide(literals: IntArray, literal: Int): Boolean =
    literals.contains(literal) && !literals.contains(literal xor 1)

internal fun interface SearchReasonLookup {
    operator fun invoke(variable: Int, implied: Int): SearchExplanation?
}

// Reusable primitive scratchpad for first-UIP conflict analysis (Zhang, Madigan, Moskewicz and Malik,
// "Efficient Conflict Driven Learning in a Boolean Satisfiability Solver", ICCAD 2001,
// https://doi.org/10.1109/ICCAD.2001.968634) with recursive self-subsuming clause minimization (Sörensson and Biere,
// "Minimizing Learned Clauses", SAT 2009, https://doi.org/10.1007/978-3-642-02777-2_23).
internal class SearchConflictAnalyzer(
    private val charge: ((Long) -> Unit)? = null,
    private val cancelled: (() -> Boolean)? = null,
    private val step: () -> Unit = NO_STEP,
) {
    private var seen = GenerationMarks(0)
    private var sparseSeen: IntHashSet? = null
    private val currentLevelLiterals = IntArrayList()
    private val lowerLevelLiterals = IntArrayList()
    private var levelMarks = GenerationMarks(0)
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
    private var pendingWork = 0L
    private var pollSteps = 0
    private var stopped = false

    sealed interface Outcome {
        data object Invalid : Outcome
        data object Stopped : Outcome
        data object Exhausted : Outcome
        class Asserting(val clause: IntArray, val backjump: Int, val levels: IntArray) : Outcome
        class Unasserting(val clause: IntArray) : Outcome
    }

    fun release() {
        seen = GenerationMarks(0)
        sparseSeen = null
        currentLevelLiterals.clear()
        lowerLevelLiterals.clear()
        levelMarks = GenerationMarks(0)
        distinctLevels.clear()
        minDenseState = EMPTY_BYTE_ARRAY
        minSparseState = null
        minTouched.clear()
        clearMinStacks()
    }

    fun analyze(
        raw: IntArray,
        trail: SearchTrail,
        bindingTop: Int,
        reasonOf: SearchReasonLookup,
    ): Outcome {
        if (raw.isEmpty()) return Outcome.Exhausted
        pendingWork = 0L
        pollSteps = 0
        stopped = false
        return try {
            val outcome = analyzeActive(raw, trail, bindingTop, reasonOf)
            if (stopped || pollCancelled()) Outcome.Stopped else outcome
        } finally {
            flushWork()
        }
    }

    private fun analyzeActive(
        raw: IntArray,
        trail: SearchTrail,
        bindingTop: Int,
        reasonOf: SearchReasonLookup,
    ): Outcome {
        val maxLevel = initialConflictLevel(raw, trail)
        if (stopped) return Outcome.Stopped
        if (maxLevel < 0) return Outcome.Invalid
        if (maxLevel <= bindingTop) return Outcome.Exhausted
        beginAnalysis(raw, maxLevel, trail, bindingTop)
        var remaining = trail.booleanCount
        while (!stopped && atConflictLevel > 1) {
            if (remaining-- == 0 || !resolveOneStep(trail, bindingTop, reasonOf)) return materializeUnasserting()
        }
        if (stopped) return Outcome.Stopped
        minimizeLowerLiterals(trail, bindingTop, reasonOf)
        val clause = materializeClause()
        val levels = distinctSortedLevels(trail)
        return if (stopped) Outcome.Stopped else Outcome.Asserting(clause, backjump, levels)
    }

    private fun advance(): Boolean {
        if (stopped) return false
        if ((pollSteps++ and SEARCH_SCAN_POLL_MASK) == 0 && pollCancelled()) return false
        step()
        pendingWork++
        return true
    }

    private fun pollCancelled(): Boolean {
        val checkCancelled = cancelled ?: return false
        flushWork()
        if (!checkCancelled()) return false
        stopped = true
        return true
    }

    private fun flushWork() {
        val work = pendingWork
        if (work > 0L) {
            pendingWork = 0L
            charge?.invoke(work)
        }
    }

    private fun materializeUnasserting(): Outcome {
        if (stopped || pollCancelled()) return Outcome.Stopped
        val clause = materializeClause()
        return if (stopped) Outcome.Stopped else Outcome.Unasserting(clause)
    }

    private fun initialConflictLevel(raw: IntArray, trail: SearchTrail): Int {
        var maxLevel = 0
        for (literal in raw) {
            if (!advance()) return -1
            if (!trail.isFalseLiteral(literal)) return -1
            val level = trail.levelOf(literal)
            if (level > maxLevel) maxLevel = level
        }
        return maxLevel
    }

    private fun beginAnalysis(raw: IntArray, initialLevel: Int, trail: SearchTrail, bindingTop: Int) {
        seen.clear()
        sparseSeen?.clear()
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
        reasonOf: SearchReasonLookup,
    ): Boolean {
        val boolTrail = trail.boolTrail
        var pivotImplied = -1
        var pivotReason: SearchExplanation? = null
        while (cursor >= levelStart) {
            if (!advance()) return false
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
        if (stopped || maxReasonLevel < 0) return false
        remove(pivotImplied ushr 1)
        atConflictLevel--
        if (maxReasonLevel > conflictLevel) {
            promoteConflictLevel(maxReasonLevel, trail)
            if (stopped) return false
        }
        ingestLiterals(reasonLiterals, skipLiteral = pivotImplied, trail = trail, bindingTop = bindingTop)
        return !stopped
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
            if (!advance()) return -1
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
            if (!advance()) return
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
            if (!advance()) return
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
        reasonOf: SearchReasonLookup,
    ) {
        val count = lowerLevelLiterals.size
        if (count == 0) return
        var abstractLevels = 0L
        for (i in 0 until count) {
            if (!advance()) return
            abstractLevels = abstractLevels or (1L shl (trail.levelOf(lowerLevelLiterals[i]) and 63))
        }
        var write = 0
        var nextBackjump = 0
        try {
            for (i in 0 until count) {
                if (!advance()) return
                val literal = lowerLevelLiterals[i]
                val redundant = isRedundant(literal, trail, bindingTop, abstractLevels, reasonOf)
                if (stopped) return
                if (!redundant) {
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
        reasonOf: SearchReasonLookup,
    ): Boolean {
        val rootVar = rootLiteral ushr 1
        val cached = getMinState(rootVar)
        if (cached == MIN_REDUNDANT) return true
        if (cached == MIN_POISON) return false
        val rootPos = trail.trailPosition(rootVar)
        val rootImplied = rootLiteral xor 1
        val rootReason = validatedMinReason(rootVar, rootImplied, rootPos, trail, reasonOf) ?: run {
            if (!stopped) setMinState(rootVar, MIN_POISON)
            return false
        }
        clearMinStacks()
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
                if (!advance()) return false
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
                if (stopped) return false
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
                clearMinStacks()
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
        reasonOf: SearchReasonLookup,
    ): IntArray? {
        val literals = reasonOf(variable, implied)?.literals ?: return null
        val falsified = implied xor 1
        var hasImplied = false
        for (lit in literals) {
            if (!advance()) return null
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

    private fun clearMinStacks() {
        minVarStack.clear()
        minPosStack.clear()
        minIdxStack.clear()
        minReasonStack.clear()
    }

    private fun clearMinState() {
        for (i in 0 until minTouched.size) minDenseState[minTouched[i]] = 0
        minTouched.clear()
        minSparseState?.clear()
        clearMinStacks()
    }

    // Makes room for a variable that is marked densely; false for one that belongs in the sparse set.
    private fun isDense(variable: Int): Boolean {
        if (variable !in 0 until TRAIL_DENSE_BOOL_LIMIT) return false
        seen.ensureCapacity(variable + 1)
        return true
    }

    private fun contains(variable: Int): Boolean =
        if (isDense(variable)) variable in seen else sparseSeen?.contains(variable) == true

    private fun add(variable: Int): Boolean {
        if (isDense(variable)) return seen.add(variable)
        val sparse = sparseSeen ?: IntHashSet().also { sparseSeen = it }
        return sparse.add(variable)
    }

    private fun remove(variable: Int) {
        if (isDense(variable)) seen.remove(variable) else sparseSeen?.remove(variable)
    }

    private fun materializeClause(): IntArray {
        if (stopped) return EMPTY_INT_ARRAY
        var liveCurrent = 0
        for (i in 0 until currentLevelLiterals.size) {
            if (!advance()) return EMPTY_INT_ARRAY
            if (contains(currentLevelLiterals[i] ushr 1)) liveCurrent++
        }
        val out = IntArray(lowerLevelLiterals.size + liveCurrent)
        var write = 0
        for (i in 0 until lowerLevelLiterals.size) {
            if (!advance()) return EMPTY_INT_ARRAY
            out[write++] = lowerLevelLiterals[i]
        }
        for (i in 0 until currentLevelLiterals.size) {
            if (!advance()) return EMPTY_INT_ARRAY
            val literal = currentLevelLiterals[i]
            if (contains(literal ushr 1)) out[write++] = literal
        }
        return out
    }

    private fun distinctSortedLevels(trail: SearchTrail): IntArray {
        if (stopped) return EMPTY_INT_ARRAY
        levelMarks.ensureCapacity(trail.decisionLevel + 1)
        levelMarks.clear()
        distinctLevels.clear()
        levelMarks.add(conflictLevel)
        distinctLevels.add(conflictLevel)
        for (i in 0 until lowerLevelLiterals.size) {
            if (!advance()) return EMPTY_INT_ARRAY
            val level = trail.levelOf(lowerLevelLiterals[i])
            if (levelMarks.add(level)) distinctLevels.add(level)
        }
        return distinctLevels.toIntArray().apply { sort() }
    }

    private companion object {
        const val MIN_UNKNOWN = 0
        const val MIN_ON_PATH = 1
        const val MIN_REDUNDANT = 2
        const val MIN_POISON = 3
        val EMPTY_BYTE_ARRAY = ByteArray(0)
        val EMPTY_INT_ARRAY = IntArray(0)
        val NO_STEP: () -> Unit = {}
    }
}
