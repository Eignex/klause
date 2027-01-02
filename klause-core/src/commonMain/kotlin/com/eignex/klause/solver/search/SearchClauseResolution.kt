package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Scans [trail] downward from [from] down to [to] for the most recent entry matching [accept], returning its
// trail position or -1 when none matches.
@InternalKlauseApi
inline fun scanTrailPivot(
    trail: IntArrayList,
    from: Int,
    to: Int = 0,
    accept: (pos: Int, entry: Int) -> Boolean,
): Int {
    for (i in from downTo to) {
        if (accept(i, trail[i])) return i
    }
    return -1
}

@InternalKlauseApi
fun resolveSearchClauses(left: IntArray, right: IntArray, pivot: Int): IntArray? {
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

@InternalKlauseApi
fun interface SearchReasonLookup {
    operator fun invoke(variable: Int, implied: Int): SearchExplanation?
}

// Reusable primitive scratchpad for first-UIP conflict analysis (Zhang, Madigan, Moskewicz and Malik,
// "Efficient Conflict Driven Learning in a Boolean Satisfiability Solver", ICCAD 2001,
// https://doi.org/10.1109/ICCAD.2001.968634) with recursive self-subsuming clause minimization (Sörensson and Biere,
// "Minimizing Learned Clauses", SAT 2009, https://doi.org/10.1007/978-3-642-02777-2_23).
@InternalKlauseApi
class SearchConflictAnalyzer(
    private val charge: ((Long) -> Unit)? = null,
    private val cancelled: (() -> Boolean)? = null,
    private val step: () -> Unit = NO_STEP,
) {
    private var seen = GenerationMarks(0)
    private var sparseSeen: IntHashSet? = null
    private val currentLevelLiterals = IntArrayList()
    private val lowerLevelLiterals = IntArrayList()
    private val levelScratch = ClauseLevelScratch()
    private val minScratch = RecursiveMinimizationScratch()

    private var conflictLevel = 0
    private var atConflictLevel = 0
    private var backjump = 0
    private var levelStart = 0
    private var cursor = -1
    private var pendingWork = 0L
    private var pollSteps = 0
    private var stopped = false

    @InternalKlauseApi
    sealed interface Outcome {
        @InternalKlauseApi
        data object Invalid : Outcome

        @InternalKlauseApi
        data object Stopped : Outcome

        @InternalKlauseApi
        data object Exhausted : Outcome

        @InternalKlauseApi
        class Asserting(val clause: IntArray, val backjump: Int, val levels: IntArray) : Outcome

        @InternalKlauseApi
        class Unasserting(val clause: IntArray) : Outcome
    }

    fun release() {
        seen = GenerationMarks(0)
        sparseSeen = null
        currentLevelLiterals.clear()
        lowerLevelLiterals.clear()
        levelScratch.release()
        minScratch.release()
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
        var pivotImplied = -1
        var pivotReason: SearchExplanation? = null
        val pivotPos = scanTrailPivot(trail.boolTrail, cursor, levelStart) { _, implied ->
            if (!advance()) return false
            val variable = implied ushr 1
            if (!contains(variable)) return@scanTrailPivot false
            val reason = reasonOf(variable, implied) ?: return@scanTrailPivot false
            pivotImplied = implied
            pivotReason = reason
            true
        }
        cursor = if (pivotPos >= 0) pivotPos - 1 else levelStart - 1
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
        val abstractLevels = ClauseLevelScratch.abstractLevelMask(
            count = count,
            bindingTop = bindingTop,
            onStep = ::advance,
        ) { trail.levelOf(lowerLevelLiterals[it]) }
        if (stopped) return
        var write = 0
        var nextBackjump = 0
        try {
            for (i in 0 until count) {
                if (!advance()) return
                val literal = lowerLevelLiterals[i]
                val rootVar = literal ushr 1
                val redundant = minScratch.isRedundant(
                    rootVar = rootVar,
                    rootLit = literal,
                    rootPos = trail.trailPosition(rootVar),
                    bindingTop = bindingTop,
                    abstractLevels = abstractLevels,
                    denseLimit = TRAIL_DENSE_BOOL_LIMIT,
                    allowSparse = true,
                    trackPositions = true,
                    maxAllowedLevel = conflictLevel,
                    onFrame = {},
                    onLiteral = ::advance,
                    levelOf = { trail.levelOf(it shl 1) },
                    binaryAntecedentOf = { -1 },
                    positionOf = { trail.trailPosition(it) },
                    isClauseAnchor = { u, _, _ -> contains(u) },
                    isAlreadyRedundant = { _, mask -> (mask and RecursiveMinimizationScratch.MARK_REDUNDANT) != 0 },
                    isExtraSubsumed = { _, _ -> false },
                    markRedundant = { v, vm ->
                        minScratch.setMark(
                            v,
                            TRAIL_DENSE_BOOL_LIMIT,
                            (vm and RecursiveMinimizationScratch.MARK_ON_PATH.inv()) or
                                RecursiveMinimizationScratch.MARK_REDUNDANT,
                        )
                    },
                    fillReason = { u, lit, pos, out ->
                        validatedMinReason(u, lit xor 1, pos, trail, reasonOf, out)
                    },
                    isStopped = { stopped },
                )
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
            minScratch.clearMarks()
        }
    }

    private fun validatedMinReason(
        variable: Int,
        implied: Int,
        variablePos: Int,
        trail: SearchTrail,
        reasonOf: SearchReasonLookup,
        out: ClauseLiteralSlice,
    ): Boolean {
        val literals = reasonOf(variable, implied)?.literals ?: return false
        val falsified = implied xor 1
        var hasImplied = false
        for (lit in literals) {
            if (!advance()) return false
            if (lit == implied) {
                hasImplied = true
                continue
            }
            if (lit == falsified || !trail.isFalseLiteral(lit)) return false
            val pos = trail.trailPosition(lit ushr 1)
            if (pos < 0 || pos >= variablePos) return false
        }
        return hasImplied && out.cover(literals)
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
        if (stopped) return emptyIntArray()
        var liveCurrent = 0
        for (i in 0 until currentLevelLiterals.size) {
            if (!advance()) return emptyIntArray()
            if (contains(currentLevelLiterals[i] ushr 1)) liveCurrent++
        }
        val out = IntArray(lowerLevelLiterals.size + liveCurrent)
        var write = 0
        for (i in 0 until lowerLevelLiterals.size) {
            if (!advance()) return emptyIntArray()
            out[write++] = lowerLevelLiterals[i]
        }
        for (i in 0 until currentLevelLiterals.size) {
            if (!advance()) return emptyIntArray()
            val literal = currentLevelLiterals[i]
            if (contains(literal ushr 1)) out[write++] = literal
        }
        return out
    }

    private fun distinctSortedLevels(trail: SearchTrail): IntArray {
        if (stopped) return emptyIntArray()
        return levelScratch.distinctSortedLevels(
            count = lowerLevelLiterals.size,
            maxLevelHint = trail.decisionLevel,
            extraLevel = conflictLevel,
            onStep = ::advance,
        ) { trail.levelOf(lowerLevelLiterals[it]) }
    }

    private companion object {
        val NO_STEP: () -> Unit = {}
    }
}
