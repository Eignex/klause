package com.eignex.klause.solver.search

import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap

// Scans [trail] downward from [from] down to [to] for the most recent entry matching [accept], returning its
// trail position or -1 when none matches.
internal inline fun scanTrailPivot(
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

// Reusable scratchpad for clause decision-level operations shared across CDCL conflict analyzers and clause stores:
// distinct sorted levels, LBD counting, abstract level bitmasks, and asserting/backjump level summaries.
internal class ClauseLevelScratch {
    internal var marks = GenerationMarks(0)
    internal val scratch = IntArrayList()

    fun release() {
        marks = GenerationMarks(0)
        scratch.clear()
    }

    inline fun distinctSortedLevels(
        count: Int,
        maxLevelHint: Int = -1,
        extraLevel: Int = -1,
        onStep: () -> Boolean = { true },
        levelAt: (Int) -> Int,
    ): IntArray {
        if (count == 0 && extraLevel < 0) return emptyIntArray()
        if (maxLevelHint >= 0) marks.ensureCapacity(maxLevelHint + 1)
        marks.clear()
        scratch.clear()
        if (extraLevel >= 0) {
            marks.ensureCapacity(extraLevel + 1)
            marks.add(extraLevel)
            scratch.add(extraLevel)
        }
        for (i in 0 until count) {
            if (!onStep()) return emptyIntArray()
            val level = levelAt(i)
            if (level >= 0) {
                marks.ensureCapacity(level + 1)
                if (marks.add(level)) scratch.add(level)
            }
        }
        return scratch.toIntArray().apply { sort() }
    }

    inline fun countDistinctLevels(
        count: Int,
        minLevel: Int = 0,
        extraLevel: Int = -1,
        levelAt: (Int) -> Int,
    ): Int {
        marks.clear()
        var distinct = 0
        if (extraLevel >= minLevel) {
            marks.ensureCapacity(extraLevel + 1)
            marks.add(extraLevel)
            distinct = 1
        }
        for (i in 0 until count) {
            val level = levelAt(i)
            if (level >= minLevel) {
                marks.ensureCapacity(level + 1)
                if (marks.add(level)) distinct++
            }
        }
        return distinct
    }

    companion object {
        inline fun abstractLevelMask(
            count: Int,
            bindingTop: Int,
            onStep: () -> Boolean = { true },
            levelAt: (Int) -> Int,
        ): Long {
            var mask = 0L
            for (i in 0 until count) {
                if (!onStep()) return 0L
                val lvl = levelAt(i)
                if (lvl > bindingTop) mask = mask or (1L shl (lvl and 63))
            }
            return mask
        }

        // Summarizes a clause's levels in one pass: highest level, count of literals at that highest level,
        // and the second-highest (backjump) level.
        inline fun summarizeLevels(
            count: Int,
            levelAt: (Int) -> Int,
            onSummary: (topLevel: Int, countAtTop: Int, backjumpLevel: Int) -> Unit,
        ) {
            var top = 0
            var atTop = 0
            var backjump = 0
            for (i in 0 until count) {
                val lvl = levelAt(i)
                if (lvl > top) {
                    backjump = top
                    top = lvl
                    atTop = 1
                } else if (lvl == top) {
                    atTop++
                } else if (lvl > backjump) {
                    backjump = lvl
                }
            }
            onSummary(top, atTop, backjump)
        }
    }
}

// Reusable iterative post-order DFS scratchpad for recursive self-subsuming clause minimization
// (Sörensson and Biere, "Minimizing Learned Clauses", SAT 2009,
// https://doi.org/10.1007/978-3-642-02777-2_23).
// Per-variable byte marks are cleared strictly for touched variables so per-conflict cost stays O(visited).
internal class RecursiveMinimizationScratch {
    var marks = EMPTY_BYTE_ARRAY
    val touched = IntArrayList()
    private var sparseMarks: MutableIntIntMap? = null

    val varStack = IntArrayList()
    val idxStack = IntArrayList()
    val endStack = IntArrayList()
    val posStack = IntArrayList()
    val litStack = ArrayList<IntArray>()
    val slice = ClauseLiteralSlice()

    fun ensureMarks(size: Int): ByteArray {
        if (marks.size < size) marks = ByteArray(maxOf(size, marks.size * 2))
        return marks
    }

    private fun ensureDenseCapacity(variable: Int, denseLimit: Int): ByteArray {
        if (variable >= marks.size) {
            val grown = maxOf(variable + 1, marks.size + (marks.size ushr 1) + 16).coerceAtMost(denseLimit)
            marks = marks.copyOf(grown)
        }
        return marks
    }

    fun getMark(variable: Int, denseLimit: Int): Int {
        if (variable < marks.size) return marks[variable].toInt()
        if (variable < denseLimit) return 0
        return sparseMarks?.getOrDefault(variable, 0) ?: 0
    }

    fun setMark(variable: Int, denseLimit: Int, value: Int) {
        if (variable in 0 until denseLimit) {
            val m = ensureDenseCapacity(variable, denseLimit)
            if (m[variable].toInt() == 0 && value != 0) touched.add(variable)
            m[variable] = value.toByte()
            return
        }
        val sparse = sparseMarks ?: MutableIntIntMap().also { sparseMarks = it }
        sparse.put(variable, value)
    }

    fun clearStacks() {
        varStack.clear()
        idxStack.clear()
        endStack.clear()
        posStack.clear()
        litStack.clear()
    }

    fun clearMarks() {
        val m = marks
        for (i in 0 until touched.size) m[touched[i]] = 0
        touched.clear()
        sparseMarks?.let { if (!it.isEmpty()) it.clear() }
        clearStacks()
    }

    fun release() {
        marks = EMPTY_BYTE_ARRAY
        touched.clear()
        sparseMarks = null
        clearStacks()
    }

    fun pushSliceFrame(variable: Int, pos: Int, trackPositions: Boolean, reason: ClauseLiteralSlice) {
        varStack.add(variable)
        litStack.add(reason.data)
        idxStack.add(reason.start)
        endStack.add(reason.end)
        if (trackPositions) posStack.add(pos)
    }

    fun pushBinaryFrame(variable: Int, antecedentLit: Int) {
        varStack.add(variable)
        litStack.add(emptyIntArray())
        idxStack.add(antecedentLit)
        endStack.add(BINARY_OPEN)
    }

    fun rejectPathDense(m: ByteArray) {
        for (k in 0 until varStack.size) {
            val v = varStack[k]
            m[v] = ((m[v].toInt() and MARK_ON_PATH.inv()) or MARK_POISON).toByte()
        }
    }

    fun rejectPath(denseLimit: Int) {
        for (k in 0 until varStack.size) {
            val v = varStack[k]
            val cur = getMark(v, denseLimit)
            setMark(v, denseLimit, (cur and MARK_ON_PATH.inv()) or MARK_POISON)
        }
    }

    // Tests whether [rootVar] (with falsified literal [rootLit]) is recursively redundant against the clause anchors
    // and facts at or below [bindingTop]. All callbacks are inlined so pure-Boolean, mixed integer/Boolean, and
    // sparse open-theory callers each specialize down to zero-allocation primitive loops.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "LongParameterList", "ReturnCount")
    inline fun isRedundant(
        rootVar: Int,
        rootLit: Int,
        rootPos: Int,
        bindingTop: Int,
        abstractLevels: Long,
        denseLimit: Int,
        allowSparse: Boolean,
        trackPositions: Boolean,
        maxAllowedLevel: Int,
        onFrame: () -> Unit,
        onLiteral: () -> Boolean,
        levelOf: (Int) -> Int,
        binaryAntecedentOf: (Int) -> Int,
        positionOf: (Int) -> Int,
        isClauseAnchor: (variable: Int, literal: Int, mask: Int) -> Boolean,
        isAlreadyRedundant: (variable: Int, mask: Int) -> Boolean,
        isExtraSubsumed: (variable: Int, literal: Int) -> Boolean,
        markRedundant: (variable: Int, mask: Int) -> Unit,
        fillReason: (variable: Int, literal: Int, pos: Int, out: ClauseLiteralSlice) -> Boolean,
        isStopped: () -> Boolean,
    ): Boolean {
        val rootMask = if (allowSparse) getMark(rootVar, denseLimit) else marks[rootVar].toInt()
        if (isAlreadyRedundant(rootVar, rootMask)) return true
        if ((rootMask and MARK_POISON) != 0) return false
        val rootBin = binaryAntecedentOf(rootVar)
        clearStacks()
        if (rootBin >= 0) {
            pushBinaryFrame(rootVar, rootBin)
        } else {
            if (!fillReason(rootVar, rootLit, rootPos, slice)) {
                if (!isStopped()) {
                    if (allowSparse) setMark(rootVar, denseLimit, rootMask or MARK_POISON)
                    else marks[rootVar] = (rootMask or MARK_POISON).toByte()
                }
                return false
            }
            pushSliceFrame(rootVar, rootPos, trackPositions, slice)
        }
        if (allowSparse) setMark(rootVar, denseLimit, rootMask or MARK_ON_PATH)
        else marks[rootVar] = (rootMask or MARK_ON_PATH).toByte()

        while (!varStack.isEmpty()) {
            onFrame()
            val top = varStack.size - 1
            val v = varStack[top]
            val vPos = if (trackPositions) posStack[top] else 0
            val ant = litStack[top]
            var i = idxStack[top]
            var end = endStack[top]
            var failed = false
            var pushed = false
            while (true) {
                val antLit: Int
                val u: Int
                if (end >= 0) {
                    if (i >= end) break
                    if (!onLiteral()) {
                        clearStacks()
                        return false
                    }
                    antLit = ant[i++]
                    u = antLit ushr 1
                    if (u == v) continue
                } else if (end == BINARY_OPEN) {
                    end = BINARY_DONE
                    endStack[top] = BINARY_DONE
                    antLit = i
                    u = antLit ushr 1
                    if (u == v) break
                } else {
                    break
                }
                val uLvl = levelOf(u)
                if (uLvl <= bindingTop) continue
                val inDense = u < denseLimit
                if (!allowSparse && !inDense) {
                    if (isExtraSubsumed(u, antLit)) continue
                    failed = true
                    break
                }
                val um = if (allowSparse) getMark(u, denseLimit) else marks[u].toInt()
                if ((um and MARK_ON_PATH) != 0) {
                    failed = true
                    break
                }
                if (isClauseAnchor(u, antLit, um)) continue
                if (isAlreadyRedundant(u, um)) continue
                if (isExtraSubsumed(u, antLit)) continue
                if ((um and MARK_POISON) != 0) {
                    failed = true
                    break
                }
                if (uLvl >= maxAllowedLevel || (abstractLevels and (1L shl (uLvl and 63))) == 0L) {
                    if (allowSparse) {
                        if (uLvl < maxAllowedLevel) setMark(u, denseLimit, um or MARK_POISON)
                    } else {
                        if (um == 0) touched.add(u)
                        marks[u] = (um or MARK_POISON).toByte()
                    }
                    failed = true
                    break
                }
                val uPos = if (trackPositions) {
                    val pos = positionOf(u)
                    if (pos < 0 || pos >= vPos) {
                        failed = true
                        break
                    }
                    pos
                } else {
                    0
                }
                val uBin = binaryAntecedentOf(u)
                if (uBin >= 0) {
                    if (!allowSparse) {
                        if (um == 0) touched.add(u)
                        marks[u] = (um or MARK_ON_PATH).toByte()
                    } else {
                        setMark(u, denseLimit, um or MARK_ON_PATH)
                    }
                    if (end >= 0) idxStack[top] = i
                    pushBinaryFrame(u, uBin)
                    pushed = true
                    break
                }
                if (!fillReason(u, antLit, uPos, slice)) {
                    if (isStopped()) {
                        clearStacks()
                        return false
                    }
                    if (allowSparse) {
                        setMark(u, denseLimit, um or MARK_POISON)
                    } else {
                        if (um == 0) touched.add(u)
                        marks[u] = (um or MARK_POISON).toByte()
                    }
                    failed = true
                    break
                }
                if (allowSparse) {
                    setMark(u, denseLimit, um or MARK_ON_PATH)
                } else {
                    if (um == 0) touched.add(u)
                    marks[u] = (um or MARK_ON_PATH).toByte()
                }
                if (end >= 0) idxStack[top] = i
                pushSliceFrame(u, uPos, trackPositions, slice)
                pushed = true
                break
            }
            if (pushed) continue
            if (failed) {
                if (allowSparse) rejectPath(denseLimit) else rejectPathDense(marks)
                clearStacks()
                return false
            }
            val vm = if (allowSparse) getMark(v, denseLimit) else marks[v].toInt()
            markRedundant(v, vm)
            varStack.truncateTo(top)
            litStack.removeAt(top)
            idxStack.truncateTo(top)
            endStack.truncateTo(top)
            if (trackPositions) posStack.truncateTo(top)
        }
        return true
    }

    companion object {
        const val MARK_IN_CLAUSE = 1
        const val MARK_REDUNDANT = 2
        const val MARK_POISON = 4
        const val MARK_ON_PATH = 8
        const val MARK_DROP = 16
        const val MARK_LIT_POS = 32
        const val BINARY_OPEN = -1
        const val BINARY_DONE = -2
        private val EMPTY_BYTE_ARRAY = ByteArray(0)
    }
}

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
        if (stopped) return emptyIntArray()
        return levelScratch.distinctSortedLevels(
            count = lowerLevelLiterals.size,
            maxLevelHint = trail.decisionLevel,
            extraLevel = conflictLevel,
            onStep = ::advance,
        ) { trail.levelOf(lowerLevelLiterals[it]) }
    }

    private companion object {
        val EMPTY_INT_ARRAY = IntArray(0)
        val NO_STEP: () -> Unit = {}
    }
}
