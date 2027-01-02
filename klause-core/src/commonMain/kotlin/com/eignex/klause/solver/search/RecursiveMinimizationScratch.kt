package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Reusable iterative post-order DFS scratchpad for recursive self-subsuming clause minimization
// (Sörensson and Biere, "Minimizing Learned Clauses", SAT 2009,
// https://doi.org/10.1007/978-3-642-02777-2_23).
// Per-variable byte marks are cleared strictly for touched variables so per-conflict cost stays O(visited).
@InternalKlauseApi
class RecursiveMinimizationScratch {
    var marks = EMPTY_BYTE_ARRAY
    val touched = IntArrayList()
    private var sparseMarks: MutableIntIntMap? = null

    val varStack = IntArrayList()
    val skipVarStack = IntArrayList()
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

    fun readMark(variable: Int, denseLimit: Int, allowSparse: Boolean): Int =
        if (allowSparse) getMark(variable, denseLimit) else marks[variable].toInt()

    fun writeMark(variable: Int, denseLimit: Int, allowSparse: Boolean, current: Int, value: Int) {
        if (allowSparse) {
            setMark(variable, denseLimit, value)
        } else {
            if (current == 0 && value != 0) touched.add(variable)
            marks[variable] = value.toByte()
        }
    }

    fun clearStacks() {
        varStack.clear()
        skipVarStack.clear()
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
        skipVarStack.add(if (reason.excludedVar >= 0) reason.excludedVar else variable)
        litStack.add(reason.data)
        idxStack.add(reason.start)
        endStack.add(reason.end)
        if (trackPositions) posStack.add(pos)
    }

    fun pushBinaryFrame(variable: Int, antecedentLit: Int) {
        varStack.add(variable)
        skipVarStack.add(variable)
        litStack.add(emptyIntArray())
        idxStack.add(antecedentLit)
        endStack.add(BINARY_OPEN)
    }

    fun rejectPath(denseLimit: Int, allowSparse: Boolean) {
        for (k in 0 until varStack.size) {
            val v = varStack[k]
            val cur = readMark(v, denseLimit, allowSparse)
            writeMark(v, denseLimit, allowSparse, cur, (cur and MARK_ON_PATH.inv()) or MARK_POISON)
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
        val rootMask = readMark(rootVar, denseLimit, allowSparse)
        if (isAlreadyRedundant(rootVar, rootMask)) return true
        if ((rootMask and MARK_POISON) != 0) return false
        val rootBin = binaryAntecedentOf(rootVar)
        clearStacks()
        if (rootBin >= 0) {
            pushBinaryFrame(rootVar, rootBin)
        } else {
            if (!fillReason(rootVar, rootLit, rootPos, slice)) {
                if (!isStopped()) writeMark(rootVar, denseLimit, allowSparse, rootMask, rootMask or MARK_POISON)
                return false
            }
            pushSliceFrame(rootVar, rootPos, trackPositions, slice)
        }
        writeMark(rootVar, denseLimit, allowSparse, rootMask, rootMask or MARK_ON_PATH)

        while (!varStack.isEmpty()) {
            onFrame()
            val top = varStack.size - 1
            val v = varStack[top]
            val skipVar = skipVarStack[top]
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
                    if (u == v || u == skipVar) continue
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
                if (!allowSparse && u >= denseLimit) {
                    if (isExtraSubsumed(u, antLit)) continue
                    failed = true
                    break
                }
                val um = readMark(u, denseLimit, allowSparse)
                if ((um and MARK_ON_PATH) != 0) {
                    failed = true
                    break
                }
                if (isClauseAnchor(u, antLit, um) || isAlreadyRedundant(u, um) || isExtraSubsumed(u, antLit)) continue
                if ((um and MARK_POISON) != 0) {
                    failed = true
                    break
                }
                if (uLvl >= maxAllowedLevel || (abstractLevels and (1L shl (uLvl and 63))) == 0L) {
                    if (!allowSparse || uLvl < maxAllowedLevel) {
                        writeMark(u, denseLimit, allowSparse, um, um or MARK_POISON)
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
                    writeMark(u, denseLimit, allowSparse, um, um or MARK_ON_PATH)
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
                    writeMark(u, denseLimit, allowSparse, um, um or MARK_POISON)
                    failed = true
                    break
                }
                writeMark(u, denseLimit, allowSparse, um, um or MARK_ON_PATH)
                if (end >= 0) idxStack[top] = i
                pushSliceFrame(u, uPos, trackPositions, slice)
                pushed = true
                break
            }
            if (pushed) continue
            if (failed) {
                rejectPath(denseLimit, allowSparse)
                clearStacks()
                return false
            }
            markRedundant(v, readMark(v, denseLimit, allowSparse))
            varStack.truncateTo(top)
            skipVarStack.truncateTo(top)
            litStack.removeAt(top)
            idxStack.truncateTo(top)
            endStack.truncateTo(top)
            if (trackPositions) posStack.truncateTo(top)
        }
        return true
    }

    @InternalKlauseApi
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
