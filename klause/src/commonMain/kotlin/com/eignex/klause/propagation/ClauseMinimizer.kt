package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

internal class ReasonSlice(
    var data: IntArray = emptyIntArray(),
    var start: Int = 0,
    var end: Int = 0,
) {
    // Always true, so a provider of slices can end with it.
    fun cover(literals: IntArray, from: Int = 0, to: Int = literals.size): Boolean {
        data = literals
        start = from
        end = to
        return true
    }
}

// Levels and antecedents are invariant during one analysis because the search path is frozen.
internal interface ReasonGraph {
    fun universeSize(): Int

    // Non-null when levels can be read directly from a flat per-variable array instead of virtual dispatch.
    val denseLevels: IntArray? get() = null

    // Non-null when binary-clause implications record their sole antecedent literal directly (-1 = non-binary).
    val denseBinaryAntecedents: IntArray? get() = null

    // ≤ 0 is a root fact.
    fun levelOf(v: Int): Int

    // Null for a decision or leaf.
    fun antecedentsOf(v: Int): IntArray?

    // Zero-allocation slice view of the clause or antecedents explaining [v]; callers skip [v] itself and do not
    // read `out` when there is none.
    fun reasonSliceOf(v: Int, out: ReasonSlice): Boolean {
        return out.cover(antecedentsOf(v) ?: return false)
    }
}

// Self-subsuming then binary-resolution minimization of every 1UIP clause. Dropping a redundant literal yields a
// strictly stronger implied clause, so the result stays an asserting nogood.
internal class ClauseMinimizer(private val state: PropagationState, private val graph: ReasonGraph) {
    // Per-variable bit-flags cleared only for variables recorded in `touched`, avoiding O(universe) fills and
    // hash-map clears on every conflict. Always all-zero on entry and exit.
    private var marks = ByteArray(0)
    private val touched = IntArrayList()
    private val sliceScratch = ReasonSlice()

    // Explicit DFS stacks for `isRedundant`, so deep implication graphs cannot overflow the call stack.
    private val redVarStack = IntArrayList()
    private val redIdxStack = IntArrayList()
    private val redEndStack = IntArrayList()
    private val redAntStack = ArrayList<IntArray>()

    // Per-root redundancy generation stamps and per-intVar clause index for mixed integer/Boolean models.
    // Pure-Boolean models never allocate these.
    private var redGen = IntArray(0)
    private var redEpoch = 0
    private val intClauseGroupHead = MutableIntIntMap()
    private var clauseIntNext = IntArray(0)
    private var clauseIntKind = ByteArray(0)
    private var clauseIntBound = LongArray(0)
    private var binDropped = BooleanArray(0)

    fun reduce(learned: IntArrayList, currentLevel: Int): IntArrayList =
        binaryMinimize(minimize(learned, currentLevel), currentLevel)

    private fun ensureMarks(size: Int): ByteArray {
        if (marks.size < size) marks = ByteArray(maxOf(size, marks.size * 2))
        return marks
    }

    private fun ensureRedGen(size: Int) {
        if (redGen.size < size) redGen = IntArray(maxOf(size, redGen.size * 2))
    }

    private fun nextRedEpoch(): Int {
        if (redEpoch == Int.MAX_VALUE) {
            redGen.fill(0)
            redEpoch = 0
        }
        return ++redEpoch
    }

    private fun ensureIntClauseScratch(size: Int) {
        if (clauseIntNext.size >= size) return
        val cap = maxOf(size, clauseIntNext.size * 2)
        clauseIntNext = IntArray(cap)
        clauseIntKind = ByteArray(cap)
        clauseIntBound = LongArray(cap)
        binDropped = BooleanArray(cap)
    }

    private fun indexIntClauseLiterals(clause: IntArrayList) {
        ensureIntClauseScratch(clause.size)
        val numBoolVars = state.numBoolVars
        val atoms = state.atoms
        val atomCount = atoms.intVar.size
        for (i in 0 until clause.size) {
            binDropped[i] = false
            val lit = clause[i]
            val v = Lit.variable(lit)
            if (v < numBoolVars) continue
            val atomId = v - numBoolVars
            if (atomId !in 0 until atomCount) continue
            val kind = atoms.kind[atomId]
            val threshold = atoms.threshold[atomId]
            val pos = Lit.isPositive(lit)
            clauseIntKind[i] = intLitNormKind(kind, threshold, pos)
            clauseIntBound[i] = intLitNormBound(kind, threshold, pos)
            val intVar = atoms.intVar[atomId]
            clauseIntNext[i] = intClauseGroupHead.getOrDefault(intVar, -1)
            intClauseGroupHead.put(intVar, i)
        }
    }

    // Recursive self-subsuming minimization (N. Sörensson, A. Biere, "Minimizing Learned Clauses", SAT 2009,
    // https://doi.org/10.1007/978-3-642-02777-2_23). The UIP literal is never dropped: the engine asserts it at
    // the backjump level.
    private fun minimize(learned: IntArrayList, currentLevel: Int): IntArrayList {
        if (learned.size <= 1) return learned
        val universeSize = graph.universeSize()
        val m = ensureMarks(universeSize)
        val denseLevels = graph.denseLevels
        val hasIntVars = state.problem.numIntVars > 0
        var abstractLevels = 0L
        val bindingTop = state.bindingTop
        touched.clear()
        if (hasIntVars) {
            ensureRedGen(universeSize)
            indexIntClauseLiterals(learned)
        }
        for (i in 0 until learned.size) {
            val lit = learned[i]
            val v = Lit.variable(lit)
            if (v < universeSize) {
                if (m[v] == 0.toByte()) touched.add(v)
                val posBit = if (Lit.isPositive(lit)) MARK_LIT_POS else 0
                m[v] = (MARK_IN_CLAUSE or posBit).toByte()
                val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
                if (lvl > bindingTop) abstractLevels = abstractLevels or (1L shl (lvl and 63))
            }
        }
        var dropped = 0
        try {
            for (i in 0 until learned.size) {
                val v = Lit.variable(learned[i])
                if (v >= universeSize) continue
                val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
                if (lvl == currentLevel) continue
                val redundant = if (hasIntVars) {
                    isRedundantInt(v, m, universeSize, abstractLevels, learned, nextRedEpoch())
                } else {
                    isRedundantBool(v, m, universeSize, abstractLevels)
                }
                if (redundant) {
                    // Clearing MARK_IN_CLAUSE ensures subsequent roots cannot rely on a literal already dropped.
                    val base = if (hasIntVars) m[v].toInt() and MARK_IN_CLAUSE.inv() else m[v].toInt()
                    m[v] = (base or MARK_DROP).toByte()
                    dropped++
                }
            }
            if (dropped == 0) return learned
            val out = IntArrayList(learned.size - dropped)
            for (i in 0 until learned.size) {
                val lit = learned[i]
                val v = Lit.variable(lit)
                if (v >= universeSize || (m[v].toInt() and MARK_DROP) == 0) out.add(lit)
            }
            return out
        } finally {
            for (i in 0 until touched.size) m[touched[i]] = 0
            touched.clear()
            if (!intClauseGroupHead.isEmpty()) intClauseGroupHead.clear()
        }
    }

    // For the asserting literal `u`, every binary clause `(u ∨ x)` drops `¬x` (or any stronger same-variable
    // integer literal implying `¬x`) by one resolution step: `C ⊗ (u ∨ x)` removes the literal since `u ∈ C`.
    // Every removal is justified by the never-removed UIP literal, so removals cannot interact and the clause
    // stays asserting.
    @Suppress("ReturnCount")
    private fun binaryMinimize(clause: IntArrayList, currentLevel: Int): IntArrayList {
        if (clause.size <= 2 || !state.hasBinaryClauses) return clause
        val denseLevels = graph.denseLevels
        var uip = 0
        var uipCount = 0
        for (i in 0 until clause.size) {
            val l = clause[i]
            val v = Lit.variable(l)
            val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
            if (lvl == currentLevel) {
                uip = l
                uipCount++
            }
        }
        if (uipCount != 1) return clause
        if (state.problem.numIntVars > 0) return binaryMinimizeMixed(clause, uip)
        if (Lit.variable(uip) >= state.numBoolVars) return clause

        val universeSize = graph.universeSize()
        val m = ensureMarks(universeSize)
        for (i in 0 until clause.size) {
            val lit = clause[i]
            val v = Lit.variable(lit)
            if (v < universeSize) m[v] = if (Lit.isPositive(lit)) BIN_POS else BIN_NEG
        }
        var dropped = 0
        try {
            state.forEachBinaryPartner(uip) { x ->
                val neg = x xor 1 // ¬x
                val v = Lit.variable(neg)
                if (neg != uip && v < universeSize) {
                    val expected = if (Lit.isPositive(neg)) BIN_POS else BIN_NEG
                    if (m[v] == expected) {
                        m[v] = BIN_DROP
                        dropped++
                    }
                }
            }
            if (dropped == 0) return clause
            val out = IntArrayList(clause.size - dropped)
            for (i in 0 until clause.size) {
                val lit = clause[i]
                val v = Lit.variable(lit)
                // A var appears once in a clause, so the marked var is exactly the removable literal.
                if (lit == uip || v >= universeSize || m[v] != BIN_DROP) out.add(lit)
            }
            return out
        } finally {
            for (i in 0 until clause.size) {
                val v = Lit.variable(clause[i])
                if (v < universeSize) m[v] = 0
            }
        }
    }

    @Suppress("ReturnCount")
    private fun binaryMinimizeMixed(clause: IntArrayList, uip: Int): IntArrayList {
        val universeSize = graph.universeSize()
        val numBoolVars = state.numBoolVars
        val atoms = state.atoms
        val atomCount = atoms.intVar.size
        val m = ensureMarks(universeSize)
        indexIntClauseLiterals(clause)
        for (i in 0 until clause.size) {
            val lit = clause[i]
            val v = Lit.variable(lit)
            if (v < numBoolVars && v < universeSize) m[v] = if (Lit.isPositive(lit)) BIN_POS else BIN_NEG
        }
        var dropped = 0
        fun applyPartner(x: Int) {
            val neg = x xor 1 // ¬x
            if (neg == uip) return
            val v = Lit.variable(neg)
            if (v < numBoolVars) {
                if (v < universeSize) {
                    val expected = if (Lit.isPositive(neg)) BIN_POS else BIN_NEG
                    if (m[v] == expected) {
                        m[v] = BIN_DROP
                        dropped++
                    }
                }
                return
            }
            val atomId = v - numBoolVars
            if (atomId !in 0 until atomCount) return
            val intVar = atoms.intVar[atomId]
            var idx = intClauseGroupHead.getOrDefault(intVar, -1)
            if (idx < 0) return
            val kind = atoms.kind[atomId]
            val threshold = atoms.threshold[atomId]
            val pos = Lit.isPositive(neg)
            val negKind = intLitNormKind(kind, threshold, pos)
            val negBound = intLitNormBound(kind, threshold, pos)
            while (idx >= 0) {
                if (clause[idx] != uip && !binDropped[idx] &&
                    intLitImplies(clauseIntKind[idx], clauseIntBound[idx], negKind, negBound)
                ) {
                    binDropped[idx] = true
                    dropped++
                }
                idx = clauseIntNext[idx]
            }
        }
        try {
            state.forEachBinaryPartner(uip, ::applyPartner)
            if (Lit.variable(uip) >= numBoolVars) {
                val dual = state.findDualBoundAtomLit(uip)
                if (dual != Lit.NONE) state.forEachBinaryPartner(dual, ::applyPartner)
            }
            if (dropped == 0) return clause
            val out = IntArrayList(clause.size - dropped)
            for (i in 0 until clause.size) {
                val lit = clause[i]
                val v = Lit.variable(lit)
                val kept = when {
                    lit == uip -> true
                    v < numBoolVars -> v >= universeSize || m[v] != BIN_DROP
                    else -> !binDropped[i]
                }
                if (kept) out.add(lit)
            }
            return out
        } finally {
            for (i in 0 until clause.size) {
                val v = Lit.variable(clause[i])
                if (v < numBoolVars && v < universeSize) m[v] = 0
            }
            if (!intClauseGroupHead.isEmpty()) intClauseGroupHead.clear()
        }
    }

    // True iff integer literal [antLit] is identically false or subsumed by a kept, off-path clause literal on the
    // same integer variable. Excluding on-path literals (which always includes the root being tested) prevents
    // self-justification such as a snapped bound subsuming its own prior-bound and hole premises.
    @Suppress("ReturnCount")
    private fun isSubsumedByKept(
        antLit: Int,
        m: ByteArray,
        universeSize: Int,
        learned: IntArrayList,
    ): Boolean {
        val atomId = Lit.variable(antLit) - state.numBoolVars
        val atoms = state.atoms
        if (atomId !in 0 until atoms.intVar.size) return false
        val kind = atoms.kind[atomId]
        val threshold = atoms.threshold[atomId]
        val pos = Lit.isPositive(antLit)
        val nk = intLitNormKind(kind, threshold, pos)
        if (nk == INT_LIT_FALSE) return true
        if (intClauseGroupHead.isEmpty()) return false
        val intVar = atoms.intVar[atomId]
        var idx = intClauseGroupHead.getOrDefault(intVar, -1)
        if (idx < 0) return false
        val nb = intLitNormBound(kind, threshold, pos)
        while (idx >= 0) {
            val kv = Lit.variable(learned[idx])
            val activeAnchor = kv >= universeSize || run {
                val km = m[kv].toInt()
                (km and MARK_IN_CLAUSE) != 0 && (km and MARK_ON_PATH) == 0
            }
            if (activeAnchor && intLitImplies(nk, nb, clauseIntKind[idx], clauseIntBound[idx])) return true
            idx = clauseIntNext[idx]
        }
        return false
    }

    // Redundant iff every antecedent chain ends in a kept clause literal, a subsuming same-variable clause
    // literal, or a level-0 fact. Using a fresh [epoch] per root and clearing MARK_IN_CLAUSE on each drop keeps
    // resolution strictly cycle-free even across same-variable integer channeling edges.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "LongParameterList", "ReturnCount")
    private fun isRedundantInt(
        root: Int,
        m: ByteArray,
        universeSize: Int,
        abstractLevels: Long,
        learned: IntArrayList,
        epoch: Int,
    ): Boolean {
        val numBoolVars = state.numBoolVars
        val bindingTop = state.bindingTop
        val rootMask = m[root].toInt()
        if ((rootMask and MARK_POISON) != 0) return false
        if (!graph.reasonSliceOf(root, sliceScratch)) {
            m[root] = (rootMask or MARK_POISON).toByte()
            return false
        }
        redVarStack.clear()
        redIdxStack.clear()
        redEndStack.clear()
        redAntStack.clear()
        pushSliceFrame(root, sliceScratch)
        m[root] = (rootMask or MARK_ON_PATH).toByte()
        while (!redVarStack.isEmpty()) {
            state.finiteWork.check()
            val top = redVarStack.size - 1
            val v = redVarStack[top]
            val ant = redAntStack[top]
            var i = redIdxStack[top]
            val end = redEndStack[top]
            var failed = false
            var pushed = false
            while (i < end) {
                val antLit = ant[i++]
                val u = Lit.variable(antLit)
                if (u == v) continue
                val uLvl = graph.levelOf(u)
                if (uLvl <= bindingTop) continue
                if (u < universeSize) {
                    val um = m[u].toInt()
                    if ((um and MARK_ON_PATH) != 0) {
                        failed = true
                        break
                    }
                    if ((um and MARK_IN_CLAUSE) != 0 &&
                        ((um and MARK_LIT_POS) != 0) == Lit.isPositive(antLit)
                    ) {
                        continue
                    }
                    if (redGen[u] == epoch) continue
                }
                if (u >= numBoolVars && isSubsumedByKept(antLit, m, universeSize, learned)) continue
                if (u >= universeSize) {
                    failed = true
                    break
                }
                val um = m[u].toInt()
                if ((um and MARK_POISON) != 0) {
                    failed = true
                    break
                }
                if ((abstractLevels and (1L shl (uLvl and 63))) == 0L) {
                    if (um == 0) touched.add(u)
                    m[u] = (um or MARK_POISON).toByte()
                    failed = true
                    break
                }
                if (!graph.reasonSliceOf(u, sliceScratch)) {
                    if (um == 0) touched.add(u)
                    m[u] = (um or MARK_POISON).toByte()
                    failed = true
                    break
                }
                if (um == 0) touched.add(u)
                m[u] = (um or MARK_ON_PATH).toByte()
                redIdxStack[top] = i
                pushSliceFrame(u, sliceScratch)
                pushed = true
                break
            }
            if (pushed) continue
            if (failed) {
                rejectPath(m)
                return false
            }
            m[v] = (m[v].toInt() and MARK_ON_PATH.inv()).toByte()
            redGen[v] = epoch
            redVarStack.truncateTo(top)
            redAntStack.removeAt(top)
            redIdxStack.truncateTo(top)
            redEndStack.truncateTo(top)
        }
        return true
    }

    // Pure-Boolean fast path: redundant iff every antecedent chain ends in a clause literal or a level-0 fact;
    // a decision leaf or a level absent from the learned clause's abstract level mask makes it non-redundant.
    private fun isRedundantBool(root: Int, m: ByteArray, universeSize: Int, abstractLevels: Long): Boolean {
        val denseLevels = graph.denseLevels
        val binAnts = graph.denseBinaryAntecedents
        val bindingTop = state.bindingTop
        val rootMask = m[root].toInt()
        if ((rootMask and MARK_REDUNDANT) != 0) return true
        if ((rootMask and MARK_POISON) != 0) return false
        val rootBin = binAnts?.get(root) ?: -1
        // Iterative post-order DFS: recursion overflows the call stack on deep graphs.
        redVarStack.clear()
        redIdxStack.clear()
        redEndStack.clear()
        redAntStack.clear()
        if (rootBin >= 0) {
            pushBinaryFrame(root, rootBin)
        } else {
            if (!graph.reasonSliceOf(root, sliceScratch)) {
                m[root] = (rootMask or MARK_POISON).toByte()
                return false
            }
            pushSliceFrame(root, sliceScratch)
        }
        m[root] = (rootMask or MARK_ON_PATH).toByte()
        while (!redVarStack.isEmpty()) {
            state.finiteWork.check()
            val top = redVarStack.size - 1
            val v = redVarStack[top]
            val ant = redAntStack[top]
            var i = redIdxStack[top]
            var end = redEndStack[top]
            var failed = false
            var pushed = false
            while (true) {
                val u: Int
                if (end >= 0) {
                    if (i >= end) break
                    u = Lit.variable(ant[i])
                    i++
                    if (u == v) continue
                } else if (end == BINARY_OPEN) {
                    end = BINARY_DONE
                    redEndStack[top] = BINARY_DONE
                    u = Lit.variable(i)
                    if (u == v) break
                } else {
                    break
                }
                val uLvl = if (denseLevels != null) denseLevels[u] else graph.levelOf(u)
                if (uLvl <= bindingTop) continue
                if (u >= universeSize) {
                    failed = true
                    break
                }
                val um = m[u].toInt()
                // A back-edge is a cycle and cannot be proven redundant, even when it returns to `root`.
                if ((um and MARK_ON_PATH) != 0) {
                    failed = true
                    break
                }
                if ((um and (MARK_IN_CLAUSE or MARK_REDUNDANT)) != 0) continue
                // If the learned clause has no literal at `u`'s decision level, an antecedent chain from `u`
                // cannot terminate solely in clause literals and level-0 facts.
                if ((abstractLevels and (1L shl (uLvl and 63))) == 0L) {
                    if (um == 0) touched.add(u)
                    m[u] = (um or MARK_POISON).toByte()
                    failed = true
                    break
                }
                if ((um and MARK_POISON) != 0) {
                    failed = true
                    break
                }
                val uBin = binAnts?.get(u) ?: -1
                if (uBin >= 0) {
                    if (um == 0) touched.add(u)
                    m[u] = (um or MARK_ON_PATH).toByte()
                    if (end >= 0) redIdxStack[top] = i
                    pushBinaryFrame(u, uBin)
                    pushed = true
                    break
                }
                if (!graph.reasonSliceOf(u, sliceScratch)) {
                    if (um == 0) touched.add(u)
                    m[u] = (um or MARK_POISON).toByte()
                    failed = true
                    break
                }
                if (um == 0) touched.add(u)
                m[u] = (um or MARK_ON_PATH).toByte()
                if (end >= 0) redIdxStack[top] = i // resume here once the child frame completes
                pushSliceFrame(u, sliceScratch)
                pushed = true
                break
            }
            if (pushed) continue
            if (failed) {
                // A non-redundant antecedent makes every ancestor on the path non-redundant.
                rejectPath(m)
                return false
            }
            m[v] = ((m[v].toInt() and MARK_ON_PATH.inv()) or MARK_REDUNDANT).toByte()
            redVarStack.truncateTo(top)
            redAntStack.removeAt(top)
            redIdxStack.truncateTo(top)
            redEndStack.truncateTo(top)
        }
        return true
    }

    private fun pushBinaryFrame(variable: Int, antecedentLit: Int) {
        redVarStack.add(variable)
        redAntStack.add(emptyIntArray())
        redIdxStack.add(antecedentLit)
        redEndStack.add(BINARY_OPEN)
    }

    private fun pushSliceFrame(variable: Int, slice: ReasonSlice) {
        redVarStack.add(variable)
        redAntStack.add(slice.data)
        redIdxStack.add(slice.start)
        redEndStack.add(slice.end)
    }

    private fun rejectPath(m: ByteArray) {
        for (k in 0 until redVarStack.size) {
            val v = redVarStack[k]
            m[v] = ((m[v].toInt() and MARK_ON_PATH.inv()) or MARK_POISON).toByte()
        }
    }

    private companion object {
        const val MARK_IN_CLAUSE = 1
        const val MARK_REDUNDANT = 2
        const val MARK_POISON = 4
        const val MARK_ON_PATH = 8
        const val MARK_DROP = 16
        const val MARK_LIT_POS = 32
        const val BIN_POS: Byte = 1
        const val BIN_NEG: Byte = 2
        const val BIN_DROP: Byte = 4
        const val BINARY_OPEN = -1
        const val BINARY_DONE = -2
    }
}
