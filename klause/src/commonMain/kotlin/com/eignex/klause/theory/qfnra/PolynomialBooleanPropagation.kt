package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.UNASSIGNED
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList

internal enum class BooleanDecideOutcome { DECIDED, COMPLETE, RESTARTED, ASSUMPTION_CONFLICT }

// CDCL Boolean engine over a Tseitin-encoded [FormulaNode] DAG: two-watched literals with blockers,
// first-UIP conflict analysis with recursive clause minimization, VSIDS over leaf variables,
// phase saving, Luby restarts, learned-clause reduction and assumption-core extraction.
@Suppress("TooManyFunctions")
internal class PolynomialBooleanPropagation(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    private val arithmetic: PolynomialArithmetic,
    @Suppress("UNUSED_PARAMETER") skipConfirmedParents: Boolean = false,
    private val trackWitnesses: Boolean = false,
    private val assumptions: IntArray = EMPTY_INT_ARRAY,
    private val onBacktrack: ((Int) -> Unit)? = null,
    private val onSignExclusionUse: ((Boolean) -> Unit)? = null,
) {
    private val values = IntArray(nodes.size) { UNASSIGNED }
    private val levels = IntArray(nodes.size)
    private val reasons = IntArray(nodes.size) { NO_REASON }
    private val savedPhase = IntArray(nodes.size) { FALSE }
    private val trail = IntArrayList()
    private val trailLim = IntArrayList()
    private var qhead = 0

    private val boolLeaves = IntArrayList()
    private val atomLeaves = IntArrayList()
    private val nodeToLeaf = IntArray(nodes.size) { -1 }
    private var boolHeap: IndexedMaxHeap? = null
    private var atomHeap: IndexedMaxHeap? = null
    private var varIncrement = 1.0

    private val clauses = ArrayList<IntArray?>()

    // Packed metadata: bits 0..1 = kind, bit 2 = sign-clause used flag, bits 3..30 = LBD.
    private val clauseMeta = IntArrayList()
    private val watches = arrayOfNulls<IntArrayList>(nodes.size * 2)

    private val seen = IntArray(nodes.size)
    private var seenStamp = 0
    private val levelSeen = IntArray(nodes.size + 2)
    private var levelStamp = 0
    private val minMark = IntArray(nodes.size)
    private var minStamp = 0
    private val minStack = IntArrayList()
    private val minVisited = IntArrayList()
    private val learnedScratch = IntArrayList()
    private val dedupScratch = IntArrayList()

    private var witnesses: PolynomialBooleanWitness? = null
    private var conflicts = 0L
    private var conflictsSinceRestart = 0L
    private var restartIndex = 1L
    private var restartLimit = QFNRA_CDCL_RESTART_BASE
    private var learnedActiveCount = 0
    private var learnedLimit = QFNRA_CDCL_INITIAL_LEARNED_LIMIT
    private var assumptionConflict: IntArray = EMPTY_INT_ARRAY

    val trailSize: Int get() = trail.size
    val currentLevel: Int get() = trailLim.size
    val hasPending: Boolean get() = qhead < trail.size
    val conflictAssumptionIndices: IntArray get() = assumptionConflict
    var numericChanges: Long = 0
        private set

    fun value(index: Int): Int = values[index]

    fun decisionLevel(index: Int): Int = levels[index]

    fun trailAt(position: Int): Int = trail[position]

    fun witnessed(index: Int): Boolean = checkNotNull(witnesses).witnessed(index)

    fun initialize(): Boolean {
        if (trackWitnesses) buildWitnessTracker()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.BooleanVariable) registerLeaf(index)
        }
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.Atom) registerLeaf(index)
        }
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (!encodeNode(index, node)) return false
        }
        return assign(root, TRUE)
    }

    // Constant predicates have the same truth at every point.
    fun assignConstantAtoms(atoms: List<PolynomialAtom>): Boolean {
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val atom = atoms[node.atom]
            if (atom.polynomial.mainVariable != null) continue
            val sign = atom.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
            if (!assign(index, if (atom.holds(sign)) TRUE else FALSE)) return false
        }
        return true
    }

    // The atoms with a value, each stated so that it holds.
    fun assignedAtoms(atoms: List<PolynomialAtom>): List<PolynomialAtom> {
        val result = ArrayList<PolynomialAtom>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val value = values[index]
            if (value == UNASSIGNED) continue
            val atom = atoms[node.atom]
            result.add(if (value == TRUE) atom else atom.complemented())
        }
        return result
    }

    fun assign(index: Int, value: Int): Boolean {
        arithmetic.step()
        val current = values[index]
        if (current != UNASSIGNED) return current == value
        assignInternal(index, value, NO_REASON)
        return true
    }

    fun propagate(): Boolean = propagateConflict() == NO_CONFLICT

    fun propagateConflict(): Int {
        while (qhead < trail.size) {
            arithmetic.step()
            val node = trail[qhead++]
            val falseLit = (node shl 1) or (values[node] xor 1)
            val list = watches[falseLit] ?: continue
            var read = 0
            var write = 0
            val count = list.size
            while (read < count) {
                val id = list[read]
                val blocker = list[read + 1]
                read += WATCH_STRIDE
                arithmetic.step()
                val clause = clauses[id] ?: continue
                if (isTrue(blocker)) {
                    list[write] = id
                    list[write + 1] = blocker
                    write += WATCH_STRIDE
                    continue
                }
                if (clause[0] == falseLit) {
                    clause[0] = clause[1]
                    clause[1] = falseLit
                }
                val first = clause[0]
                if (isTrue(first)) {
                    list[write] = id
                    list[write + 1] = first
                    write += WATCH_STRIDE
                    continue
                }
                val replacement = findReplacement(clause)
                if (replacement >= 0) {
                    clause[1] = clause[replacement]
                    clause[replacement] = falseLit
                    addWatch(clause[1], id, first)
                    continue
                }
                list[write] = id
                list[write + 1] = first
                write += WATCH_STRIDE
                noteClauseUsed(id)
                if (isFalse(first)) {
                    while (read < count) {
                        list[write++] = list[read++]
                    }
                    list.truncateTo(write)
                    qhead = trail.size
                    return id
                }
                assignInternal(first ushr 1, first and 1, id)
            }
            list.truncateTo(write)
        }
        return NO_CONFLICT
    }

    fun analyzeAndBackjump(conflictId: Int): Boolean {
        if (currentLevel == 0) return false
        val conflictClause = clauses[conflictId] ?: return false
        val stamp = nextSeenStamp()
        learnedScratch.clear()
        learnedScratch.add(0)
        var counter = 0

        fun ingest(clause: IntArray, skipVar: Int) {
            for (i in clause.indices) {
                arithmetic.step()
                val lit = clause[i]
                val v = lit ushr 1
                if (v == skipVar) continue
                val lvl = levels[v]
                if (lvl == 0 || seen[v] == stamp) continue
                seen[v] = stamp
                bumpLeaf(v)
                if (lvl == currentLevel) counter++ else learnedScratch.add(lit)
            }
        }

        ingest(conflictClause, -1)
        var trailIdx = trail.size - 1
        var pivot = -1
        while (true) {
            arithmetic.step()
            while (seen[trail[trailIdx]] != stamp) {
                arithmetic.step()
                trailIdx--
            }
            pivot = trail[trailIdx--]
            counter--
            if (counter == 0) break
            val reasonId = reasons[pivot]
            check(reasonId >= 0)
            val reasonClause = checkNotNull(clauses[reasonId])
            ingest(reasonClause, pivot)
        }
        val uipLit = (pivot shl 1) or (values[pivot] xor 1)
        learnedScratch[0] = uipLit
        minimizeLearned(stamp)
        val size = learnedScratch.size
        val assertLevel: Int
        val lbd: Int
        if (size == 1) {
            assertLevel = 0
            lbd = 1
        } else {
            var maxIdx = 1
            var maxLvl = levels[learnedScratch[1] ushr 1]
            for (i in 2 until size) {
                arithmetic.step()
                val lvl = levels[learnedScratch[i] ushr 1]
                if (lvl > maxLvl) {
                    maxLvl = lvl
                    maxIdx = i
                }
            }
            if (maxIdx != 1) {
                val tmp = learnedScratch[1]
                learnedScratch[1] = learnedScratch[maxIdx]
                learnedScratch[maxIdx] = tmp
            }
            assertLevel = maxLvl
            lbd = computeLbd()
        }
        decayActivities()
        backtrackTo(assertLevel)
        if (size == 1) {
            assignInternal(uipLit ushr 1, uipLit and 1, NO_REASON)
        } else {
            val learnedClause = learnedScratch.toIntArray()
            val learnedId = addClauseInternal(learnedClause, KIND_LEARNED, lbd)
            assignInternal(uipLit ushr 1, uipLit and 1, learnedId)
        }
        conflicts++
        conflictsSinceRestart++
        return true
    }

    // Adds a permanent clause falsified under the current trail (e.g. a region blocking cube or numeric core)
    // and resolves it via CDCL backjumping. Returns false when the remaining search space is exhausted.
    fun addExternalConflict(rawLits: IntArray, isSignExclusion: Boolean): Boolean {
        val stamp = nextSeenStamp()
        dedupScratch.clear()
        for (i in rawLits.indices) {
            arithmetic.step()
            val lit = rawLits[i]
            val v = lit ushr 1
            if (levels[v] == 0 && isFalse(lit)) continue
            if (seen[v] == stamp) continue
            seen[v] = stamp
            dedupScratch.add(lit)
        }
        val count = dedupScratch.size
        if (count == 0) return false
        if (count == 1) {
            val unitLit = dedupScratch[0]
            bumpLeaf(unitLit ushr 1)
            decayActivities()
            backtrackTo(0)
            if (isFalse(unitLit)) return false
            if (!isTrue(unitLit)) assignInternal(unitLit ushr 1, unitLit and 1, NO_REASON)
            conflicts++
            conflictsSinceRestart++
            return true
        }
        val clause = dedupScratch.toIntArray()
        placeHighestLevelsFirst(clause)
        val firstLevel = levels[clause[0] ushr 1]
        val secondLevel = levels[clause[1] ushr 1]
        if (firstLevel == 0) return false
        val kind = if (isSignExclusion) KIND_SIGN else KIND_REGION
        if (firstLevel > secondLevel) {
            val id = addClauseInternal(clause, kind, lbd = 0)
            for (i in clause.indices) bumpLeaf(clause[i] ushr 1)
            decayActivities()
            backtrackTo(secondLevel)
            assignInternal(clause[0] ushr 1, clause[0] and 1, id)
            conflicts++
            conflictsSinceRestart++
            return true
        }
        if (currentLevel > firstLevel) backtrackTo(firstLevel)
        val id = addClauseInternal(clause, kind, lbd = 0)
        return analyzeAndBackjump(id)
    }

    fun assumeNext(): BooleanDecideOutcome {
        while (currentLevel < assumptions.size) {
            arithmetic.step()
            val p = assumptions[currentLevel]
            if (isTrue(p)) {
                trailLim.add(trail.size)
                continue
            }
            if (isFalse(p)) {
                assumptionConflict = computeAssumptionConflict(p, currentLevel)
                return BooleanDecideOutcome.ASSUMPTION_CONFLICT
            }
            trailLim.add(trail.size)
            assignInternal(p ushr 1, p and 1, NO_REASON)
            return BooleanDecideOutcome.DECIDED
        }
        return BooleanDecideOutcome.COMPLETE
    }

    fun decideNext(allowRestart: Boolean = true): BooleanDecideOutcome {
        if (allowRestart && currentLevel > assumptions.size && conflictsSinceRestart >= restartLimit) {
            backtrackTo(0)
            conflictsSinceRestart = 0L
            restartIndex++
            restartLimit = luby(restartIndex) * QFNRA_CDCL_RESTART_BASE
            if (learnedActiveCount > learnedLimit) reduceLearnedClauses()
            return BooleanDecideOutcome.RESTARTED
        }
        if (currentLevel < assumptions.size) {
            when (val assumed = assumeNext()) {
                BooleanDecideOutcome.DECIDED, BooleanDecideOutcome.ASSUMPTION_CONFLICT -> return assumed
                BooleanDecideOutcome.COMPLETE, BooleanDecideOutcome.RESTARTED -> Unit
            }
        }
        if (trackWitnesses && witnessed(root)) return BooleanDecideOutcome.COMPLETE
        val leaf = pickUnassignedLeaf() ?: return BooleanDecideOutcome.COMPLETE
        arithmetic.step()
        trailLim.add(trail.size)
        assignInternal(leaf, savedPhase[leaf], NO_REASON)
        return BooleanDecideOutcome.DECIDED
    }

    // Runs standalone CDCL to decide satisfiability of the formula (under any configured assumptions).
    fun solveBoolean(): Boolean {
        if (!initialize()) return false
        while (true) {
            arithmetic.step()
            val conflict = propagateConflict()
            if (conflict != NO_CONFLICT) {
                if (!analyzeAndBackjump(conflict)) return false
                continue
            }
            when (decideNext()) {
                BooleanDecideOutcome.DECIDED, BooleanDecideOutcome.RESTARTED -> Unit
                BooleanDecideOutcome.COMPLETE -> return true
                BooleanDecideOutcome.ASSUMPTION_CONFLICT -> return false
            }
        }
    }

    // Traces a subset of assigned nodes back through reason clauses to the assumption indices that forced them.
    fun assumptionCoreForNodes(coreNodes: IntArray): IntArray {
        if (assumptions.isEmpty() || trailLim.isEmpty()) return EMPTY_INT_ARRAY
        val stamp = nextSeenStamp()
        val result = IntArrayList()
        for (i in coreNodes.indices) {
            arithmetic.step()
            val node = coreNodes[i]
            if (levels[node] > 0) seen[node] = stamp
        }
        collectAssumptionReasons(stamp, result)
        return result.toIntArray()
    }

    fun backtrackTo(targetLevel: Int) {
        if (targetLevel >= currentLevel) return
        val mark = trailLim[targetLevel]
        trailLim.truncateTo(targetLevel)
        val bHeap = boolHeap
        val aHeap = atomHeap
        while (trail.size > mark) {
            arithmetic.step()
            val last = trail.size - 1
            val node = trail[last]
            trail.truncateTo(last)
            savedPhase[node] = values[node]
            values[node] = UNASSIGNED
            levels[node] = 0
            reasons[node] = NO_REASON
            witnesses?.changed(node)
            val leafNode = nodes[node]
            if (leafNode is FormulaNode.Atom) numericChanges++
            val leafIdx = nodeToLeaf[node]
            if (leafIdx >= 0) {
                val heap = if (leafNode is FormulaNode.BooleanVariable) bHeap else aHeap
                if (heap != null && !heap.contains(leafIdx)) heap.restore(leafIdx)
            }
        }
        qhead = trail.size
        onBacktrack?.invoke(mark)
    }

    private fun computeAssumptionConflict(falsifiedAssumption: Int, assumptionIndex: Int): IntArray {
        val stamp = nextSeenStamp()
        val result = IntArrayList()
        result.add(assumptionIndex)
        val node = falsifiedAssumption ushr 1
        if (levels[node] > 0 && trailLim.size > 0) {
            seen[node] = stamp
            collectAssumptionReasons(stamp, result)
        }
        return result.toIntArray()
    }

    private fun collectAssumptionReasons(stamp: Int, result: IntArrayList) {
        val levelOneStart = trailLim[0]
        for (pos in trail.size - 1 downTo levelOneStart) {
            arithmetic.step()
            val node = trail[pos]
            if (seen[node] != stamp) continue
            val reasonId = reasons[node]
            if (reasonId == NO_REASON) {
                val lvl = levels[node]
                if (lvl in 1..assumptions.size) result.add(lvl - 1)
            } else {
                val clause = clauses[reasonId] ?: continue
                for (i in clause.indices) {
                    arithmetic.step()
                    val v = clause[i] ushr 1
                    if (levels[v] > 0) seen[v] = stamp
                }
            }
        }
    }

    private fun minimizeLearned(seenMark: Int) {
        val lStamp = nextLevelStamp()
        for (i in 1 until learnedScratch.size) {
            arithmetic.step()
            levelSeen[levels[learnedScratch[i] ushr 1]] = lStamp
        }
        var write = 1
        for (i in 1 until learnedScratch.size) {
            arithmetic.step()
            val lit = learnedScratch[i]
            if (!isLitRedundant(lit ushr 1, seenMark, lStamp)) {
                learnedScratch[write++] = lit
            }
        }
        learnedScratch.truncateTo(write)
    }

    private fun isLitRedundant(startVar: Int, seenMark: Int, lStamp: Int): Boolean {
        if (reasons[startVar] < 0) return false
        val redundantTag = nextMinStamp()
        val poisonTag = nextMinStamp()
        minStack.clear()
        minVisited.clear()
        minStack.add(startVar)
        minVisited.add(startVar)
        while (minStack.size > 0) {
            arithmetic.step()
            val last = minStack.size - 1
            val current = minStack[last]
            minStack.truncateTo(last)
            val reasonId = reasons[current]
            if (reasonId < 0) {
                markAll(minVisited, poisonTag)
                return false
            }
            val clause = clauses[reasonId] ?: run {
                markAll(minVisited, poisonTag)
                return false
            }
            for (i in clause.indices) {
                arithmetic.step()
                val v = clause[i] ushr 1
                if (v == current) continue
                val lvl = levels[v]
                if (lvl == 0 || seen[v] == seenMark || minMark[v] == redundantTag) continue
                if (reasons[v] < 0 || levelSeen[lvl] != lStamp || minMark[v] == poisonTag) {
                    markAll(minVisited, poisonTag)
                    return false
                }
                if (minMark[v] != redundantTag) {
                    minMark[v] = redundantTag
                    minStack.add(v)
                    minVisited.add(v)
                }
            }
        }
        markAll(minVisited, redundantTag)
        return true
    }

    private fun markAll(list: IntArrayList, tag: Int) {
        for (i in 0 until list.size) {
            minMark[list[i]] = tag
        }
    }

    private fun computeLbd(): Int {
        val stamp = nextLevelStamp()
        var count = 0
        for (i in 0 until learnedScratch.size) {
            arithmetic.step()
            val lvl = levels[learnedScratch[i] ushr 1]
            if (levelSeen[lvl] != stamp) {
                levelSeen[lvl] = stamp
                count++
            }
        }
        return count
    }

    private fun reduceLearnedClauses() {
        val candidates = IntArrayList()
        for (id in clauses.indices) {
            arithmetic.step()
            val clause = clauses[id] ?: continue
            val meta = clauseMeta[id]
            if ((meta and KIND_MASK) != KIND_LEARNED) continue
            if (clause.size <= 2) continue
            val lbd = meta ushr LBD_SHIFT
            if (lbd <= QFNRA_CDCL_GLUE_LBD) continue
            if (reasons[clause[0] ushr 1] == id) continue
            candidates.add(id)
        }
        val toDrop = candidates.size / 2
        if (toDrop > 0) {
            // Sort descending by LBD so lower-quality clauses are removed first.
            sortByLbdDesc(candidates)
            for (i in 0 until toDrop) {
                arithmetic.step()
                clauses[candidates[i]] = null
                learnedActiveCount--
            }
            for (lit in watches.indices) {
                val list = watches[lit] ?: continue
                var read = 0
                var write = 0
                while (read < list.size) {
                    arithmetic.step()
                    val id = list[read]
                    val blocker = list[read + 1]
                    read += WATCH_STRIDE
                    if (clauses[id] != null) {
                        list[write] = id
                        list[write + 1] = blocker
                        write += WATCH_STRIDE
                    }
                }
                list.truncateTo(write)
            }
        }
        learnedLimit += QFNRA_CDCL_LEARNED_LIMIT_GROWTH
    }

    private fun sortByLbdDesc(ids: IntArrayList) {
        val n = ids.size
        // Insertion/shell sort on primitive IntArrayList avoids boxed Integer sorting.
        var gap = n ushr 1
        while (gap > 0) {
            for (i in gap until n) {
                arithmetic.step()
                val keyId = ids[i]
                val keyLbd = clauseMeta[keyId] ushr LBD_SHIFT
                var j = i
                while (j >= gap) {
                    arithmetic.step()
                    val prevId = ids[j - gap]
                    val prevLbd = clauseMeta[prevId] ushr LBD_SHIFT
                    if (prevLbd > keyLbd || (prevLbd == keyLbd && prevId < keyId)) break
                    ids[j] = prevId
                    j -= gap
                }
                ids[j] = keyId
            }
            gap = gap ushr 1
        }
    }

    private fun buildHeap(count: Int): IndexedMaxHeap {
        val h = IndexedMaxHeap.fullWithZeroKeys(count)
        // Tiny descending tie-breaker keeps source leaf order before conflicts bump activities.
        if (count > 0) {
            val scale = QFNRA_CDCL_INITIAL_TIE_BREAK / count.toDouble()
            for (i in 0 until count) {
                arithmetic.step()
                h.updateKey(i, (count - i).toDouble() * scale)
            }
        }
        return h
    }

    private fun ensureBoolHeap(): IndexedMaxHeap = boolHeap ?: buildHeap(boolLeaves.size).also { boolHeap = it }

    private fun ensureAtomHeap(): IndexedMaxHeap = atomHeap ?: buildHeap(atomLeaves.size).also { atomHeap = it }

    private fun pickUnassignedFrom(leaves: IntArrayList, heap: IndexedMaxHeap): Int? {
        while (heap.size > 0) {
            arithmetic.step()
            val leafIdx = heap.extractMax()
            val node = leaves[leafIdx]
            if (values[node] == UNASSIGNED) return node
        }
        for (i in 0 until leaves.size) {
            arithmetic.step()
            val node = leaves[i]
            if (values[node] == UNASSIGNED) {
                if (!heap.contains(i)) heap.restore(i)
                return node
            }
        }
        return null
    }

    // Decide Boolean leaves ahead of numeric atoms so satisfied guard branches never trigger spurious partial checks.
    private fun pickUnassignedLeaf(): Int? {
        if (boolLeaves.size > 0) {
            pickUnassignedFrom(boolLeaves, ensureBoolHeap())?.let { return it }
        }
        if (atomLeaves.size > 0) {
            pickUnassignedFrom(atomLeaves, ensureAtomHeap())?.let { return it }
        }
        return null
    }

    private fun bumpLeaf(node: Int) {
        val leafIdx = nodeToLeaf[node]
        if (leafIdx < 0) return
        val h = if (nodes[node] is FormulaNode.BooleanVariable) ensureBoolHeap() else ensureAtomHeap()
        h.updateKey(leafIdx, h.keyOf(leafIdx) + varIncrement)
    }

    private fun decayActivities() {
        varIncrement /= QFNRA_CDCL_VAR_DECAY
        if (varIncrement > QFNRA_CDCL_ACTIVITY_RESCALE) {
            val scale = 1.0 / QFNRA_CDCL_ACTIVITY_RESCALE
            boolHeap?.scaleKeys(scale)
            atomHeap?.scaleKeys(scale)
            varIncrement *= scale
        }
    }

    private fun assignInternal(node: Int, value: Int, reasonId: Int) {
        values[node] = value
        levels[node] = currentLevel
        reasons[node] = reasonId
        savedPhase[node] = value
        witnesses?.changed(node)
        if (nodes[node] is FormulaNode.Atom) numericChanges++
        trail.add(node)
    }

    private fun encodeNode(index: Int, node: FormulaNode): Boolean = when (node) {
        is FormulaNode.Constant -> assign(index, if (node.value) TRUE else FALSE)
        is FormulaNode.BooleanVariable, is FormulaNode.Atom -> true
        is FormulaNode.Not -> {
            addBaseClause(intArrayOf(lit(index, TRUE), lit(node.child, TRUE))) &&
                addBaseClause(intArrayOf(lit(index, FALSE), lit(node.child, FALSE)))
        }
        is FormulaNode.Junction -> encodeJunction(index, node)
    }

    private fun encodeJunction(index: Int, node: FormulaNode.Junction): Boolean {
        val decisive = if (node.conjunction) FALSE else TRUE
        val identity = TRUE - decisive
        val children = node.children
        if (children.isEmpty()) return assign(index, identity)
        val longClause = IntArray(children.size + 1)
        longClause[0] = lit(index, identity)
        for (i in children.indices) {
            arithmetic.step()
            val child = children[i]
            if (!addBaseClause(intArrayOf(lit(index, decisive), lit(child, identity)))) return false
            longClause[i + 1] = lit(child, decisive)
        }
        return addBaseClause(longClause)
    }

    private fun addBaseClause(raw: IntArray): Boolean {
        val stamp = nextSeenStamp()
        dedupScratch.clear()
        for (i in raw.indices) {
            arithmetic.step()
            val l = raw[i]
            val v = l ushr 1
            if (seen[v] == stamp) {
                // Check for tautology vs duplicate.
                for (j in 0 until dedupScratch.size) {
                    if ((dedupScratch[j] ushr 1) == v) {
                        if (dedupScratch[j] != l) return true
                        break
                    }
                }
                continue
            }
            seen[v] = stamp
            dedupScratch.add(l)
        }
        return when (dedupScratch.size) {
            0 -> false
            1 -> assign(dedupScratch[0] ushr 1, dedupScratch[0] and 1)
            else -> {
                addClauseInternal(dedupScratch.toIntArray(), KIND_TSEITIN, lbd = 0)
                true
            }
        }
    }

    private fun addClauseInternal(clause: IntArray, kind: Int, lbd: Int): Int {
        val id = clauses.size
        clauses.add(clause)
        clauseMeta.add((lbd shl LBD_SHIFT) or kind)
        if (kind == KIND_LEARNED) learnedActiveCount++
        addWatch(clause[0], id, clause[1])
        addWatch(clause[1], id, clause[0])
        return id
    }

    private fun addWatch(watchedLit: Int, clauseId: Int, blocker: Int) {
        val list = watches[watchedLit] ?: IntArrayList().also { watches[watchedLit] = it }
        list.add(clauseId)
        list.add(blocker)
    }

    private fun findReplacement(clause: IntArray): Int {
        for (k in 2 until clause.size) {
            arithmetic.step()
            if (!isFalse(clause[k])) return k
        }
        return -1
    }

    private fun noteClauseUsed(id: Int) {
        val meta = clauseMeta[id]
        if ((meta and KIND_MASK) != KIND_SIGN) return
        val reused = (meta and SIGN_USED_BIT) != 0
        if (!reused) clauseMeta[id] = meta or SIGN_USED_BIT
        onSignExclusionUse?.invoke(reused)
    }

    private fun placeHighestLevelsFirst(clause: IntArray) {
        var first = 0
        var firstLevel = levels[clause[0] ushr 1]
        var second = 1
        var secondLevel = levels[clause[1] ushr 1]
        if (secondLevel > firstLevel) {
            first = 1
            firstLevel = secondLevel
            second = 0
            secondLevel = levels[clause[0] ushr 1]
        }
        for (i in 2 until clause.size) {
            arithmetic.step()
            val level = levels[clause[i] ushr 1]
            if (level > firstLevel) {
                second = first
                secondLevel = firstLevel
                first = i
                firstLevel = level
            } else if (level > secondLevel) {
                second = i
                secondLevel = level
            }
        }
        swap(clause, 0, first)
        if (second == 0) second = first
        swap(clause, 1, second)
    }

    private fun registerLeaf(index: Int) {
        val target = if (nodes[index] is FormulaNode.BooleanVariable) boolLeaves else atomLeaves
        nodeToLeaf[index] = target.size
        target.add(index)
    }

    private fun buildWitnessTracker() {
        val parentOffsets = IntArray(nodes.size + 1)
        for ((_, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> parentOffsets[node.child + 1]++
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    parentOffsets[child + 1]++
                }
                else -> Unit
            }
        }
        for (i in 1..nodes.size) {
            arithmetic.step()
            parentOffsets[i] += parentOffsets[i - 1]
        }
        val parentTargets = IntArray(parentOffsets[nodes.size])
        val cursor = parentOffsets.copyOf(nodes.size)
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> parentTargets[cursor[node.child]++] = index
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    parentTargets[cursor[child]++] = index
                }
                else -> Unit
            }
        }
        witnesses = PolynomialBooleanWitness(nodes, values, parentOffsets, parentTargets, arithmetic)
    }

    private fun nextSeenStamp(): Int {
        if (seenStamp == Int.MAX_VALUE) {
            seen.fill(0)
            seenStamp = 0
        }
        return ++seenStamp
    }

    private fun nextLevelStamp(): Int {
        if (levelStamp == Int.MAX_VALUE) {
            levelSeen.fill(0)
            levelStamp = 0
        }
        return ++levelStamp
    }

    private fun nextMinStamp(): Int {
        if (minStamp >= Int.MAX_VALUE - 2) {
            minMark.fill(0)
            minStamp = 0
        }
        return ++minStamp
    }

    private fun isTrue(lit: Int): Boolean = values[lit ushr 1] == (lit and 1)

    private fun isFalse(lit: Int): Boolean = values[lit ushr 1] == ((lit and 1) xor 1)

    companion object {
        const val NO_CONFLICT: Int = -1
        private const val NO_REASON: Int = -1
        private const val WATCH_STRIDE: Int = 2
        private const val KIND_TSEITIN: Int = 0
        private const val KIND_REGION: Int = 1
        private const val KIND_SIGN: Int = 2
        private const val KIND_LEARNED: Int = 3
        private const val KIND_MASK: Int = 3
        private const val SIGN_USED_BIT: Int = 4
        private const val LBD_SHIFT: Int = 3
        private val EMPTY_INT_ARRAY = IntArray(0)

        fun lit(node: Int, value: Int): Int = (node shl 1) or value

        private fun swap(array: IntArray, left: Int, right: Int) {
            if (left == right) return
            val tmp = array[left]
            array[left] = array[right]
            array[right] = tmp
        }

        // Standard Luby sequence (1, 1, 2, 1, 1, 2, 4, ...) for 1-based index.
        internal fun luby(index: Long): Long {
            var k = index
            var size = 1L
            while (size < k + 1L) size = (size shl 1) or 1L
            while (size - 1L != k) {
                size = (size - 1L) ushr 1
                if (k > size) k -= size
            }
            return (size + 1L) ushr 1
        }
    }
}
