package com.eignex.klause.theory.euf

import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

/**
 * Backtrackable, proof-producing congruence closure engine over curried binary applications
 * (Nieuwenhuis and Oliveras, "Fast Congruence Closure and Extensions", Information and Computation 2007).
 *
 * Terms are permanent integer ids that survive backtracking and restarts; equivalence classes,
 * signature tables, use-lists, and the proof forest backtrack cleanly to any decision level.
 */
internal class CongruenceClosure {
    private val left = IntArrayList()
    private val right = IntArrayList()
    private val rep = IntArrayList()
    private val classMembers = ArrayList<IntArrayList>()
    private val useList = ArrayList<IntArrayList>()
    private val signatureTable = MutableLongIntMap()
    private val appIntern = MutableLongIntMap()

    private val proofParent = IntArrayList()
    private val proofEdgeLiteral = IntArrayList()
    private val proofEdgeP = IntArrayList()
    private val proofEdgeQ = IntArrayList()

    private val lcaMarks = GenerationMarks(16)

    private val pendingA = IntArrayList()
    private val pendingB = IntArrayList()
    private val pendingLit = IntArrayList()
    private val pendingP = IntArrayList()
    private val pendingQ = IntArrayList()
    private var pendingHead = 0

    private val undoKind = IntArrayList()
    private val undoLevel = IntArrayList()
    private val undoRepA = IntArrayList()
    private val undoRepB = IntArrayList()
    private val undoOldClassSizeB = IntArrayList()
    private val undoOldUseSizeB = IntArrayList()
    private val undoRemovedStart = IntArrayList()
    private val undoInsertedStart = IntArrayList()
    private val undoProofStart = IntArrayList()
    private val trailRemovedSigKeys = LongArrayList()
    private val trailRemovedSigApps = IntArrayList()
    private val trailInsertedSigKeys = LongArrayList()
    private val trailProofNodes = IntArrayList()
    private val lateApps = ArrayList<LateApp>()

    var currentLevel: Int = 0
        private set

    val nodeCount: Int get() = rep.size

    fun addConstant(): Int = addNode(-1, -1)

    private fun addNode(func: Int, arg: Int): Int {
        val id = rep.size
        left.add(func)
        right.add(arg)
        rep.add(id)
        classMembers.add(IntArrayList(1).apply { add(id) })
        useList.add(IntArrayList(2))
        proofParent.add(-1)
        proofEdgeLiteral.add(-1)
        proofEdgeP.add(-1)
        proofEdgeQ.add(-1)
        return id
    }

    fun addApp(func: Int, arg: Int): Int {
        require(func in 0 until nodeCount && arg in 0 until nodeCount) { "application child out of range" }
        val key = packPair(func, arg)
        val existing = appIntern.getOrDefault(key, -1)
        if (existing >= 0) return existing
        val id = addNode(func, arg)
        appIntern.put(key, id)
        indexAppAtLevel(id, currentLevel)
        if (currentLevel > 0) lateApps.add(LateApp(id, currentLevel))
        return id
    }

    fun find(node: Int): Int = rep[node]
    fun areEqual(a: Int, b: Int): Boolean = rep[a] == rep[b]
    fun classMembersOf(representative: Int): IntArrayList = classMembers[representative]
    fun hasPendingMerges(): Boolean = pendingHead < pendingA.size

    fun forEachApplicationArg(action: (symbol: Int, argIndex: Int, arg: Int) -> Unit) {
        for (node in 0 until nodeCount) {
            var head = left[node]
            if (head < 0) continue
            var argIndex = 0
            while (left[head] >= 0) {
                head = left[head]
                argIndex++
            }
            action(head, argIndex, right[node])
        }
    }

    fun enqueueEquality(a: Int, b: Int, literal: Int) {
        if (rep[a] == rep[b]) return
        enqueueMerge(a, b, literal, -1, -1)
    }

    private fun enqueueMerge(a: Int, b: Int, literal: Int, p: Int, q: Int) {
        pendingA.add(a)
        pendingB.add(b)
        pendingLit.add(literal)
        pendingP.add(p)
        pendingQ.add(q)
    }

    fun setLevel(level: Int) {
        require(level >= currentLevel) { "setLevel cannot decrease level; use retract" }
        currentLevel = level
    }

    /**
     * Process all pending direct and congruence merges, invoking [onMerge] for each class merge
     * `(absorbedRep, survivingRep)` and stopping early if [onMerge] returns `false` or [cancelled] fires.
     */
    fun propagate(
        charge: (Long) -> Unit,
        cancelled: () -> Boolean,
        onMerge: (absorbedRep: Int, survivingRep: Int) -> Boolean,
    ): Boolean {
        var steps = 0
        var pendingCharge = 0L
        try {
            while (pendingHead < pendingA.size) {
                if ((steps and EUF_CANCELLATION_POLL_MASK) == 0 && cancelled()) return false
                steps++
                val a = pendingA[pendingHead]
                val b = pendingB[pendingHead]
                val lit = pendingLit[pendingHead]
                val p = pendingP[pendingHead]
                val q = pendingQ[pendingHead]
                var repA = rep[a]
                var repB = rep[b]
                if (repA == repB) {
                    pendingHead++
                    continue
                }
                var u = a
                var v = b
                if (classMembers[repA].size > classMembers[repB].size) {
                    val tmpRep = repA
                    repA = repB
                    repB = tmpRep
                    val tmpNode = u
                    u = v
                    v = tmpNode
                }
                val membersA = classMembers[repA]
                val usesA = useList[repA]
                pendingCharge += membersA.size.toLong() + usesA.size.toLong() + 4L
                if (pendingCharge >= EUF_CHARGE_FLUSH_THRESHOLD) {
                    charge(pendingCharge)
                    pendingCharge = 0L
                    if (cancelled()) return false
                }
                pendingHead++
                val removedStart = trailRemovedSigKeys.size
                for (i in 0 until usesA.size) {
                    val app = usesA[i]
                    val oldSig = packPair(rep[left[app]], rep[right[app]])
                    if (signatureTable.getOrDefault(oldSig, -1) == app) {
                        signatureTable.remove(oldSig)
                        trailRemovedSigKeys.add(oldSig)
                        trailRemovedSigApps.add(app)
                    }
                }
                val proofStart = trailProofNodes.size
                addProofEdge(u, v, lit, p, q)
                val membersB = classMembers[repB]
                val oldClassSizeB = membersB.size
                for (i in 0 until membersA.size) {
                    val member = membersA[i]
                    rep[member] = repB
                    membersB.add(member)
                }
                val usesB = useList[repB]
                val oldUseSizeB = usesB.size
                val insertedStart = trailInsertedSigKeys.size
                for (i in 0 until usesA.size) {
                    val app = usesA[i]
                    val newSig = packPair(rep[left[app]], rep[right[app]])
                    val existing = signatureTable.getOrDefault(newSig, -1)
                    if (existing >= 0) {
                        if (rep[app] != rep[existing]) {
                            enqueueMerge(app, existing, CONGRUENCE_REASON, app, existing)
                        }
                    } else {
                        signatureTable.put(newSig, app)
                        trailInsertedSigKeys.add(newSig)
                        usesB.add(app)
                    }
                }
                undoKind.add(UNDO_MERGE)
                undoLevel.add(currentLevel)
                undoRepA.add(repA)
                undoRepB.add(repB)
                undoOldClassSizeB.add(oldClassSizeB)
                undoOldUseSizeB.add(oldUseSizeB)
                undoRemovedStart.add(removedStart)
                undoInsertedStart.add(insertedStart)
                undoProofStart.add(proofStart)
                if (!onMerge(repA, repB)) {
                    clearPending()
                    return false
                }
            }
            clearPending()
            return true
        } finally {
            if (pendingCharge > 0L) charge(pendingCharge)
        }
    }

    fun retract(targetLevel: Int) {
        require(targetLevel in 0..currentLevel) { "invalid retract level $targetLevel (current $currentLevel)" }
        clearPending()
        if (targetLevel == currentLevel) return
        var top = undoKind.size - 1
        while (top >= 0 && undoLevel[top] > targetLevel) {
            if (undoKind[top] == UNDO_MERGE) {
                undoMerge(top)
            } else {
                undoAppIndex(top)
            }
            top--
        }
        val newSize = top + 1
        if (newSize < undoKind.size) {
            undoKind.truncateTo(newSize)
            undoLevel.truncateTo(newSize)
            undoRepA.truncateTo(newSize)
            undoRepB.truncateTo(newSize)
            undoOldClassSizeB.truncateTo(newSize)
            undoOldUseSizeB.truncateTo(newSize)
            undoRemovedStart.truncateTo(newSize)
            undoInsertedStart.truncateTo(newSize)
            undoProofStart.truncateTo(newSize)
        }
        currentLevel = targetLevel
        lateApps.retractLate(targetLevel) { indexAppAtLevel(it.node, targetLevel) }
    }

    /**
     * Collect the negated premise literals (`lit xor 1`) of direct equality edges justifying `a == b`.
     *
     * Returns `null` if `a` and `b` are not currently in the same equivalence class.
     */
    fun explainEquality(a: Int, b: Int, charge: (Long) -> Unit = {}): IntArray? {
        if (rep[a] != rep[b]) return null
        if (a == b) return IntArray(0)
        val result = IntHashSet()
        val explainedPairs = LongHashSet()
        val workA = IntArrayList()
        val workB = IntArrayList()
        workA.add(a)
        workB.add(b)
        var head = 0
        while (head < workA.size) {
            val x = workA[head]
            val y = workB[head]
            head++
            if (x == y) continue
            val pairKey = unorderedPair(x, y)
            if (!explainedPairs.add(pairKey)) continue
            val lca = lowestCommonAncestor(x, y, charge)
            collectPathReasons(x, lca, result, workA, workB, charge)
            collectPathReasons(y, lca, result, workA, workB, charge)
        }
        return result.toIntArray()
    }

    private fun indexAppAtLevel(id: Int, level: Int) {
        val rl = rep[left[id]]
        val rr = rep[right[id]]
        useList[rl].add(id)
        if (rr != rl) useList[rr].add(id)
        val sig = packPair(rl, rr)
        val existing = signatureTable.getOrDefault(sig, -1)
        val insertedStart = trailInsertedSigKeys.size
        if (existing >= 0) {
            if (rep[id] != rep[existing]) {
                enqueueMerge(id, existing, CONGRUENCE_REASON, id, existing)
            }
        } else {
            signatureTable.put(sig, id)
            if (level > 0) trailInsertedSigKeys.add(sig)
        }
        if (level > 0) {
            undoKind.add(UNDO_APP_INDEX)
            undoLevel.add(level)
            undoRepA.add(rl)
            undoRepB.add(if (rr != rl) rr else -1)
            undoOldClassSizeB.add(0)
            undoOldUseSizeB.add(0)
            undoRemovedStart.add(trailRemovedSigKeys.size)
            undoInsertedStart.add(insertedStart)
            undoProofStart.add(trailProofNodes.size)
        }
    }

    private fun undoAppIndex(index: Int) {
        val insertedStart = undoInsertedStart[index]
        if (trailInsertedSigKeys.size > insertedStart) {
            signatureTable.remove(trailInsertedSigKeys[insertedStart])
            trailInsertedSigKeys.truncateTo(insertedStart)
        }
        val repR = undoRepB[index]
        if (repR >= 0) {
            val listR = useList[repR]
            listR.truncateTo(listR.size - 1)
        }
        val listL = useList[undoRepA[index]]
        listL.truncateTo(listL.size - 1)
    }

    private fun undoMerge(index: Int) {
        val insertedStart = undoInsertedStart[index]
        for (i in trailInsertedSigKeys.size - 1 downTo insertedStart) {
            signatureTable.remove(trailInsertedSigKeys[i])
        }
        trailInsertedSigKeys.truncateTo(insertedStart)
        val repA = undoRepA[index]
        val repB = undoRepB[index]
        useList[repB].truncateTo(undoOldUseSizeB[index])
        classMembers[repB].truncateTo(undoOldClassSizeB[index])
        val membersA = classMembers[repA]
        for (i in 0 until membersA.size) {
            rep[membersA[i]] = repA
        }
        val removedStart = undoRemovedStart[index]
        for (i in trailRemovedSigKeys.size - 1 downTo removedStart) {
            signatureTable.put(trailRemovedSigKeys[i], trailRemovedSigApps[i])
        }
        trailRemovedSigKeys.truncateTo(removedStart)
        trailRemovedSigApps.truncateTo(removedStart)
        undoProofEdge(undoProofStart[index])
    }

    private fun addProofEdge(u: Int, v: Int, literal: Int, p: Int, q: Int) {
        val start = trailProofNodes.size
        var cursor = u
        while (cursor >= 0) {
            trailProofNodes.add(cursor)
            cursor = proofParent[cursor]
        }
        for (i in trailProofNodes.size - 1 downTo start + 1) {
            val child = trailProofNodes[i]
            val prev = trailProofNodes[i - 1]
            proofParent[child] = prev
            proofEdgeLiteral[child] = proofEdgeLiteral[prev]
            proofEdgeP[child] = proofEdgeP[prev]
            proofEdgeQ[child] = proofEdgeQ[prev]
        }
        proofParent[u] = v
        proofEdgeLiteral[u] = literal
        proofEdgeP[u] = p
        proofEdgeQ[u] = q
    }

    private fun undoProofEdge(start: Int) {
        val end = trailProofNodes.size
        val u = trailProofNodes[start]
        proofParent[u] = -1
        proofEdgeLiteral[u] = -1
        proofEdgeP[u] = -1
        proofEdgeQ[u] = -1
        for (i in start until end - 1) {
            val prev = trailProofNodes[i]
            val child = trailProofNodes[i + 1]
            proofParent[prev] = child
            proofEdgeLiteral[prev] = proofEdgeLiteral[child]
            proofEdgeP[prev] = proofEdgeP[child]
            proofEdgeQ[prev] = proofEdgeQ[child]
        }
        val oldRoot = trailProofNodes[end - 1]
        proofParent[oldRoot] = -1
        proofEdgeLiteral[oldRoot] = -1
        proofEdgeP[oldRoot] = -1
        proofEdgeQ[oldRoot] = -1
        trailProofNodes.truncateTo(start)
    }

    private fun lowestCommonAncestor(x: Int, y: Int, charge: (Long) -> Unit): Int {
        lcaMarks.ensureCapacity(nodeCount)
        lcaMarks.clear()
        var cursor = x
        while (cursor >= 0) {
            charge(1L)
            lcaMarks.add(cursor)
            cursor = proofParent[cursor]
        }
        cursor = y
        while (cursor >= 0) {
            charge(1L)
            if (cursor in lcaMarks) return cursor
            cursor = proofParent[cursor]
        }
        error("nodes $x and $y are in the same equivalence class without a common proof-forest root")
    }

    private fun collectPathReasons(
        start: Int,
        lca: Int,
        result: IntHashSet,
        workA: IntArrayList,
        workB: IntArrayList,
        charge: (Long) -> Unit,
    ) {
        var cursor = start
        while (cursor != lca) {
            charge(1L)
            val reason = proofEdgeLiteral[cursor]
            if (reason == CONGRUENCE_REASON) {
                val p = proofEdgeP[cursor]
                val q = proofEdgeQ[cursor]
                workA.add(left[p])
                workB.add(left[q])
                workA.add(right[p])
                workB.add(right[q])
            } else if (reason >= 0) {
                result.add(reason xor 1)
            }
            cursor = proofParent[cursor]
        }
    }

    private fun clearPending() {
        pendingA.clear()
        pendingB.clear()
        pendingLit.clear()
        pendingP.clear()
        pendingQ.clear()
        pendingHead = 0
    }

    private class LateApp(val node: Int, override var minSeenLevel: Int) : LateEntry

    companion object {
        const val ROOT_REASON = -1
        private const val CONGRUENCE_REASON = -2
        private const val UNDO_MERGE = 0
        private const val UNDO_APP_INDEX = 1

        fun packPair(a: Int, b: Int): Long = (a.toLong() shl 32) or (b.toLong() and 0xFFFFFFFFL)

        fun unorderedPair(a: Int, b: Int): Long = if (a <= b) packPair(a, b) else packPair(b, a)
    }
}
