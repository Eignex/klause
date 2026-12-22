package com.eignex.klause.theory.euf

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

    private var lcaStamp = IntArray(16)
    private var lcaGeneration = 0

    private val pendingA = IntArrayList()
    private val pendingB = IntArrayList()
    private val pendingLit = IntArrayList()
    private val pendingP = IntArrayList()
    private val pendingQ = IntArrayList()
    private var pendingHead = 0

    private val undoStack = ArrayList<UndoEntry>()
    private val lateApps = ArrayList<LateApp>()

    var currentLevel: Int = 0
        private set

    val nodeCount: Int get() = rep.size

    fun addConstant(): Int {
        val id = rep.size
        left.add(-1)
        right.add(-1)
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
        appIntern.put(key, id)
        indexAppAtLevel(id, currentLevel)
        if (currentLevel > 0) lateApps.add(LateApp(id, currentLevel))
        return id
    }

    fun isApp(node: Int): Boolean = left[node] >= 0
    fun leftOf(node: Int): Int = left[node]
    fun rightOf(node: Int): Int = right[node]
    fun find(node: Int): Int = rep[node]
    fun areEqual(a: Int, b: Int): Boolean = rep[a] == rep[b]
    fun classMembersOf(representative: Int): IntArrayList = classMembers[representative]
    fun hasPendingMerges(): Boolean = pendingHead < pendingA.size

    fun enqueueEquality(a: Int, b: Int, literal: Int) {
        if (rep[a] == rep[b]) return
        pendingA.add(a)
        pendingB.add(b)
        pendingLit.add(literal)
        pendingP.add(-1)
        pendingQ.add(-1)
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
        while (pendingHead < pendingA.size) {
            if (cancelled()) return false
            val a = pendingA[pendingHead]
            val b = pendingB[pendingHead]
            val lit = pendingLit[pendingHead]
            val p = pendingP[pendingHead]
            val q = pendingQ[pendingHead]
            pendingHead++
            var repA = rep[a]
            var repB = rep[b]
            if (repA == repB) continue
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
            charge(membersA.size.toLong() + usesA.size.toLong() + 4L)
            val removedSigKeys = LongArrayList(usesA.size)
            val removedSigApps = IntArrayList(usesA.size)
            for (i in 0 until usesA.size) {
                val app = usesA[i]
                val oldSig = packPair(rep[left[app]], rep[right[app]])
                if (signatureTable.getOrDefault(oldSig, -1) == app) {
                    signatureTable.remove(oldSig)
                    removedSigKeys.add(oldSig)
                    removedSigApps.add(app)
                }
            }
            val proofPath = addProofEdge(u, v, lit, p, q)
            val oldClassSizeB = classMembers[repB].size
            val membersB = classMembers[repB]
            for (i in 0 until membersA.size) {
                val member = membersA[i]
                rep[member] = repB
                membersB.add(member)
            }
            val oldUseSizeB = useList[repB].size
            val usesB = useList[repB]
            val insertedSigKeys = LongArrayList(usesA.size)
            for (i in 0 until usesA.size) {
                val app = usesA[i]
                val newSig = packPair(rep[left[app]], rep[right[app]])
                val existing = signatureTable.getOrDefault(newSig, -1)
                if (existing >= 0) {
                    if (rep[app] != rep[existing]) {
                        pendingA.add(app)
                        pendingB.add(existing)
                        pendingLit.add(CONGRUENCE_REASON)
                        pendingP.add(app)
                        pendingQ.add(existing)
                    }
                } else {
                    signatureTable.put(newSig, app)
                    insertedSigKeys.add(newSig)
                    usesB.add(app)
                }
            }
            undoStack.add(
                UndoEntry.Merge(
                    level = currentLevel,
                    repA = repA,
                    repB = repB,
                    oldClassSizeB = oldClassSizeB,
                    oldUseSizeB = oldUseSizeB,
                    removedSigKeys = removedSigKeys,
                    removedSigApps = removedSigApps,
                    insertedSigKeys = insertedSigKeys,
                    proofPath = proofPath,
                ),
            )
            if (!onMerge(repA, repB)) {
                clearPending()
                return false
            }
        }
        clearPending()
        return true
    }

    fun retract(targetLevel: Int) {
        require(targetLevel in 0..currentLevel) { "invalid retract level $targetLevel (current $currentLevel)" }
        clearPending()
        if (targetLevel == currentLevel) return
        while (undoStack.isNotEmpty() && undoStack.last().level > targetLevel) {
            when (val entry = undoStack.removeAt(undoStack.lastIndex)) {
                is UndoEntry.Merge -> undoMerge(entry)
                is UndoEntry.AppIndex -> undoAppIndex(entry)
            }
        }
        currentLevel = targetLevel
        if (lateApps.isNotEmpty()) {
            var write = 0
            for (index in lateApps.indices) {
                val late = lateApps[index]
                if (late.minSeenLevel > targetLevel) {
                    late.minSeenLevel = targetLevel
                    indexAppAtLevel(late.node, targetLevel)
                }
                if (late.minSeenLevel > 0) lateApps[write++] = late
            }
            while (lateApps.size > write) lateApps.removeAt(lateApps.lastIndex)
        }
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
        val insertedSig: Long
        if (existing >= 0) {
            insertedSig = -1L
            if (rep[id] != rep[existing]) {
                pendingA.add(id)
                pendingB.add(existing)
                pendingLit.add(CONGRUENCE_REASON)
                pendingP.add(id)
                pendingQ.add(existing)
            }
        } else {
            signatureTable.put(sig, id)
            insertedSig = sig
        }
        if (level > 0) {
            undoStack.add(UndoEntry.AppIndex(level, rl, if (rr != rl) rr else -1, insertedSig))
        }
    }

    private fun undoAppIndex(entry: UndoEntry.AppIndex) {
        if (entry.insertedSig >= 0L) signatureTable.remove(entry.insertedSig)
        if (entry.repR >= 0) {
            val listR = useList[entry.repR]
            listR.truncateTo(listR.size - 1)
        }
        val listL = useList[entry.repL]
        listL.truncateTo(listL.size - 1)
    }

    private fun undoMerge(entry: UndoEntry.Merge) {
        for (i in entry.insertedSigKeys.size - 1 downTo 0) {
            signatureTable.remove(entry.insertedSigKeys[i])
        }
        useList[entry.repB].truncateTo(entry.oldUseSizeB)
        classMembers[entry.repB].truncateTo(entry.oldClassSizeB)
        val membersA = classMembers[entry.repA]
        for (i in 0 until membersA.size) {
            rep[membersA[i]] = entry.repA
        }
        for (i in entry.removedSigKeys.size - 1 downTo 0) {
            signatureTable.put(entry.removedSigKeys[i], entry.removedSigApps[i])
        }
        undoProofEdge(entry.proofPath)
    }

    private fun addProofEdge(u: Int, v: Int, literal: Int, p: Int, q: Int): IntArray {
        val path = IntArrayList(4)
        var cursor = u
        while (cursor >= 0) {
            path.add(cursor)
            cursor = proofParent[cursor]
        }
        for (i in path.size - 1 downTo 1) {
            val child = path[i]
            val prev = path[i - 1]
            proofParent[child] = prev
            proofEdgeLiteral[child] = proofEdgeLiteral[prev]
            proofEdgeP[child] = proofEdgeP[prev]
            proofEdgeQ[child] = proofEdgeQ[prev]
        }
        proofParent[u] = v
        proofEdgeLiteral[u] = literal
        proofEdgeP[u] = p
        proofEdgeQ[u] = q
        return path.toIntArray()
    }

    private fun undoProofEdge(path: IntArray) {
        val u = path[0]
        proofParent[u] = -1
        proofEdgeLiteral[u] = -1
        proofEdgeP[u] = -1
        proofEdgeQ[u] = -1
        for (i in 0 until path.size - 1) {
            val prev = path[i]
            val child = path[i + 1]
            proofParent[prev] = child
            proofEdgeLiteral[prev] = proofEdgeLiteral[child]
            proofEdgeP[prev] = proofEdgeP[child]
            proofEdgeQ[prev] = proofEdgeQ[child]
        }
        val oldRoot = path[path.lastIndex]
        proofParent[oldRoot] = -1
        proofEdgeLiteral[oldRoot] = -1
        proofEdgeP[oldRoot] = -1
        proofEdgeQ[oldRoot] = -1
    }

    private fun lowestCommonAncestor(x: Int, y: Int, charge: (Long) -> Unit): Int {
        ensureLcaCapacity(nodeCount)
        val stamp = nextLcaStamp()
        var cursor = x
        while (cursor >= 0) {
            charge(1L)
            lcaStamp[cursor] = stamp
            cursor = proofParent[cursor]
        }
        cursor = y
        while (cursor >= 0) {
            charge(1L)
            if (lcaStamp[cursor] == stamp) return cursor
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

    private fun ensureLcaCapacity(required: Int) {
        if (required <= lcaStamp.size) return
        lcaStamp = lcaStamp.copyOf(maxOf(required, lcaStamp.size * 2))
    }

    private fun nextLcaStamp(): Int {
        lcaGeneration++
        if (lcaGeneration == Int.MAX_VALUE) {
            lcaStamp.fill(0)
            lcaGeneration = 1
        }
        return lcaGeneration
    }

    private fun clearPending() {
        pendingA.clear()
        pendingB.clear()
        pendingLit.clear()
        pendingP.clear()
        pendingQ.clear()
        pendingHead = 0
    }

    private sealed interface UndoEntry {
        val level: Int

        class Merge(
            override val level: Int,
            val repA: Int,
            val repB: Int,
            val oldClassSizeB: Int,
            val oldUseSizeB: Int,
            val removedSigKeys: LongArrayList,
            val removedSigApps: IntArrayList,
            val insertedSigKeys: LongArrayList,
            val proofPath: IntArray,
        ) : UndoEntry

        class AppIndex(
            override val level: Int,
            val repL: Int,
            val repR: Int,
            val insertedSig: Long,
        ) : UndoEntry
    }

    private class LateApp(val node: Int, var minSeenLevel: Int)

    companion object {
        const val ROOT_REASON = -1
        private const val CONGRUENCE_REASON = -2

        fun packPair(a: Int, b: Int): Long = (a.toLong() shl 32) or (b.toLong() and 0xFFFFFFFFL)

        fun unorderedPair(a: Int, b: Int): Long = if (a <= b) packPair(a, b) else packPair(b, a)
    }
}
