package com.eignex.klause.theory.euf

import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.GenerationMarks
import com.eignex.util.arrays.emptyIntArray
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
    private val appHead = IntArrayList()
    private val appArgIndex = IntArrayList()
    private var rep = emptyIntArray()
    private val classMembers = ArrayList<IntArrayList>()
    private val useList = ArrayList<IntArrayList>()
    private val signatureTable = MutableLongIntMap()
    private val appIntern = MutableLongIntMap()

    private val proofParent = IntArrayList()
    private val proofEdgeLiteral = IntArrayList()
    private val proofEdgeP = IntArrayList()
    private val proofEdgeQ = IntArrayList()

    private val primaryExplainFrame = ExplainFrame()
    private var primaryExplainInUse = false
    private var nestedExplainFrames: ArrayList<ExplainFrame>? = null
    private var nestedExplainDepth = 0

    private val pendingA = IntArrayList()
    private val pendingB = IntArrayList()
    private val pendingLit = IntArrayList()
    private var pendingHead = 0
    private var fundedAtHead = 0L
    private var pendingNotification = -1
    private var nextUse = 0

    private val undoLevel = IntArrayList()
    private val undoRepA = IntArrayList()
    private val undoRepB = IntArrayList()
    private val undoInsertedStart = IntArrayList()
    private val undoProofStart = IntArrayList()
    private val undoColumns = arrayOf(undoLevel, undoRepA, undoRepB, undoInsertedStart, undoProofStart)
    private val trailInsertedSigKeys = LongArrayList()
    private val trailProofNodes = IntArrayList()
    private val lateApps = ArrayList<LateApp>()

    var currentLevel: Int = 0
        private set

    var nodeCount: Int = 0
        private set

    fun addConstant(): Int = addNode(-1, -1)

    private fun addNode(func: Int, arg: Int): Int {
        val id = nodeCount
        left.add(func)
        right.add(arg)
        if (id == rep.size) {
            rep = rep.copyOf(maxOf(id + 1, rep.size shl 1))
        }
        rep[id] = id
        nodeCount = id + 1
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
    fun repArray(): IntArray = rep
    fun classMembersOf(representative: Int): IntArrayList = classMembers[representative]
    fun hasPendingMerges(): Boolean = pendingNotification >= 0 || pendingHead < pendingA.size

    // Keep head, argument position, and argument ids unboxed on the per-node scan callback.
    fun interface ApplicationArgVisitor {
        operator fun invoke(symbol: Int, argIndex: Int, arg: Int)
    }

    fun forEachApplicationArg(fromNode: Int = 0, action: ApplicationArgVisitor) {
        require(fromNode >= 0) { "fromNode must be non-negative: $fromNode" }
        val count = nodeCount
        if (fromNode >= count) return
        ensureAppHeadsPopulated(count)
        for (node in fromNode until count) {
            val argIndex = appArgIndex[node]
            if (argIndex < 0) continue
            action(appHead[node], argIndex, right[node])
        }
    }

    private fun ensureAppHeadsPopulated(count: Int) {
        var node = appHead.size
        while (node < count) {
            val func = left[node]
            if (func < 0) {
                appHead.add(node)
                appArgIndex.add(-1)
            } else {
                appHead.add(appHead[func])
                appArgIndex.add(appArgIndex[func] + 1)
            }
            node++
        }
    }

    fun enqueueEquality(a: Int, b: Int, literal: Int) {
        if (rep[a] == rep[b]) return
        enqueueMerge(a, b, literal)
    }

    private fun enqueueMerge(a: Int, b: Int, literal: Int) {
        pendingA.add(a)
        pendingB.add(b)
        pendingLit.add(literal)
    }

    fun setLevel(level: Int) {
        require(level >= currentLevel) { "setLevel cannot decrease level; use retract" }
        currentLevel = level
    }

    enum class MergeResult { Complete, Paused, Conflict }

    // Keep work debits unboxed on per-edge proof and merge callbacks.
    fun interface WorkCharger {
        operator fun invoke(work: Long)
    }

    // Keep representative ids unboxed on the per-merge callback.
    fun interface MergeHandler {
        operator fun invoke(absorbedRep: Int, survivingRep: Int): MergeResult
    }

    // The union and proof are already trailed when a notification pauses. Finish it before
    // consuming another merge, even when it was the last entry in the queue.
    fun propagate(
        charge: WorkCharger,
        cancelled: () -> Boolean,
        onMerge: MergeHandler,
    ): Boolean {
        var steps = 0
        var pendingCharge = 0L
        try {
            val index = pendingNotification
            if (index >= 0) {
                val absorbed = undoRepA[index]
                if (!finishMerge(absorbed, undoRepB[index], useList[absorbed], charge, cancelled, onMerge)) return false
            }
            while (pendingHead < pendingA.size) {
                if ((steps and EUF_CANCELLATION_POLL_MASK) == 0 && cancelled()) return false
                steps++
                val a = pendingA[pendingHead]
                val b = pendingB[pendingHead]
                val lit = pendingLit[pendingHead]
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
                // Representatives must change together. Fund the union and only the uses that
                // fit its first batch, retaining the head's share of a flush across pauses.
                val unionWork = membersA.size.toLong() + 4L
                val capacity = (EUF_CHARGE_FLUSH_THRESHOLD - unionWork).coerceAtLeast(0L).toInt()
                val firstUses = minOf(usesA.size, capacity)
                val work = unionWork + firstUses
                while (pendingCharge + work - fundedAtHead >= EUF_CHARGE_FLUSH_THRESHOLD) {
                    fundedAtHead += EUF_CHARGE_FLUSH_THRESHOLD - pendingCharge
                    charge(EUF_CHARGE_FLUSH_THRESHOLD)
                    pendingCharge = 0L
                    if (cancelled()) return false
                }
                pendingCharge += work - fundedAtHead
                fundedAtHead = 0L
                pendingHead++
                val proofStart = trailProofNodes.size
                // Congruence explanations need the applications in queue order, independent of union by size.
                addProofEdge(u, v, lit, a, b)
                val membersB = classMembers[repB]
                for (i in 0 until membersA.size) {
                    val member = membersA[i]
                    rep[member] = repB
                    membersB.add(member)
                }
                trailMerge(repA, repB, proofStart)
                pendingNotification = undoLevel.size - 1
                nextUse = 0
                if (firstUses > 0) transferUses(usesA, repB, firstUses)
                if (!finishMerge(repA, repB, usesA, charge, cancelled, onMerge)) return false
            }
            clearPending()
            return true
        } finally {
            if (pendingCharge > 0L) charge(pendingCharge)
        }
    }

    private fun finishMerge(
        absorbed: Int,
        survivor: Int,
        uses: IntArrayList,
        charge: WorkCharger,
        cancelled: () -> Boolean,
        onMerge: MergeHandler,
    ): Boolean {
        while (nextUse < uses.size) {
            val count = minOf(uses.size - nextUse, EUF_CHARGE_FLUSH_THRESHOLD.toInt())
            transferUses(uses, survivor, nextUse + count)
            charge(count.toLong())
            if (cancelled()) return false
        }
        when (onMerge(absorbed, survivor)) {
            MergeResult.Complete -> pendingNotification = -1
            MergeResult.Paused -> return false
            MergeResult.Conflict -> {
                clearPending()
                return false
            }
        }
        return true
    }

    private fun trailMerge(absorbed: Int, survivor: Int, proofStart: Int) {
        undoLevel.add(currentLevel)
        undoRepA.add(absorbed)
        undoRepB.add(survivor)
        undoInsertedStart.add(trailInsertedSigKeys.size)
        undoProofStart.add(proofStart)
    }

    private fun transferUses(uses: IntArrayList, survivor: Int, end: Int) {
        // A late application has its own undo entry. Keep subsequent insertions above it.
        if (undoProofStart[undoProofStart.size - 1] == NO_PROOF_EDGE) {
            trailMerge(undoRepA[pendingNotification], survivor, USES_ONLY)
        }
        val destination = useList[survivor]
        // Old signatures contain the absorbed representative and stay dormant until undo.
        for (i in nextUse until end) {
            val app = uses[i]
            val newSig = packPair(rep[left[app]], rep[right[app]])
            val existing = signatureTable.getOrDefault(newSig, -1)
            if (existing >= 0) {
                if (rep[app] != rep[existing]) enqueueMerge(app, existing, CONGRUENCE_REASON)
            } else {
                signatureTable.put(newSig, app)
                trailInsertedSigKeys.add(newSig)
                destination.add(app)
            }
        }
        nextUse = end
    }

    fun retract(targetLevel: Int) {
        require(targetLevel in 0..currentLevel) { "invalid retract level $targetLevel (current $currentLevel)" }
        clearPending()
        if (targetLevel == currentLevel) return
        var top = undoLevel.size - 1
        while (top >= 0 && undoLevel[top] > targetLevel) {
            if (undoProofStart[top] == NO_PROOF_EDGE) {
                undoAppIndex(top)
            } else {
                undoMerge(top)
            }
            top--
        }
        val newSize = top + 1
        if (newSize < undoLevel.size) {
            for (column in undoColumns) column.truncateTo(newSize)
        }
        currentLevel = targetLevel
        lateApps.retractLate(targetLevel) { indexAppAtLevel(it.node, targetLevel) }
    }

    /**
     * Collect the negated premise literals (`lit xor 1`) of direct equality edges justifying `a == b`,
     * optionally appending [extraLiteral] when non-negative and not already among the premises.
     *
     * Returns `null` if `a` and `b` are not currently in the same equivalence class.
     */
    fun explainEquality(
        a: Int,
        b: Int,
        extraLiteral: Int = NO_EXTRA_LITERAL,
        charge: WorkCharger = NO_WORK_CHARGE,
    ): IntArray? {
        if (rep[a] != rep[b]) return null
        if (a == b) return if (extraLiteral >= 0) intArrayOf(extraLiteral) else EMPTY_EXPLANATION
        val frame = acquireExplainFrame()
        try {
            val lca = lowestCommonAncestor(a, b, frame.lcaMarks, charge)
            collectPathReasons(a, lca, frame, charge)
            collectPathReasons(b, lca, frame, charge)
            val workA = frame.workA
            if (workA.size > 0) {
                val workB = frame.workB
                val explainedPairs = frame.explainedPairs
                explainedPairs.add(unorderedPair(a, b))
                var head = 0
                while (head < workA.size) {
                    val x = workA[head]
                    val y = workB[head]
                    head++
                    if (!explainedPairs.add(unorderedPair(x, y))) continue
                    val pairLca = lowestCommonAncestor(x, y, frame.lcaMarks, charge)
                    collectPathReasons(x, pairLca, frame, charge)
                    collectPathReasons(y, pairLca, frame, charge)
                }
            }
            return materializeResult(frame.result, extraLiteral)
        } finally {
            releaseExplainFrame(frame)
        }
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
                enqueueMerge(id, existing, CONGRUENCE_REASON)
            }
        } else {
            signatureTable.put(sig, id)
            if (level > 0) trailInsertedSigKeys.add(sig)
        }
        if (level > 0) {
            undoLevel.add(level)
            undoRepA.add(rl)
            undoRepB.add(if (rr != rl) rr else -1)
            undoInsertedStart.add(insertedStart)
            undoProofStart.add(NO_PROOF_EDGE)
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
        // Later app indexes and merges have already unwound. Each inserted signature appended one
        // use, and the absorbed class still holds exactly the members appended to the survivor.
        val inserted = trailInsertedSigKeys.size - insertedStart
        for (i in trailInsertedSigKeys.size - 1 downTo insertedStart) {
            signatureTable.remove(trailInsertedSigKeys[i])
        }
        trailInsertedSigKeys.truncateTo(insertedStart)
        val repA = undoRepA[index]
        val repB = undoRepB[index]
        val usesB = useList[repB]
        usesB.truncateTo(usesB.size - inserted)
        if (undoProofStart[index] == USES_ONLY) return
        val membersB = classMembers[repB]
        val membersA = classMembers[repA]
        membersB.truncateTo(membersB.size - membersA.size)
        for (i in 0 until membersA.size) {
            rep[membersA[i]] = repA
        }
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
            setProofEdge(child, prev, proofEdgeLiteral[prev], proofEdgeP[prev], proofEdgeQ[prev])
        }
        setProofEdge(u, v, literal, p, q)
    }

    private fun setProofEdge(node: Int, parent: Int, literal: Int, p: Int, q: Int) {
        proofParent[node] = parent
        proofEdgeLiteral[node] = literal
        proofEdgeP[node] = p
        proofEdgeQ[node] = q
    }

    private fun undoProofEdge(start: Int) {
        val end = trailProofNodes.size
        for (i in start until end - 1) {
            val prev = trailProofNodes[i]
            val child = trailProofNodes[i + 1]
            setProofEdge(prev, child, proofEdgeLiteral[child], proofEdgeP[child], proofEdgeQ[child])
        }
        val oldRoot = trailProofNodes[end - 1]
        setProofEdge(oldRoot, -1, -1, -1, -1)
        trailProofNodes.truncateTo(start)
    }

    private fun acquireExplainFrame(): ExplainFrame {
        if (!primaryExplainInUse) {
            primaryExplainInUse = true
            return primaryExplainFrame
        }
        val frames = nestedExplainFrames ?: ArrayList<ExplainFrame>().also { nestedExplainFrames = it }
        val index = nestedExplainDepth++
        if (index == frames.size) frames.add(ExplainFrame())
        return frames[index]
    }

    private fun releaseExplainFrame(frame: ExplainFrame) {
        frame.reset()
        if (frame === primaryExplainFrame) {
            primaryExplainInUse = false
        } else {
            nestedExplainDepth--
        }
    }

    private fun materializeResult(result: IntHashSet, extraLiteral: Int): IntArray {
        if (result.isEmpty()) return if (extraLiteral >= 0) intArrayOf(extraLiteral) else EMPTY_EXPLANATION
        val appendExtra = extraLiteral >= 0 && extraLiteral !in result
        if (!appendExtra) return result.toIntArray()
        val out = IntArray(result.size + 1)
        var index = 0
        result.forEach { out[index++] = it }
        out[index] = extraLiteral
        return out
    }

    // Climb both proof paths in lockstep so ancestor discovery visits O(dist(x, lca) + dist(y, lca)) nodes.
    private fun lowestCommonAncestor(
        x: Int,
        y: Int,
        marks: GenerationMarks,
        charge: WorkCharger,
    ): Int {
        marks.ensureCapacity(nodeCount)
        marks.clear()
        var cursorX = x
        var cursorY = y
        while (cursorX >= 0 || cursorY >= 0) {
            if (cursorX >= 0) {
                charge(1L)
                if (!marks.add(cursorX)) return cursorX
                cursorX = proofParent[cursorX]
            }
            if (cursorY >= 0) {
                charge(1L)
                if (!marks.add(cursorY)) return cursorY
                cursorY = proofParent[cursorY]
            }
        }
        error("nodes $x and $y are in the same equivalence class without a common proof-forest root")
    }

    private fun collectPathReasons(
        start: Int,
        lca: Int,
        frame: ExplainFrame,
        charge: WorkCharger,
    ) {
        val result = frame.result
        val workA = frame.workA
        val workB = frame.workB
        var cursor = start
        while (cursor != lca) {
            charge(1L)
            val reason = proofEdgeLiteral[cursor]
            if (reason == CONGRUENCE_REASON) {
                val p = proofEdgeP[cursor]
                val q = proofEdgeQ[cursor]
                val lp = left[p]
                val lq = left[q]
                if (lp != lq) {
                    workA.add(lp)
                    workB.add(lq)
                }
                val rp = right[p]
                val rq = right[q]
                if (rp != rq) {
                    workA.add(rp)
                    workB.add(rq)
                }
            } else if (reason >= 0) {
                result.add(reason xor 1)
            }
            cursor = proofParent[cursor]
        }
    }

    private class ExplainFrame {
        val lcaMarks = GenerationMarks(16)
        val result = IntHashSet()
        val explainedPairs = LongHashSet()
        val workA = IntArrayList()
        val workB = IntArrayList()

        fun reset() {
            result.clearToInitialCapacity()
            if (explainedPairs.size > 0) explainedPairs.clear()
            workA.clear()
            workB.clear()
        }
    }

    private fun clearPending() {
        fundedAtHead = 0L
        nextUse = 0
        pendingNotification = -1
        pendingA.clear()
        pendingB.clear()
        pendingLit.clear()
        pendingHead = 0
    }

    private class LateApp(val node: Int, override var minSeenLevel: Int) : LateEntry

    companion object {
        const val ROOT_REASON = -1
        private const val CONGRUENCE_REASON = -2
        private const val NO_PROOF_EDGE = -1
        private const val USES_ONLY = -2
        private const val NO_EXTRA_LITERAL = -1
        private val EMPTY_EXPLANATION = IntArray(0)
        private val NO_WORK_CHARGE = WorkCharger {}

        fun packPair(a: Int, b: Int): Long = (a.toLong() shl 32) or (b.toLong() and 0xFFFFFFFFL)

        fun unpackFirst(pair: Long): Int = (pair ushr 32).toInt()

        fun unpackSecond(pair: Long): Int = pair.toInt()

        fun unorderedPair(a: Int, b: Int): Long = if (a <= b) packPair(a, b) else packPair(b, a)
    }
}
