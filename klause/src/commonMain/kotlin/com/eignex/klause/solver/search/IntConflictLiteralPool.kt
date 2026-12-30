package com.eignex.klause.solver.search

import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal const val INT_CONFLICT_LIT_EQ: Int = 1
internal const val INT_CONFLICT_LIT_PREFER_FIRST: Int = 2

// Predicate checking whether a canonical integer conflict literal is still open (undecided) in the live domain.
internal fun interface IntLiteralOpenPredicate {
    fun isOpen(varId: Int, isEq: Boolean, threshold: Long): Boolean
}

// Reusable scratch buffer carrying canonical integer conflict literals from one conflict into VSIDS without
// per-conflict array allocations.
//
// Each entry represents a binary domain partition of [varId]:
// - BOUND (`isEq == false`): `x <= threshold` (first) vs `x >= threshold + 1` (second).
// - EQ (`isEq == true`): `x == threshold` (first) vs `x != threshold` (second).
internal class IntConflictLiteralBuffer {
    val vars: IntArrayList = IntArrayList()
    val thresholds: LongArrayList = LongArrayList()
    val flags: IntArrayList = IntArrayList()

    val size: Int get() = vars.size

    fun isEmpty(): Boolean = vars.isEmpty()

    fun clear() {
        vars.clear()
        thresholds.clear()
        flags.clear()
    }

    fun add(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
        vars.add(varId)
        thresholds.add(threshold)
        flags.add(
            (if (isEq) INT_CONFLICT_LIT_EQ else 0) or
                (if (preferFirst) INT_CONFLICT_LIT_PREFER_FIRST else 0),
        )
    }
}

// Reusable out-parameter for zero-allocation branching picks that may return either a variable or an active
// integer conflict literal.
internal class IntBranchChoice {
    var variable: VarRef? = null
    var isIntLiteral: Boolean = false
    var intVarId: Int = -1
    var isEq: Boolean = false
    var threshold: Long = 0L
    var preferFirst: Boolean = false

    fun setVariable(varRef: VarRef): IntBranchChoice {
        variable = varRef
        isIntLiteral = false
        intVarId = -1
        return this
    }

    fun setIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean): IntBranchChoice {
        variable = null
        isIntLiteral = true
        intVarId = varId
        this.isEq = isEq
        this.threshold = threshold
        this.preferFirst = preferFirst
        return this
    }
}

// Decaying-activity priority pool of canonical integer conflict literals (bound splits and equality atoms),
// synchronized with VSIDS's increment, decay and rescale clock.
//
// Closed literals (whose threshold or value is already decided in the current domain) are dropped from the heap
// when surfaced and restored when backtracking widens their variable's domain. When the pool reaches [maxSlots],
// deterministic compaction retains the highest-activity half so recent conflict literals keep competing without
// unbounded memory growth.
internal class IntConflictLiteralPool(
    private val numIntVars: Int,
    private val maxSlots: Int = INT_CONFLICT_LITERAL_MAX_SLOTS,
) {
    init {
        require(numIntVars >= 0) { "numIntVars must be non-negative, got $numIntVars" }
        require(maxSlots >= 2) { "maxSlots must be at least 2, got $maxSlots" }
    }

    private var capacity: Int = minOf(INT_CONFLICT_LITERAL_INITIAL_CAPACITY, maxSlots)
    var count: Int = 0
        private set

    private var varIds: IntArray = IntArray(capacity)
    private var thresholds: LongArray = LongArray(capacity)
    private var flags: ByteArray = ByteArray(capacity)

    // Intrusive per-variable list of tracked slots so backtracking on one variable restores only its slots.
    private var firstSlotByVar: IntArray = IntArray(numIntVars) { -1 }
    private var nextInVar: IntArray = IntArray(capacity) { -1 }

    // Count of slots currently popped out of [heap] per variable; zero makes [onUnassignInt] an O(1) check.
    private var droppedByVar: IntArray = IntArray(numIntVars)

    // Chained primitive hash table keyed by (varId, isEq, threshold).
    private var bucketMask: Int = nextPowerOfTwo(capacity * 2) - 1
    private var buckets: IntArray = IntArray(bucketMask + 1) { -1 }
    private var nextInBucket: IntArray = IntArray(capacity) { -1 }

    private var heap: IndexedMaxHeap = IndexedMaxHeap(capacity)

    // Per-conflict deduplication stamp so equivalent bound atoms in one conflict bump once.
    private var bumpStamp: IntArray = IntArray(capacity)
    private var bumpEpoch: Int = 0

    fun beginConflict() {
        bumpEpoch++
        if (bumpEpoch == 0) {
            bumpStamp.fill(0)
            bumpEpoch = 1
        }
    }

    fun bump(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean, amount: Double) {
        if (varId !in 0 until numIntVars) return
        val existing = findSlot(varId, isEq, threshold)
        if (existing >= 0) {
            if (bumpStamp[existing] == bumpEpoch) return
            bumpStamp[existing] = bumpEpoch
            setPolarity(existing, preferFirst)
            heap.updateKey(existing, heap.keyOf(existing) + amount)
            if (!heap.contains(existing)) {
                heap.restore(existing)
                if (droppedByVar[varId] > 0) droppedByVar[varId]--
            }
            return
        }
        if (count == capacity) {
            if (capacity < maxSlots) grow() else compact()
        }
        val slot = count++
        varIds[slot] = varId
        thresholds[slot] = threshold
        flags[slot] = encodeFlags(isEq, preferFirst)
        nextInVar[slot] = firstSlotByVar[varId]
        firstSlotByVar[varId] = slot
        val bucket = bucketOf(varId, isEq, threshold)
        nextInBucket[slot] = buckets[bucket]
        buckets[bucket] = slot
        bumpStamp[slot] = bumpEpoch
        heap.insert(slot, amount)
    }

    fun onCommit(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
        if (count == 0 || varId !in 0 until numIntVars) return
        val slot = findSlot(varId, isEq, threshold)
        if (slot >= 0) setPolarity(slot, preferFirst)
    }

    fun onUnassignInt(varId: Int) {
        if (varId !in 0 until numIntVars || droppedByVar[varId] == 0) return
        var slot = firstSlotByVar[varId]
        while (slot >= 0) {
            heap.restore(slot)
            slot = nextInVar[slot]
        }
        droppedByVar[varId] = 0
    }

    fun restoreAll() {
        for (slot in 0 until count) heap.restore(slot)
        droppedByVar.fill(0)
    }

    fun scaleKeys(factor: Double) {
        heap.scaleKeys(factor)
    }

    // Returns the highest-activity open slot, leaving it in the heap so a cancelled or restarted node never
    // strands an open literal. Closed literals encountered along the way are dropped until their variable widens.
    fun peekBestOpen(openPredicate: IntLiteralOpenPredicate): Int {
        while (heap.size > 0) {
            val slot = heap.extractMax()
            val v = varIds[slot]
            val isEq = (flags[slot].toInt() and INT_CONFLICT_LIT_EQ) != 0
            if (openPredicate.isOpen(v, isEq, thresholds[slot])) {
                heap.restore(slot)
                return slot
            }
            droppedByVar[v]++
        }
        return -1
    }

    // Returns the highest-activity open slot belonging specifically to [varId], or -1 when none is open.
    fun bestOpenForVar(varId: Int, openPredicate: IntLiteralOpenPredicate): Int {
        if (varId !in 0 until numIntVars) return -1
        var best = -1
        var bestScore = Double.NEGATIVE_INFINITY
        var slot = firstSlotByVar[varId]
        while (slot >= 0) {
            val isEq = (flags[slot].toInt() and INT_CONFLICT_LIT_EQ) != 0
            if (openPredicate.isOpen(varId, isEq, thresholds[slot])) {
                val score = heap.keyOf(slot)
                if (best < 0 || score > bestScore) {
                    best = slot
                    bestScore = score
                }
            }
            slot = nextInVar[slot]
        }
        return best
    }

    fun varIdAt(slot: Int): Int = varIds[slot]

    fun isEqAt(slot: Int): Boolean = (flags[slot].toInt() and INT_CONFLICT_LIT_EQ) != 0

    fun thresholdAt(slot: Int): Long = thresholds[slot]

    fun preferFirstAt(slot: Int): Boolean = (flags[slot].toInt() and INT_CONFLICT_LIT_PREFER_FIRST) != 0

    fun scoreAt(slot: Int): Double = heap.keyOf(slot)

    private fun setPolarity(slot: Int, preferFirst: Boolean) {
        val current = flags[slot].toInt()
        flags[slot] = (
            if (preferFirst) current or INT_CONFLICT_LIT_PREFER_FIRST
            else current and INT_CONFLICT_LIT_PREFER_FIRST.inv()
            ).toByte()
    }

    private fun encodeFlags(isEq: Boolean, preferFirst: Boolean): Byte = (
        (if (isEq) INT_CONFLICT_LIT_EQ else 0) or
            (if (preferFirst) INT_CONFLICT_LIT_PREFER_FIRST else 0)
        ).toByte()

    private fun findSlot(varId: Int, isEq: Boolean, threshold: Long): Int {
        val eqBit = if (isEq) INT_CONFLICT_LIT_EQ else 0
        var slot = buckets[bucketOf(varId, isEq, threshold)]
        while (slot >= 0) {
            if (varIds[slot] == varId && thresholds[slot] == threshold &&
                (flags[slot].toInt() and INT_CONFLICT_LIT_EQ) == eqBit
            ) {
                return slot
            }
            slot = nextInBucket[slot]
        }
        return -1
    }

    private fun bucketOf(varId: Int, isEq: Boolean, threshold: Long): Int {
        val lo = threshold.toInt()
        val hi = (threshold ushr 32).toInt()
        var h = varId * HASH_MULT_VAR xor lo
        h = (h xor (h ushr 16)) * HASH_MULT_MIX xor hi
        if (isEq) h = h xor HASH_SALT_EQ
        h = h xor (h ushr 15)
        return h and bucketMask
    }

    private fun grow() {
        val newCapacity = minOf(capacity * 2, maxSlots)
        varIds = varIds.copyOf(newCapacity)
        thresholds = thresholds.copyOf(newCapacity)
        flags = flags.copyOf(newCapacity)
        nextInVar = nextInVar.copyOf(newCapacity).also { it.fill(-1, capacity, newCapacity) }
        nextInBucket = IntArray(newCapacity) { -1 }
        bumpStamp = bumpStamp.copyOf(newCapacity)
        val newHeap = IndexedMaxHeap(newCapacity)
        for (slot in 0 until count) {
            val score = heap.keyOf(slot)
            if (heap.contains(slot)) newHeap.insert(slot, score) else if (score > 0.0) newHeap.updateKey(slot, score)
        }
        heap = newHeap
        capacity = newCapacity
        rebuildHashTable()
    }

    private fun compact() {
        val n = count
        val keep = maxOf(1, n / 2)
        val order = IntArray(n) { it }
        sortSlotsDescendingByActivity(order)

        val newVarIds = IntArray(capacity)
        val newThresholds = LongArray(capacity)
        val newFlags = ByteArray(capacity)
        val newStamp = IntArray(capacity)
        val newHeap = IndexedMaxHeap(capacity)
        firstSlotByVar.fill(-1)
        nextInVar.fill(-1)
        droppedByVar.fill(0)

        for (i in 0 until keep) {
            val old = order[i]
            val v = varIds[old]
            newVarIds[i] = v
            newThresholds[i] = thresholds[old]
            newFlags[i] = flags[old]
            newStamp[i] = bumpStamp[old]
            nextInVar[i] = firstSlotByVar[v]
            firstSlotByVar[v] = i
            newHeap.insert(i, heap.keyOf(old))
        }

        varIds = newVarIds
        thresholds = newThresholds
        flags = newFlags
        bumpStamp = newStamp
        heap = newHeap
        count = keep
        rebuildHashTable()
    }

    // Deterministic O(n log n) in-place heapsort over primitive slot indices: orders highest activity first,
    // breaking ties by higher (more recently inserted) slot index.
    private fun sortSlotsDescendingByActivity(order: IntArray) {
        val n = order.size
        // Build a min-heap (worst slot at root) so extracting to the tail places best slots at the front.
        for (start in (n ushr 1) - 1 downTo 0) {
            siftDownMin(order, start, n)
        }
        var end = n - 1
        while (end > 0) {
            val tmp = order[0]
            order[0] = order[end]
            order[end] = tmp
            siftDownMin(order, 0, end)
            end--
        }
    }

    private fun siftDownMin(order: IntArray, start: Int, size: Int) {
        var root = start
        while (true) {
            val left = (root shl 1) + 1
            if (left >= size) return
            var worst = left
            val right = left + 1
            if (right < size && isWorse(order[right], order[left])) worst = right
            if (!isWorse(order[worst], order[root])) return
            val tmp = order[root]
            order[root] = order[worst]
            order[worst] = tmp
            root = worst
        }
    }

    private fun isWorse(a: Int, b: Int): Boolean {
        val ka = heap.keyOf(a)
        val kb = heap.keyOf(b)
        return ka < kb || (ka == kb && a < b)
    }

    private fun rebuildHashTable() {
        bucketMask = nextPowerOfTwo(capacity * 2) - 1
        buckets = IntArray(bucketMask + 1) { -1 }
        nextInBucket.fill(-1)
        for (slot in 0 until count) {
            val isEq = (flags[slot].toInt() and INT_CONFLICT_LIT_EQ) != 0
            val bucket = bucketOf(varIds[slot], isEq, thresholds[slot])
            nextInBucket[slot] = buckets[bucket]
            buckets[bucket] = slot
        }
    }

    private companion object {
        const val HASH_MULT_VAR: Int = -1640531527 // 0x9E3779B9
        const val HASH_MULT_MIX: Int = 73244475 // 0x045D9F3B
        const val HASH_SALT_EQ: Int = 668265261 // 0x27D4EB2D

        fun nextPowerOfTwo(minValue: Int): Int {
            var v = 1
            while (v < minValue && v < (1 shl 30)) v = v shl 1
            return v
        }
    }
}
