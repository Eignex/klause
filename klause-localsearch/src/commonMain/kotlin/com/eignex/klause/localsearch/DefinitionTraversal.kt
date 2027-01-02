package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.getWord
import com.eignex.util.collections.storage.setWord
import com.eignex.util.collections.storage.wordCount

// A state borrows the live node prefix until its synchronous move or probe returns.
@InternalKlauseApi
class DefinitionTraversal(val network: InvariantNetwork) {
    private val marked = Bits(network.size)

    // Each level indexes the nonempty words below it, so even sparse cones can be ordered in bounded steps.
    private val levels = generateSequence(marked) { if (it.wordCount > 1) Bits(it.wordCount) else null }
        .toList().toTypedArray()
    val nodes = IntArrayList()
    private var seedInt = -1
    private var seedBool = -1

    fun reuses(ints: IntArray, intCount: Int, bools: IntArray, boolCount: Int): Boolean =
        !network.hasDynamicReaders &&
            ((intCount == 1 && boolCount == 0 && seedInt >= 0 && seedInt == ints[0]) ||
                (boolCount == 1 && intCount == 0 && seedBool >= 0 && seedBool == bools[0]))

    fun remember(ints: IntArray, intCount: Int, bools: IntArray, boolCount: Int) {
        seedInt = if (intCount == 1 && boolCount == 0) ints[0] else -1
        seedBool = if (boolCount == 1 && intCount == 0) bools[0] else -1
    }

    fun clear(probe: LocalSearchProbe?) {
        seedInt = -1
        seedBool = -1
        if (nodes.size > 0) clearWord(levels.lastIndex, 0, probe)
        nodes.clear()
    }

    // Clear children first. After interruption the remaining marks are still reachable from the root,
    // even if ordering had overwritten only a prefix of nodes.
    private fun clearWord(level: Int, word: Int, probe: LocalSearchProbe?) {
        probe?.checkWork()
        val bits = levels[level]
        if (level > 0) {
            var children = bits.getWord(word)
            while (children != 0L) {
                clearWord(level - 1, (word shl 6) + children.countTrailingZeroBits(), probe)
                children = children and (children - 1)
            }
        }
        bits.setWord(word, 0L)
    }

    fun add(node: Int) {
        var bit = node
        for (bits in levels) {
            val word = bit ushr 6
            val previous = bits.getWord(word)
            if (previous and (1L shl (bit and 63)) != 0L) return
            bits.set(bit)
            if (previous != 0L) break
            bit = word
        }
        nodes.add(node)
    }

    fun orderNodes(probe: LocalSearchProbe?) {
        if (nodes.size > 1) orderWord(levels.lastIndex, 0, 0, probe)
    }

    private fun orderWord(level: Int, word: Int, start: Int, probe: LocalSearchProbe?): Int {
        var position = start
        var entries = levels[level].getWord(word)
        while (entries != 0L) {
            probe?.checkWork()
            val index = (word shl 6) + entries.countTrailingZeroBits()
            if (level == 0) nodes[position++] = index else position = orderWord(level - 1, index, position, probe)
            entries = entries and (entries - 1)
        }
        return position
    }

    // A short cone can cross many empty words.
    fun prefersNodeScan(): Boolean = nodes.size == 0 ||
        nodes.size <= (nodes[nodes.size - 1] ushr 6) - (nodes[0] ushr 6) + 1

    // Re-read the current word: evaluating a node can invalidate a later node in that same word.
    fun nextPending(pending: Bits, from: Int, probe: LocalSearchProbe): Int {
        if (nodes.size == 0) return -1
        val start = maxOf(from, nodes[0])
        val lastWord = nodes[nodes.size - 1] ushr 6
        var word = start ushr 6
        if (word > lastWord) return -1
        var candidates = marked.getWord(word) and pending.getWord(word) and (-1L shl (start and 63))
        while (candidates == 0L) {
            probe.checkWork()
            if (++word > lastWord) return -1
            candidates = marked.getWord(word) and pending.getWord(word)
        }
        return (word shl 6) + candidates.countTrailingZeroBits()
    }
}
