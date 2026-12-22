package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.LayeredMddData
import com.eignex.klause.lowering.packLayeredMdd
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet

// Assigns ids `1..n` in first-occurrence order, keyed on char ranges of the transitions text so a repeated state
// name allocates nothing. The range hash is our own because String.hashCode is not guaranteed identical across
// Kotlin targets.
private class StateInterner(sizeHint: Int) {
    private var slotKey = arrayOfNulls<String>(tableSize(sizeHint))
    private var slotId = IntArray(slotKey.size)
    private var mask = slotKey.size - 1
    private var count = 0

    val size get() = count

    // The caller has already trimmed `text[from, to)`.
    fun intern(text: String, from: Int, to: Int): Int {
        var slot = hash(text, from, to) and mask
        while (true) {
            val k = slotKey[slot] ?: return insert(slot, text.substring(from, to))
            if (rangeEquals(k, text, from, to)) return slotId[slot]
            slot = (slot + 1) and mask
        }
    }

    // A `<start>`/`<final>` state may be absent from the transitions.
    fun internWhole(name: String): Int = intern(name, 0, name.length)

    fun idOf(name: String): Int {
        var slot = hash(name, 0, name.length) and mask
        while (true) {
            val k = slotKey[slot] ?: return -1
            if (k == name) return slotId[slot]
            slot = (slot + 1) and mask
        }
    }

    private fun insert(slot: Int, name: String): Int {
        slotKey[slot] = name
        val id = ++count
        slotId[slot] = id
        if (count * 3 >= slotKey.size * 2) grow()
        return id
    }

    private fun grow() {
        val oldKey = slotKey
        val oldId = slotId
        slotKey = arrayOfNulls(oldKey.size shl 1)
        slotId = IntArray(slotKey.size)
        mask = slotKey.size - 1
        for (j in oldKey.indices) {
            val k = oldKey[j] ?: continue
            var slot = hash(k, 0, k.length) and mask
            while (slotKey[slot] != null) slot = (slot + 1) and mask
            slotKey[slot] = k
            slotId[slot] = oldId[j]
        }
    }

    private companion object {
        fun tableSize(sizeHint: Int): Int {
            var cap = 16
            val want = sizeHint + (sizeHint shr 1) + 1 // ~1.5x headroom to keep the load factor low
            while (cap in 1 until want) cap = cap shl 1
            return cap
        }

        fun hash(s: String, from: Int, to: Int): Int {
            var h = 0
            for (i in from until to) h = 31 * h + s[i].code
            return h
        }

        fun rangeEquals(k: String, s: String, from: Int, to: Int): Boolean {
            if (k.length != to - from) return false
            for (i in k.indices) if (k[i] != s[from + i]) return false
            return true
        }
    }
}

// Src/symbol/dst columns of a regular/mdd transition list, states interned to dense ids `1..numStates`.
private class InternedTransitions(
    val numStates: Int,
    val idOf: (String) -> Int,
    val srcIds: IntArray,
    val symbols: LongArray,
    val dstIds: IntArray,
)

private fun trimStart(s: String, from: Int, to: Int): Int {
    var a = from
    while (a < to && s[a].isWhitespace()) a++
    return a
}

private fun trimEnd(s: String, from: Int, to: Int): Int {
    var b = to
    while (b > from && s[b - 1].isWhitespace()) b--
    return b
}

// Allocates neither a per-transition object nor a String per repeated state, which would dominate ingestion of a
// multi-million-transition MDD.
private fun internTransitions(text: String, firstState: String? = null): InternedTransitions {
    val n = text.length
    val interner = StateInterner(n / 8) // ~1 state per short transition tuple, an over-estimate
    if (firstState != null) interner.internWhole(firstState) // the start state must hold id 1
    val srcIds = IntArrayList()
    val symbols = LongArrayList()
    val dstIds = IntArrayList()
    var i = 0
    while (true) {
        while (i < n && text[i] != '(') i++
        if (i >= n) break
        i++
        val srcEnd = text.indexOf(',', i)
        val symEnd = text.indexOf(',', srcEnd + 1)
        val dstEnd = text.indexOf(')', symEnd + 1)
        require(srcEnd in 0 until symEnd && dstEnd > symEnd) { "malformed transition near $i" }
        srcIds.add(interner.intern(text, trimStart(text, i, srcEnd), trimEnd(text, i, srcEnd)))
        symbols.add(parseLongIn(text, trimStart(text, srcEnd + 1, symEnd), trimEnd(text, srcEnd + 1, symEnd)))
        dstIds.add(interner.intern(text, trimStart(text, symEnd + 1, dstEnd), trimEnd(text, symEnd + 1, dstEnd)))
        i = dstEnd + 1
    }
    return InternedTransitions(
        interner.size,
        interner::idOf,
        srcIds.toIntArray(),
        symbols.toLongArray(),
        dstIds.toIntArray(),
    )
}

// Each 1-based transition column names a source symbol, independent of the sequence a group row constrains.
internal class RegularAutomaton(
    val numStates: Int,
    val alphabet: LongArray,
    val transitions: LongArray,
    val q0: Int,
    val accepting: IntArray,
) {
    val offset: Long? = alphabet.first().let { first ->
        if (first + alphabet.lastIndex == alphabet.last() && first >= 1L - Long.MAX_VALUE) 1L - first else null
    }
}

// Group rows share one `<transitions>` String object and distinct constraints hold distinct objects, so `===`
// reuses within a group and never conflates unrelated text. A throw is not cached.
@Suppress("AvoidReferentialEquality")
private inline fun Compiler.Builder.automatonFor(text: String, compute: () -> RegularAutomaton): RegularAutomaton {
    cachedAutomaton?.let { if (text === cachedAutomatonText) return it }
    val built = compute()
    cachedAutomatonText = text
    cachedAutomaton = built
    return built
}

// The table spans the distinct symbols, even when two labels are a signed word apart.
private fun buildAutomaton(trs: InternedTransitions, numStates: Int, q0: Int, accepting: IntArray): RegularAutomaton {
    val distinct = LongHashSet()
    for (symbol in trs.symbols) distinct.add(symbol)
    val alphabet = distinct.toLongArray().also { it.sort() }
    val table = LongArray(numStates * alphabet.size) // 0 = dead state
    for (k in trs.symbols.indices) {
        val column = alphabet.binarySearchLong(trs.symbols[k])
        val cell = (trs.srcIds[k] - 1) * alphabet.size + column
        val dst = trs.dstIds[k].toLong()
        val existing = table[cell]
        if (existing != 0L && existing != dst) {
            throw UnsupportedXcsp3Exception("regular/mdd: nondeterministic transitions are unsupported")
        }
        table[cell] = dst
    }
    return RegularAutomaton(numStates, alphabet, table, q0, accepting)
}

internal fun Compiler.Builder.regular(e: XmlElement) {
    val text = requireNotNull(e.child("transitions")).textContent
    val automaton = automatonFor(text) {
        // The start state is interned first (id 1), then the transitions, then any final absent from
        // them, so state ids follow first-occurrence order in the source.
        val start = requireNotNull(e.child("start")).textContent.trim()
        val trs = internTransitions(text, start)
        if (trs.symbols.isEmpty()) throw UnsupportedXcsp3Exception("regular/mdd: no transitions")
        val finals = requireNotNull(e.child("final")).textContent.splitWs()
        val extra = HashMap<String, Int>()
        fun resolve(name: String): Int {
            val id = trs.idOf(name)
            if (id != -1) return id
            return extra.getOrPut(name) { trs.numStates + extra.size + 1 }
        }
        val q0 = resolve(start)
        val accepting = IntArray(finals.size) { resolve(finals[it]) }
        buildAutomaton(trs, trs.numStates + extra.size, q0, accepting)
    }
    emitRegular(listVars(e), automaton)
}

// A null layered form selects the Regular fallback.
internal class MddResult(val layered: LayeredMddData?)

@Suppress("AvoidReferentialEquality")
private inline fun Compiler.Builder.mddResultFor(text: String, compute: () -> MddResult): MddResult {
    cachedMddResult?.let { if (text === cachedMddText) return it }
    val built = compute()
    cachedMddText = text
    cachedMddResult = built
    return built
}

// A cleanly layered diagram (every state at one depth, all sinks at the final depth) lowers onto the layered Mdd
// factor; any other falls back to a flattened Regular automaton.
internal fun Compiler.Builder.mdd(e: XmlElement) {
    val text = requireNotNull(e.child("transitions")).textContent
    val seq = listVars(e)
    val layered = mddResultFor(text) {
        val trs = internTransitions(text)
        if (trs.symbols.isEmpty()) throw UnsupportedXcsp3Exception("regular/mdd: no transitions")
        MddResult(layerMdd(trs))
    }.layered
    if (layered != null && layered.nLayers == seq.size) {
        factors.add(layered.toMdd(seq))
        return
    }
    val automaton = automatonFor(text) { buildMddAutomaton(internTransitions(text)) }
    emitRegular(seq, automaton)
}

// The unique source node with no incoming arcs.
private fun mddRoot(numStates: Int, isSrc: BooleanArray, isDst: BooleanArray): Int {
    var root = -1
    for (id in 1..numStates) {
        if (isSrc[id] && !isDst[id]) {
            if (root != -1) throw UnsupportedXcsp3Exception("mdd: multiple root nodes")
            root = id
        }
    }
    return root
}

// Flattened-DFA fallback: a `Regular` automaton over the mdd's states (the sinks are the accepting set).
private fun buildMddAutomaton(trs: InternedTransitions): RegularAutomaton {
    val q = trs.numStates
    val isSrc = BooleanArray(q + 1)
    val isDst = BooleanArray(q + 1)
    for (k in trs.srcIds.indices) {
        isSrc[trs.srcIds[k]] = true
        isDst[trs.dstIds[k]] = true
    }
    val q0 = mddRoot(q, isSrc, isDst)
    if (q0 == -1) throw UnsupportedXcsp3Exception("mdd: no root node")
    val accepting = IntArrayList()
    for (id in 1..q) if (isDst[id] && !isSrc[id]) accepting.add(id)
    return buildAutomaton(trs, q, q0, accepting.toIntArray())
}

// Null when the diagram is not cleanly layered.
private fun layerMdd(trs: InternedTransitions): LayeredMddData? {
    val q = trs.numStates
    val nEdges = trs.srcIds.size
    val isSrc = BooleanArray(q + 1)
    val isDst = BooleanArray(q + 1)
    for (k in 0 until nEdges) {
        isSrc[trs.srcIds[k]] = true
        isDst[trs.dstIds[k]] = true
    }
    val root = mddRoot(q, isSrc, isDst)
    if (root == -1) return null

    // CSR adjacency (dst per src) for the layering BFS.
    val outStart = IntArray(q + 2)
    for (k in 0 until nEdges) outStart[trs.srcIds[k] + 1]++
    for (s in 1..q + 1) outStart[s] += outStart[s - 1]
    val cursor = outStart.copyOf()
    val adjDst = IntArray(nEdges)
    for (k in 0 until nEdges) adjDst[cursor[trs.srcIds[k]]++] = trs.dstIds[k]

    val layer = IntArray(q + 1) { -1 }
    layer[root] = 0
    var maxLayer = 0
    val queue = IntArrayDeque()
    queue.addLast(root)
    while (queue.isNotEmpty()) {
        val s = queue.removeFirst()
        val nl = layer[s] + 1
        for (i in outStart[s] until outStart[s + 1]) {
            val d = adjDst[i]
            if (layer[d] == -1) {
                layer[d] = nl
                if (nl > maxLayer) maxLayer = nl
                queue.addLast(d)
            } else if (layer[d] != nl) {
                return null // reachable at two depths — not layered
            }
        }
    }
    val nLayers = maxLayer
    for (id in 1..q) {
        if (layer[id] == -1) return null // unreachable from the root
        // A sink (no outgoing edge) must sit at the final layer, else it is a short accepting path.
        if (outStart[id] == outStart[id + 1] && layer[id] != nLayers) return null
    }

    val countPerLayer = IntArray(nLayers + 1)
    val localIdx = IntArray(q)
    for (id in 1..q) {
        localIdx[id - 1] = countPerLayer[layer[id]]
        countPerLayer[layer[id]]++
    }
    val nodeLayer = IntArray(q) { layer[it + 1] }
    val edgeSrc = IntArray(nEdges) { trs.srcIds[it] - 1 }
    val edgeDst = IntArray(nEdges) { trs.dstIds[it] - 1 }
    val accepting = IntArrayList()
    for (id in 1..q) if (layer[id] == nLayers) accepting.add(id - 1)
    return packLayeredMdd(
        nLayers, countPerLayer, localIdx, nodeLayer,
        edgeSrc, trs.symbols, edgeDst, root - 1, accepting.toIntArray(),
    )
}

// Contiguous labels admit an affine shift unless moving the first label to 1 overflows.
private fun Compiler.Builder.emitRegular(seqVars: IntArray, automaton: RegularAutomaton) {
    if (seqVars.isEmpty()) throw UnsupportedXcsp3Exception("regular/mdd: empty sequence list")
    val offset = automaton.offset
    val seq = if (offset == 0L) {
        seqVars
    } else {
        IntArray(seqVars.size) { i ->
            val sv = seqVars[i]
            val c = newAuxVar(1L, automaton.alphabet.size.toLong())
            if (offset == null) {
                factors.add(Element(c, sv, automaton.alphabet, arrIsVars = false, indexOffset = 1))
            } else {
                factors.add(Linear(longArrayOf(1, -1), intArrayOf(c, sv), LinearOp.EQ, offset))
            }
            c
        }
    }
    factors.add(
        Regular(
            seq = seq,
            numStates = automaton.numStates,
            alphabetSize = automaton.alphabet.size,
            transitions = automaton.transitions,
            q0 = automaton.q0,
            accepting = automaton.accepting,
        ),
    )
}
