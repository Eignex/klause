package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.table.SparseRegular
import com.eignex.klause.formats.NameIds
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.lowering.LayeredMddData
import com.eignex.klause.lowering.packLayeredMdd
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Src/symbol/dst columns of a regular/mdd transition list, states interned to dense ids `1..numStates`.
private class InternedTransitions(
    private val states: NameIds,
    val srcIds: IntArray,
    val symbols: LongArray,
    val dstIds: IntArray,
) {
    val numStates: Int get() = states.size

    // Numbers a state that no transition names after the others.
    fun stateId(name: String): Int = states.intern(name) + 1
}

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
    val states = NameIds(n / 8) // ~1 state per short transition tuple, an over-estimate
    if (firstState != null) states.intern(firstState) // the start state must hold id 1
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
        srcIds.add(states.intern(text, trimStart(text, i, srcEnd), trimEnd(text, i, srcEnd)) + 1)
        symbols.add(parseLongIn(text, trimStart(text, srcEnd + 1, symEnd), trimEnd(text, srcEnd + 1, symEnd)))
        dstIds.add(states.intern(text, trimStart(text, symEnd + 1, dstEnd), trimEnd(text, symEnd + 1, dstEnd)) + 1)
        i = dstEnd + 1
    }
    return InternedTransitions(states, srcIds.toIntArray(), symbols.toLongArray(), dstIds.toIntArray())
}

// Deduplicated deterministic sparse transitions shared across a group's rows.
internal class SparseAutomaton(
    val numStates: Int,
    val srcStates: IntArray,
    val symbols: LongArray,
    val dstStates: IntArray,
    val q0: Int,
    val accepting: IntArray,
)

// Validates determinism and deduplicates identical triples in O(E log E) without a states × alphabet table.
private fun buildAutomaton(trs: InternedTransitions, q0: Int, accepting: IntArray): SparseAutomaton {
    val n = trs.symbols.size
    val order = argsortBy(n) { a, b ->
        val cmpSrc = trs.srcIds[a].compareTo(trs.srcIds[b])
        if (cmpSrc != 0) cmpSrc else trs.symbols[a].compareTo(trs.symbols[b])
    }
    val keptSrc = IntArray(n)
    val keptSym = LongArray(n)
    val keptDst = IntArray(n)
    var kept = 0
    for (i in order.indices) {
        val k = order[i]
        val s = trs.srcIds[k]
        val sym = trs.symbols[k]
        val d = trs.dstIds[k]
        if (kept > 0 && keptSrc[kept - 1] == s && keptSym[kept - 1] == sym) {
            if (keptDst[kept - 1] != d) {
                throw UnsupportedXcsp3Exception("regular/mdd: nondeterministic transitions are unsupported")
            }
            continue
        }
        keptSrc[kept] = s
        keptSym[kept] = sym
        keptDst[kept] = d
        kept++
    }
    return SparseAutomaton(
        numStates = trs.numStates,
        srcStates = if (kept == n) keptSrc else keptSrc.copyOf(kept),
        symbols = if (kept == n) keptSym else keptSym.copyOf(kept),
        dstStates = if (kept == n) keptDst else keptDst.copyOf(kept),
        q0 = q0,
        accepting = accepting,
    )
}

internal fun Compiler.Builder.regular(e: XmlElement) {
    val text = requireNotNull(e.child("transitions")).textContent
    val automaton = automata.get(text) {
        // The start state is interned first (id 1), then the transitions, then any final absent from
        // them, so state ids follow first-occurrence order in the source.
        val start = requireNotNull(e.child("start")).textContent.trim()
        val trs = internTransitions(text, start)
        if (trs.symbols.isEmpty()) throw UnsupportedXcsp3Exception("regular/mdd: no transitions")
        val finals = requireNotNull(e.child("final")).textContent.splitWhitespace()
        buildAutomaton(trs, trs.stateId(start), IntArray(finals.size) { trs.stateId(finals[it]) })
    }
    emitRegular(listVars(e), automaton)
}

// A null layered form selects the Regular fallback.
internal class MddResult(val layered: LayeredMddData?)

// A cleanly layered diagram (every state at one depth, all sinks at the final depth) lowers onto the layered Mdd
// factor; any other falls back to a flattened Regular automaton.
internal fun Compiler.Builder.mdd(e: XmlElement) {
    val text = requireNotNull(e.child("transitions")).textContent
    val seq = listVars(e)
    val layered = mddResults.get(text) {
        val trs = internTransitions(text)
        if (trs.symbols.isEmpty()) throw UnsupportedXcsp3Exception("regular/mdd: no transitions")
        MddResult(layerMdd(trs))
    }.layered
    if (layered != null && layered.nLayers == seq.size) {
        factors.add(layered.toMdd(seq))
        return
    }
    val automaton = automata.get(text) { buildMddAutomaton(internTransitions(text)) }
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

// Flattened-DFA fallback: a sparse automaton over the mdd's states (the sinks are the accepting set).
private fun buildMddAutomaton(trs: InternedTransitions): SparseAutomaton {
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
    return buildAutomaton(trs, q0, accepting.toIntArray())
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

private fun Compiler.Builder.emitRegular(seqVars: IntArray, automaton: SparseAutomaton) {
    if (seqVars.isEmpty()) throw UnsupportedXcsp3Exception("regular/mdd: empty sequence list")
    factors.add(
        SparseRegular(
            seq = seqVars,
            numStates = automaton.numStates,
            srcStates = automaton.srcStates,
            symbols = automaton.symbols,
            dstStates = automaton.dstStates,
            q0 = automaton.q0,
            accepting = automaton.accepting,
        ),
    )
}
