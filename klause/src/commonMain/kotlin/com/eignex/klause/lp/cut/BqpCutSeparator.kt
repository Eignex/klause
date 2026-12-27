package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.lp.statesBothBounds
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.sqrt

// Affine representation of `y = x_u * x_v` in terms of an LP product column `wCol` and binary columns
// `vertexCol[u]`, `vertexCol[v]`: `y = sign * x[wCol] + cu * x_u + cv * x_v + c0`.
internal class BqpEdge(
    val u: Int,
    val v: Int,
    val wCol: Int,
    val sign: Long = 1L,
    val cu: Long = 0L,
    val cv: Long = 0L,
    val c0: Long = 0L,
) {
    fun evaluateY(primal: DoubleArray, colU: Int, colV: Int): Double =
        sign * primal[wCol] + cu * primal[colU] + cv * primal[colV] + c0
}

// One violated Boolean Quadric Polytope inequality `sum_i coefficients[i] * x[columns[i]] <= rhs`.
internal class BqpCut(
    val columns: IntArray,
    val coefficients: LongArray,
    val rhs: Long,
    val efficacy: Double,
) {
    fun toCut(): Cut = Cut(
        terms = SparseLongRow.takeSorted(columns, coefficients),
        rel = Relation.LE,
        rhs = rhs,
        global = true,
        family = CutFamily.BQP,
    )
}

// Boolean Quadric Polytope triangle (Padberg, 1989) and odd-cycle (Barahona & Mahjoub, 1986; De Simone, 1990)
// separator over binary variables and their bilinear product columns.
internal class BqpProductGraph(
    val vertexCols: IntArray,
    val edges: List<BqpEdge>,
) {
    val numVertices: Int get() = vertexCols.size
    val isEmpty: Boolean get() = edges.size < 3

    // Undirected adjacency lists: for vertex v, incident neighbor vertex and edge index.
    private val adjNeighbors: Array<IntArray>
    private val adjEdgeIds: Array<IntArray>

    // Forward-oriented adjacency lists (lower degree -> higher degree, tie by id) for O(m * a(G)) triangle listing.
    private val fwdNeighbors: Array<IntArray>
    private val fwdEdgeIds: Array<IntArray>

    init {
        val n = vertexCols.size
        val deg = IntArray(n)
        for (e in edges) {
            deg[e.u]++
            deg[e.v]++
        }
        adjNeighbors = Array(n) { IntArray(deg[it]) }
        adjEdgeIds = Array(n) { IntArray(deg[it]) }
        val pos = IntArray(n)
        for ((idx, e) in edges.withIndex()) {
            val pu = pos[e.u]++
            adjNeighbors[e.u][pu] = e.v
            adjEdgeIds[e.u][pu] = idx
            val pv = pos[e.v]++
            adjNeighbors[e.v][pv] = e.u
            adjEdgeIds[e.v][pv] = idx
        }

        val fwdLists = Array(n) { IntArrayList() }
        val fwdEdges = Array(n) { IntArrayList() }
        for ((idx, e) in edges.withIndex()) {
            val du = deg[e.u]
            val dv = deg[e.v]
            if (du < dv || (du == dv && e.u < e.v)) {
                fwdLists[e.u].add(e.v)
                fwdEdges[e.u].add(idx)
            } else {
                fwdLists[e.v].add(e.u)
                fwdEdges[e.v].add(idx)
            }
        }
        fwdNeighbors = Array(n) { v ->
            val count = fwdLists[v].size
            if (count <= 1) {
                fwdLists[v].toIntArray()
            } else {
                val order = argsortBy(count) { a, b -> fwdLists[v][a].compareTo(fwdLists[v][b]) }
                IntArray(count) { fwdLists[v][order[it]] }
            }
        }
        fwdEdgeIds = Array(n) { v ->
            val count = fwdLists[v].size
            if (count <= 1) {
                fwdEdges[v].toIntArray()
            } else {
                val order = argsortBy(count) { a, b -> fwdLists[v][a].compareTo(fwdLists[v][b]) }
                IntArray(count) { fwdEdges[v][order[it]] }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun separate(
        primal: DoubleArray,
        feasibilityTolerance: Double,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        onWork: (Long) -> Unit = {},
        tuning: CutTuning = CutTuning.DEFAULT,
        seenKeys: MutableSet<String>? = null,
    ): List<BqpCut> {
        if (isEmpty || maxCuts <= 0 || workLimit <= 0L || stop()) return emptyList()
        val tol = cutViolationTolerance(feasibilityTolerance)
        val efficacyFloor = minCutEfficacy(feasibilityTolerance, tuning.minCutEfficacy)
        val maxCandidates = maxOf(maxCuts * 2, tuning.modelCutMaxCandidates)

        var spent = 0L
        var pending = 0L
        fun charge(units: Long): Boolean {
            spent += units
            pending += units
            if (pending >= SEPARATOR_POLL_BATCH) {
                onWork(pending)
                stop.charge(pending)
                pending = 0L
                if (stop()) return false
            }
            return spent < workLimit
        }

        val m = edges.size
        val z = DoubleArray(m)
        val w0 = DoubleArray(m)
        val w1 = DoubleArray(m)
        val edgeValid = BooleanArray(m)
        for (idx in 0 until m) {
            if (!charge(1L)) break
            val e = edges[idx]
            val cu = vertexCols[e.u]
            val cv = vertexCols[e.v]
            if (cu !in primal.indices || cv !in primal.indices || e.wCol !in primal.indices) continue
            val xu = primal[cu]
            val xv = primal[cv]
            val wv = primal[e.wCol]
            if (!xu.isFinite() || !xv.isFinite() || !wv.isFinite()) continue
            val ye = e.evaluateY(primal, cu, cv)
            val ze = xu + xv - 2.0 * ye
            if (!ze.isFinite()) continue
            z[idx] = ze
            w0[idx] = maxOf(0.0, ze)
            w1[idx] = maxOf(0.0, 1.0 - ze)
            edgeValid[idx] = true
        }
        if (pending > 0L) {
            onWork(pending)
            stop.charge(pending)
            pending = 0L
        }
        if (stop() || spent >= workLimit) return emptyList()

        val candidates = ArrayList<BqpCut>()
        val localSeen = HashSet<String>()
        val scratchCoeffs = MutableIntLongMap()

        fun considerCycle(
            cycleVerts: IntArray,
            cycleEdges: IntArray,
            inF: BooleanArray,
            length: Int,
        ) {
            var fCount = 0
            for (t in 0 until length) if (inF[t]) fCount++
            if ((fCount and 1) == 0) return
            scratchCoeffs.clear()
            var rhs = ((fCount - 1) / 2).toLong()
            for (t in 0 until length) {
                val prevInF = inF[if (t == 0) length - 1 else t - 1]
                val nextInF = inF[t]
                val alpha = when {
                    prevInF && nextInF -> 1L
                    !prevInF && !nextInF -> -1L
                    else -> 0L
                }
                if (alpha != 0L) scratchCoeffs.addTo(vertexCols[cycleVerts[t]], alpha)
                val edge = edges[cycleEdges[t]]
                val beta = if (nextInF) -1L else 1L
                scratchCoeffs.addTo(edge.wCol, beta * edge.sign)
                if (edge.cu != 0L) scratchCoeffs.addTo(vertexCols[edge.u], beta * edge.cu)
                if (edge.cv != 0L) scratchCoeffs.addTo(vertexCols[edge.v], beta * edge.cv)
                rhs -= beta * edge.c0
            }
            var nnz = 0
            scratchCoeffs.forEach { _, v -> if (v != 0L) nnz++ }
            if (nnz == 0) return
            val cols = IntArray(nnz)
            var out = 0
            scratchCoeffs.forEach { c, v -> if (v != 0L) cols[out++] = c }
            cols.sort()
            val coeffs = LongArray(nnz) { scratchCoeffs.getOrDefault(cols[it], 0L) }
            var lhs = 0.0
            var normSq = 0.0
            for (i in 0 until nnz) {
                val c = coeffs[i].toDouble()
                lhs += c * primal[cols[i]]
                normSq += c * c
            }
            val violation = lhs - rhs.toDouble()
            if (!violation.isFinite() || violation <= tol) return
            val norm = sqrt(normSq)
            if (norm <= 0.0) return
            val efficacy = violation / norm
            if (!efficacy.isFinite() || efficacy <= efficacyFloor) return
            val key = cutSignature(cols, coeffs, rhs)
            if (seenKeys != null && key in seenKeys) return
            if (!localSeen.add(key)) return
            candidates.add(BqpCut(cols, coeffs, rhs, efficacy))
        }

        // Phase 1: Chiba-Nishizeki triangle listing (all 4 Padberg triangle inequalities per triangle).
        val triVerts = IntArray(3)
        val triEdges = IntArray(3)
        val triInF = BooleanArray(3)
        val triThreshold = 2.0 * tol
        outer@ for (u in 0 until numVertices) {
            val uNbrs = fwdNeighbors[u]
            val uEdges = fwdEdgeIds[u]
            for (a in uNbrs.indices) {
                val euv = uEdges[a]
                if (!edgeValid[euv]) continue
                val v = uNbrs[a]
                val vNbrs = fwdNeighbors[v]
                val vEdges = fwdEdgeIds[v]
                if (!charge(1L + minOf(uNbrs.size, vNbrs.size))) break@outer
                var i = a + 1
                var j = 0
                while (i < uNbrs.size && j < vNbrs.size) {
                    val nu = uNbrs[i]
                    val nv = vNbrs[j]
                    when {
                        nu < nv -> i++
                        nv < nu -> j++
                        else -> {
                            val euw = uEdges[i]
                            val evw = vEdges[j]
                            if (edgeValid[euw] && edgeValid[evw]) {
                                val zuv = z[euv]
                                val zvw = z[evw]
                                val zuw = z[euw]
                                triVerts[0] = u
                                triVerts[1] = v
                                triVerts[2] = nu
                                triEdges[0] = euv
                                triEdges[1] = evw
                                triEdges[2] = euw
                                // 1. z_uv + z_vw + z_uw <= 2
                                if (zuv + zvw + zuw - 2.0 > triThreshold) {
                                    triInF[0] = true
                                    triInF[1] = true
                                    triInF[2] = true
                                    considerCycle(triVerts, triEdges, triInF, 3)
                                }
                                // 2. z_uv - z_vw - z_uw <= 0
                                if (zuv - zvw - zuw > triThreshold) {
                                    triInF[0] = true
                                    triInF[1] = false
                                    triInF[2] = false
                                    considerCycle(triVerts, triEdges, triInF, 3)
                                }
                                // 3. z_vw - z_uv - z_uw <= 0
                                if (zvw - zuv - zuw > triThreshold) {
                                    triInF[0] = false
                                    triInF[1] = true
                                    triInF[2] = false
                                    considerCycle(triVerts, triEdges, triInF, 3)
                                }
                                // 4. z_uw - z_uv - z_vw <= 0
                                if (zuw - zuv - zvw > triThreshold) {
                                    triInF[0] = false
                                    triInF[1] = false
                                    triInF[2] = true
                                    considerCycle(triVerts, triEdges, triInF, 3)
                                }
                                if (candidates.size >= maxCandidates) break@outer
                            }
                            i++
                            j++
                        }
                    }
                }
            }
        }

        // Phase 2: Bipartite double-cover Dijkstra shortest paths for violated odd cycles (|C| >= 4).
        if (candidates.size < maxCandidates && !stop() && spent < workLimit) {
            separateOddCycles(
                w0 = w0,
                w1 = w1,
                edgeValid = edgeValid,
                cutoff = 1.0 - 2.0 * tol,
                maxCandidates = maxCandidates,
                candidatesSize = { candidates.size },
                charge = ::charge,
                onCycle = ::considerCycle,
            )
        }

        if (pending > 0L) {
            onWork(pending)
            stop.charge(pending)
        }
        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        val selected = selectNonparallelCuts(candidates, maxCuts, tuning.modelCutMaxCosine, cosine = ::bqpCutCosine)
        if (seenKeys != null) {
            for (cut in selected) seenKeys.add(cutSignature(cut.columns, cut.coefficients, cut.rhs))
        }
        return selected
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun separateOddCycles(
        w0: DoubleArray,
        w1: DoubleArray,
        edgeValid: BooleanArray,
        cutoff: Double,
        maxCandidates: Int,
        candidatesSize: () -> Int,
        charge: (Long) -> Boolean,
        onCycle: (IntArray, IntArray, BooleanArray, Int) -> Unit,
    ) {
        val n = numVertices
        val minIncident = DoubleArray(n) { Double.POSITIVE_INFINITY }
        val activeVerts = IntArrayList()
        for (v in 0 until n) {
            val eIds = adjEdgeIds[v]
            var best = Double.POSITIVE_INFINITY
            for (k in eIds.indices) {
                val eid = eIds[k]
                if (!edgeValid[eid]) continue
                val w = minOf(w0[eid], w1[eid])
                if (w < best) best = w
            }
            minIncident[v] = best
            // Any violated cycle of length >= 3 has at least one edge below cutoff / 3.
            if (best < cutoff * 0.5) activeVerts.add(v)
        }
        if (activeVerts.size < 3) return
        val order = argsortBy(activeVerts.size) { a, b ->
            minIncident[activeVerts[a]].compareTo(minIncident[activeVerts[b]])
        }
        val totalNodes = 2 * n
        val dist = DoubleArray(totalNodes)
        val prevNode = IntArray(totalNodes)
        val prevEdge = IntArray(totalNodes)
        val prevCross = BooleanArray(totalNodes)
        val visited = IntArray(totalNodes)
        var stamp = 0
        val heap = BqpMinHeap(totalNodes.coerceAtLeast(16))

        for (sIdx in order.indices) {
            if (candidatesSize() >= maxCandidates || !charge(1L)) break
            val src = activeVerts[order[sIdx]]
            val startNode = src shl 1
            val targetNode = startNode or 1
            stamp++
            if (stamp == Int.MAX_VALUE) {
                visited.fill(0)
                stamp = 1
            }
            heap.clear()
            visited[startNode] = stamp
            dist[startNode] = 0.0
            prevNode[startNode] = -1
            heap.push(startNode, 0.0)

            var found = false
            while (!heap.isEmpty) {
                val uDist = heap.peekKey()
                val uState = heap.pop()
                if (uDist >= cutoff) break
                if (uDist > dist[uState]) continue
                if (uState == targetNode) {
                    found = true
                    break
                }
                val u = uState ushr 1
                val parity = uState and 1
                val nbrs = adjNeighbors[u]
                val eIds = adjEdgeIds[u]
                if (!charge(1L + nbrs.size)) return
                for (k in nbrs.indices) {
                    val eid = eIds[k]
                    if (!edgeValid[eid]) continue
                    val v = nbrs[k]
                    // Same-side transition (e in C \ F, weight w0)
                    val d0 = uDist + w0[eid]
                    if (d0 < cutoff) {
                        val vSame = (v shl 1) or parity
                        if (visited[vSame] != stamp || d0 < dist[vSame]) {
                            visited[vSame] = stamp
                            dist[vSame] = d0
                            prevNode[vSame] = uState
                            prevEdge[vSame] = eid
                            prevCross[vSame] = false
                            heap.push(vSame, d0)
                        }
                    }
                    // Cross-side transition (e in F, weight w1)
                    val d1 = uDist + w1[eid]
                    if (d1 < cutoff) {
                        val vCross = (v shl 1) or (parity xor 1)
                        if (visited[vCross] != stamp || d1 < dist[vCross]) {
                            visited[vCross] = stamp
                            dist[vCross] = d1
                            prevNode[vCross] = uState
                            prevEdge[vCross] = eid
                            prevCross[vCross] = true
                            heap.push(vCross, d1)
                        }
                    }
                }
            }
            if (!found) continue
            extractSimpleOddCycle(
                startNode = startNode,
                targetNode = targetNode,
                prevNode = prevNode,
                prevEdge = prevEdge,
                prevCross = prevCross,
                numVertices = n,
                onCycle = onCycle,
            )
        }
    }

    // Reconstruct the closed walk from startNode to targetNode and shortcut any repeated vertex while keeping
    // the half with odd |F|, guaranteeing a simple cycle of length >= 3 with non-increasing weight.
    private fun extractSimpleOddCycle(
        startNode: Int,
        targetNode: Int,
        prevNode: IntArray,
        prevEdge: IntArray,
        prevCross: BooleanArray,
        numVertices: Int,
        onCycle: (IntArray, IntArray, BooleanArray, Int) -> Unit,
    ) {
        val revVerts = IntArrayList()
        val revEdges = IntArrayList()
        val revCross = ArrayList<Boolean>()
        var cur = targetNode
        while (cur != startNode && cur >= 0) {
            revEdges.add(prevEdge[cur])
            revCross.add(prevCross[cur])
            cur = prevNode[cur]
            if (cur >= 0) revVerts.add(cur ushr 1)
        }
        if (cur != startNode) return
        var len = revEdges.size
        if (len < 3) return
        var verts = IntArray(len) { revVerts[len - 1 - it] }
        var edgeArr = IntArray(len) { revEdges[len - 1 - it] }
        var crossArr = BooleanArray(len) { revCross[len - 1 - it] }

        val firstPos = IntArray(numVertices) { -1 }
        while (len >= 3) {
            var dupA = -1
            var dupB = -1
            for (i in 0 until len) {
                val v = verts[i]
                val prev = firstPos[v]
                if (prev >= 0) {
                    dupA = prev
                    dupB = i
                    break
                }
                firstPos[v] = i
            }
            for (i in 0 until len) firstPos[verts[i]] = -1
            if (dupA < 0) break
            // Split into subwalk [dupA .. dupB) and outer walk [0..dupA) + [dupB..len).
            var innerOdd = 0
            for (i in dupA until dupB) if (crossArr[i]) innerOdd++
            if ((innerOdd and 1) == 1) {
                val nextLen = dupB - dupA
                verts = IntArray(nextLen) { verts[dupA + it] }
                edgeArr = IntArray(nextLen) { edgeArr[dupA + it] }
                crossArr = BooleanArray(nextLen) { crossArr[dupA + it] }
                len = nextLen
            } else {
                val tailLen = len - dupB
                val nextLen = dupA + tailLen
                verts = IntArray(nextLen) { if (it < dupA) verts[it] else verts[dupB + (it - dupA)] }
                edgeArr = IntArray(nextLen) { if (it < dupA) edgeArr[it] else edgeArr[dupB + (it - dupA)] }
                crossArr = BooleanArray(nextLen) { if (it < dupA) crossArr[it] else crossArr[dupB + (it - dupA)] }
                len = nextLen
            }
        }
        if (len >= 3) onCycle(verts, edgeArr, crossArr, len)
    }
}

private class BqpMinHeap(initialCapacity: Int) {
    private var nodes = IntArray(initialCapacity)
    private var keys = DoubleArray(initialCapacity)
    private var size = 0

    val isEmpty: Boolean get() = size == 0

    fun clear() {
        size = 0
    }

    fun peekKey(): Double = keys[0]

    fun push(node: Int, key: Double) {
        if (size == nodes.size) {
            val next = nodes.size * 2
            nodes = nodes.copyOf(next)
            keys = keys.copyOf(next)
        }
        var idx = size++
        while (idx > 0) {
            val parent = (idx - 1) ushr 1
            if (keys[parent] <= key) break
            nodes[idx] = nodes[parent]
            keys[idx] = keys[parent]
            idx = parent
        }
        nodes[idx] = node
        keys[idx] = key
    }

    fun pop(): Int {
        val top = nodes[0]
        val lastIdx = --size
        if (lastIdx > 0) {
            val node = nodes[lastIdx]
            val key = keys[lastIdx]
            var idx = 0
            val half = lastIdx ushr 1
            while (idx < half) {
                var child = (idx shl 1) + 1
                val right = child + 1
                if (right < lastIdx && keys[right] < keys[child]) child = right
                if (key <= keys[child]) break
                nodes[idx] = nodes[child]
                keys[idx] = keys[child]
                idx = child
            }
            nodes[idx] = node
            keys[idx] = key
        }
        return top
    }
}

// Shared binary/discrete product structure extracted from a finite `Problem` + `LpRelaxation`.
internal class FiniteQuadraticProducts(
    val canonicalCol: IntArray,
    val isBinaryCol: BooleanArray,
    val bqpGraph: BqpProductGraph,
    val productMap: Map<Long, FiniteProductEdge>,
)

internal class FiniteProductEdge(
    val colA: Int,
    val colB: Int,
    val wCol: Int,
    val sign: Long,
    val ca: Long,
    val cb: Long,
    val c0: Long,
)

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
internal fun extractFiniteQuadraticProducts(
    problem: Problem,
    relaxation: LpRelaxation,
): FiniteQuadraticProducts {
    val numCols = relaxation.model.n
    var hasProductFactor = false
    var hasBinaryClause = false
    var hasTernaryClause = false
    for (factor in problem.factors) {
        when (factor) {
            is Product -> if (factor.kind == Product.Kind.INTEGER) hasProductFactor = true
            is Clause -> when (factor.literals.size) {
                2 -> hasBinaryClause = true
                3 -> hasTernaryClause = true
            }
            else -> Unit
        }
    }
    if (!hasProductFactor && !(hasBinaryClause && hasTernaryClause)) {
        return FiniteQuadraticProducts(
            canonicalCol = IntArray(0),
            isBinaryCol = BooleanArray(0),
            bqpGraph = BqpProductGraph(IntArray(0), emptyList()),
            productMap = emptyMap(),
        )
    }
    val parent = IntArray(numCols) { it }
    fun find(x: Int): Int {
        var r = x
        while (parent[r] != r) r = parent[r]
        var c = x
        while (c != r) {
            val n = parent[c]
            parent[c] = r
            c = n
        }
        return r
    }
    fun union(a: Int, b: Int) {
        val ra = find(a)
        val rb = find(b)
        if (ra == rb) return
        if (ra < rb) parent[rb] = ra else parent[ra] = rb
    }

    // 1. Canonicalize exact 2-column equalities (e.g. bool2int channeling `b - i = 0`).
    for (factor in problem.factors) {
        if (factor !is Linear || !factor.isUnconditional || !factor.isSingleComparison ||
            factor.realVars.isNotEmpty() || factor.hasRealStorage ||
            factor.op != LinearOp.EQ || factor.size != 2
        ) continue
        val constants = factor.integerConstants ?: continue
        var c0 = -1
        var c1 = -1
        var a0 = 0L
        var a1 = 0L
        var rhs = constants.bound
        var idx = 0
        var ok = true
        try {
            for (lit in factor.boolLits) {
                val col = relaxation.boolColOf.getOrElse(Lit.variable(lit)) { -1 }
                if (col < 0) {
                    ok = false
                    break
                }
                val raw = constants.coeff(idx)
                val coeff = if (Lit.isPositive(lit)) raw else {
                    rhs = subExact(rhs, raw)
                    mulExact(-1L, raw)
                }
                if (idx == 0) {
                    c0 = col
                    a0 = coeff
                } else {
                    c1 = col
                    a1 = coeff
                }
                idx++
            }
            if (ok) {
                for (v in factor.vars) {
                    val col = relaxation.intColOf.getOrElse(v) { -1 }
                    if (col < 0) {
                        ok = false
                        break
                    }
                    val raw = constants.coeff(idx)
                    if (idx == 0) {
                        c0 = col
                        a0 = raw
                    } else {
                        c1 = col
                        a1 = raw
                    }
                    idx++
                }
            }
        } catch (_: CheckedLongOverflowException) {
            ok = false
        }
        if (ok && idx == 2 && rhs == 0L && a0 != 0L &&
            a0 != Long.MIN_VALUE && a1 != Long.MIN_VALUE && a0 == -a1 && c0 != c1
        ) {
            union(c0, c1)
        }
    }
    val canonical = IntArray(numCols) { find(it) }

    // 2. Mark globally binary LP columns.
    val isBinary = BooleanArray(numCols)
    for (b in 0 until problem.numBoolVars) {
        val col = relaxation.boolColOf.getOrElse(b) { -1 }
        if (col >= 0) isBinary[canonical[col]] = true
    }
    for (v in 0 until problem.numIntVars) {
        if (!problem.statesBothBounds(v)) continue
        val dom = problem.rootDomainOf(v)
        if (dom.min >= 0L && dom.max <= 1L) {
            val col = relaxation.intColOf.getOrElse(v) { -1 }
            if (col >= 0) isBinary[canonical[col]] = true
        }
    }

    // 3. Collect binary implications from 2-literal clauses and detect Tseitin AND gates `t <=> a AND b`.
    val implications = LongHashSet()
    fun impKey(from: Int, to: Int): Long = (from.toLong() shl 32) or (to.toLong() and 0xFFFF_FFFFL)
    if (hasBinaryClause && hasTernaryClause) {
        for (factor in problem.factors) {
            if (factor !is Clause) continue
            val lits = factor.literals
            if (lits.size == 2) {
                implications.add(impKey(Lit.negate(lits[0]), lits[1]))
                implications.add(impKey(Lit.negate(lits[1]), lits[0]))
            }
        }
    }

    val pairMap = LinkedHashMap<Long, FiniteProductEdge>()
    fun pairKey(a: Int, b: Int): Long = (a.toLong() shl 32) or (b.toLong() and 0xFFFF_FFFFL)
    fun addProduct(colA: Int, colB: Int, wCol: Int, sign: Long, ca: Long, cb: Long, c0: Long) {
        val key = pairKey(colA, colB)
        if (key !in pairMap) {
            pairMap[key] = FiniteProductEdge(colA, colB, wCol, sign, ca, cb, c0)
        }
    }

    if (hasTernaryClause && !implications.isEmpty()) {
        for (factor in problem.factors) {
            if (factor !is Clause || factor.literals.size != 3) continue
            val lits = factor.literals
            for (pos in 0 until 3) {
                val t = lits[pos]
                val a = Lit.negate(lits[(pos + 1) % 3])
                val b = Lit.negate(lits[(pos + 2) % 3])
                if (!implications.contains(impKey(t, a)) || !implications.contains(impKey(t, b))) continue
                val rawT = relaxation.boolColOf.getOrElse(Lit.variable(t)) { -1 }
                val rawA = relaxation.boolColOf.getOrElse(Lit.variable(a)) { -1 }
                val rawB = relaxation.boolColOf.getOrElse(Lit.variable(b)) { -1 }
                if (rawT < 0 || rawA < 0 || rawB < 0) continue
                val cT = canonical[rawT]
                val cA = canonical[rawA]
                val cB = canonical[rawB]
                if (cA == cB || cT == cA || cT == cB) continue
                val uCol: Int
                val vCol: Int
                val posU: Boolean
                val posV: Boolean
                if (cA < cB) {
                    uCol = cA
                    vCol = cB
                    posU = Lit.isPositive(a)
                    posV = Lit.isPositive(b)
                } else {
                    uCol = cB
                    vCol = cA
                    posU = Lit.isPositive(b)
                    posV = Lit.isPositive(a)
                }
                val posT = Lit.isPositive(t)
                val su = if (posU) 1L else -1L
                val du = if (posU) 0L else 1L
                val sv = if (posV) 1L else -1L
                val dv = if (posV) 0L else 1L
                val st = if (posT) 1L else -1L
                val dt = if (posT) 0L else 1L
                // Solve `st*w + dt = (su*x_u + du)*(sv*x_v + dv)` for `x_u * x_v`.
                val sign = su * sv * st
                val cu = -(sv * dv)
                val cv = -(su * du)
                val c0 = su * sv * (dt - du * dv)
                addProduct(uCol, vCol, cT, sign, cu, cv, c0)
                break
            }
        }
    }

    // 4. Extract `Product.Kind.INTEGER` factors over bounded integer variables.
    for (factor in problem.factors) {
        if (factor !is Product || factor.kind != Product.Kind.INTEGER) continue
        val rawA = relaxation.intColOf.getOrElse(factor.a) { -1 }
        val rawB = relaxation.intColOf.getOrElse(factor.b) { -1 }
        val rawR = relaxation.intColOf.getOrElse(factor.result) { -1 }
        if (rawA < 0 || rawB < 0 || rawR < 0) continue
        val cA = canonical[rawA]
        val cB = canonical[rawB]
        val cR = canonical[rawR]
        val uCol = minOf(cA, cB)
        val vCol = maxOf(cA, cB)
        addProduct(uCol, vCol, cR, sign = 1L, ca = 0L, cb = 0L, c0 = 0L)
    }

    // 5. Build BQP graph from binary-binary off-diagonal products.
    val colToVertex = MutableIntIntMap()
    val vertexCols = IntArrayList()
    val bqpEdges = ArrayList<BqpEdge>()
    val edgeSeen = MutableLongIntMap()
    for (entry in pairMap.values) {
        if (entry.colA == entry.colB) continue
        if (!isBinary[entry.colA] || !isBinary[entry.colB]) continue
        val u = colToVertex.getOrDefault(entry.colA, -1).let { existing ->
            if (existing >= 0) existing else vertexCols.size.also {
                vertexCols.add(entry.colA)
                colToVertex.put(entry.colA, it)
            }
        }
        val v = colToVertex.getOrDefault(entry.colB, -1).let { existing ->
            if (existing >= 0) existing else vertexCols.size.also {
                vertexCols.add(entry.colB)
                colToVertex.put(entry.colB, it)
            }
        }
        val lo = minOf(u, v)
        val hi = maxOf(u, v)
        val key = (lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL)
        if (!edgeSeen.containsKey(key)) {
            edgeSeen.put(key, bqpEdges.size)
            val cu = if (u < v) entry.ca else entry.cb
            val cv = if (u < v) entry.cb else entry.ca
            bqpEdges.add(BqpEdge(lo, hi, entry.wCol, entry.sign, cu, cv, entry.c0))
        }
    }
    return FiniteQuadraticProducts(
        canonicalCol = canonical,
        isBinaryCol = isBinary,
        bqpGraph = BqpProductGraph(vertexCols.toIntArray(), bqpEdges),
        productMap = pairMap,
    )
}

internal class BqpCutSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.BQP

    private var cachedRelaxation: LpRelaxation? = null
    private var cachedGraph: BqpProductGraph? = null

    override fun separate(ctx: CutContext): List<Cut> {
        val graph = if (cachedRelaxation === ctx.relaxation) {
            cachedGraph
        } else {
            val extracted = extractFiniteQuadraticProducts(ctx.problem, ctx.relaxation).bqpGraph
            cachedRelaxation = ctx.relaxation
            cachedGraph = extracted
            extracted
        } ?: return emptyList()
        if (graph.isEmpty) return emptyList()
        val cuts = graph.separate(
            primal = ctx.primal,
            feasibilityTolerance = ctx.feasibilityTolerance,
            maxCuts = ctx.tuning.modelCutMaxCuts,
            workLimit = ctx.workLimit,
            stop = ctx.cancellation,
            onWork = ctx.onWork,
            tuning = ctx.tuning,
        )
        return cuts.map { it.toCut() }
    }
}

private fun cutSignature(cols: IntArray, coeffs: LongArray, rhs: Long): String = buildString {
    append(rhs)
    for (i in cols.indices) append(':').append(cols[i]).append(',').append(coeffs[i])
}

private fun bqpCutCosine(a: BqpCut, b: BqpCut): Double {
    var i = 0
    var j = 0
    var dot = 0.0
    var normA = 0.0
    var normB = 0.0
    val ac = a.columns
    val av = a.coefficients
    val bc = b.columns
    val bv = b.coefficients
    for (k in av.indices) normA += av[k].toDouble() * av[k].toDouble()
    for (k in bv.indices) normB += bv[k].toDouble() * bv[k].toDouble()
    val denom = sqrt(normA * normB)
    if (denom <= 0.0) return 0.0
    while (i < ac.size && j < bc.size) {
        when {
            ac[i] < bc[j] -> i++
            bc[j] < ac[i] -> j++
            else -> {
                dot += av[i].toDouble() * bv[j].toDouble()
                i++
                j++
            }
        }
    }
    return dot / denom
}
