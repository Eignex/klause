package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.forEachPropagatedImplication
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

// Resumable Boolean candidate offset and unchanged-matrix implication harvest retained across interrupted rounds.
internal class ImplicationResumeState {
    var nextBoolVar: Int = 0
    var slotLogAtStop: Int = -1
    var boolLogAtStop: Int = -1
    var intLogAtStop: Int = -1
    internal var pendingAdj: ImplicationGraph.Adjacency? = null

    fun unchangedSinceStop(matrix: PresolveMatrix, isFinite: Boolean): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize &&
            boolLogAtStop == matrix.changeLog.boolColLogSize &&
            (!isFinite || intLogAtStop == matrix.changeLog.intColLogSize)

    fun recordStop(matrix: PresolveMatrix, nextVar: Int, adj: ImplicationGraph.Adjacency?) {
        nextBoolVar = if (matrix.numBoolVars > 0) nextVar.coerceIn(0, matrix.numBoolVars) else 0
        slotLogAtStop = matrix.changeLog.slotLogSize
        boolLogAtStop = matrix.changeLog.boolColLogSize
        intLogAtStop = matrix.changeLog.intColLogSize
        pendingAdj = adj
    }

    fun clear() {
        nextBoolVar = 0
        slotLogAtStop = -1
        boolLogAtStop = -1
        intLogAtStop = -1
        pendingAdj = null
    }
}

// Harvests `lit -> lit` implications by pinning free Booleans as `Probing` does, then collapses each
// mutual-implication cycle to one representative by renaming (rebuilt by `asRebuilds`), and drops each
// binary clause whose implication is already reachable through other binary clauses.
internal object ImplicationGraph {

    // Runs implication-graph SCC alias collapse, unit-contradiction checks, and transitive binary-clause
    // reduction directly on PresolveMatrix. When isFinite is true and finiteProblem is supplied, harvests
    // propagator-implied edges as well as binary clauses.
    fun reduceOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        isFinite: Boolean,
        objectiveBoolVars: Set<Int> = emptySet(),
        finiteProblem: BakedProblem? = null,
        control: ExecutionControl = ExecutionControl.Never,
        resume: ImplicationResumeState = ImplicationResumeState(),
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (resume.nextBoolVar == 0 && resume.pendingAdj == null &&
            matrix.idleSince(cursor, empty = matrix.numBoolVars == 0, bools = true, ints = isFinite)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        val work = GraphWork(control, DEFAULT_PASS_WORK_WEIGHT)
        if (!work.check()) return MatrixPassResult.INTERRUPTED

        val implications = if (isFinite && finiteProblem != null && hasLiveUnfixedBool(matrix) &&
            (!matrix.modified || hasNonBinaryBoolFactor(matrix))
        ) {
            val probeProblem = when (val view = buildLocalProbeProblem(finiteProblem, matrix, control)) {
                is LocalProbeView.Ready -> view.problem
                LocalProbeView.Refuted -> {
                    resume.clear()
                    matrix.syncCursor(cursor)
                    return MatrixPassResult.REFUTED
                }
                LocalProbeView.Interrupted -> {
                    return MatrixPassResult.INTERRUPTED
                }
            }
            val budget = control.presolveBudget()
            if (budget != null && !budget.admitsRootConstruction(probeProblem, control)) {
                budget.activeInvocation?.interrupted = true
                return MatrixPassResult.INTERRUPTED
            }
            val reusePending = resume.pendingAdj != null &&
                resume.pendingAdj!!.nodeCount == 2 * probeProblem.numBoolVars &&
                resume.unchangedSinceStop(matrix, isFinite)
            val adj = if (reusePending) checkNotNull(resume.pendingAdj) else Adjacency(2 * probeProblem.numBoolVars)
            val startVar = resume.nextBoolVar.coerceIn(0, probeProblem.numBoolVars)
            val wrap = !reusePending && startVar > 0
            val stoppedVar = probeProblem.forEachPropagatedImplication(
                cancellation = control,
                startVar = startVar,
                wrap = wrap,
                addEdge = adj::addEdge,
            )
            if (stoppedVar >= 0) {
                resume.recordStop(matrix, if (stoppedVar >= probeProblem.numBoolVars) 0 else stoppedVar, adj)
                return MatrixPassResult.INTERRUPTED
            }
            resume.pendingAdj = null
            adj
        } else {
            resume.pendingAdj = null
            binaryMatrixImplications(matrix, work)
                ?: return MatrixPassResult.INTERRUPTED
        }
        if (!work.check()) return MatrixPassResult.INTERRUPTED

        val discovery = equivalentVariableMerges(matrix.numBoolVars, implications, objectiveBoolVars, work)
            ?: return MatrixPassResult.INTERRUPTED
        if (discovery.infeasible) {
            matrix.markInfeasible()
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        val merges = compatibleMatrixMerges(matrix, discovery.merges, work)
            ?: return MatrixPassResult.INTERRUPTED

        var changed = false
        if (merges.isNotEmpty()) {
            val applied = applyMatrixMerges(matrix, merges, work, control)
            if (applied == null) {
                return MatrixPassResult(changed = false, infeasible = matrix.infeasible, interrupted = true)
            }
            changed = applied
            if (matrix.infeasible) {
                resume.clear()
                matrix.syncCursor(cursor)
                return MatrixPassResult.REFUTED
            }
        }

        val droppedTransitive = dropTransitivelyRedundantMatrixBinaries(matrix, work, control)
        if (droppedTransitive) changed = true
        val interrupted = !work.check()
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        }
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun hasNonBinaryBoolFactor(matrix: PresolveMatrix): Boolean {
        val nb = matrix.numBoolVars
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                if (row.hasBools || row.activator != LinearRow.ALWAYS) return true
                continue
            }
            val f = matrix.factorOrNull(slot) ?: continue
            if (!isCleanBinary(f, nb) && f.boolVars.isNotEmpty()) return true
        }
        return false
    }

    private fun binaryMatrixImplications(matrix: PresolveMatrix, work: GraphWork): Adjacency? {
        if (!work.check()) return null
        val nb = matrix.numBoolVars
        val adj = Adjacency(2 * nb)
        for (slot in 0 until matrix.slotCount) {
            if (!work.visit()) return null
            val f = matrix.factorOrNull(slot) ?: continue
            if (!isCleanBinary(f, nb)) continue
            val (a, b) = implicationEdges(f as Clause)
            if (!work.visit()) return null
            adj.addEdge(a.first, a.second)
            if (!work.visit()) return null
            adj.addEdge(b.first, b.second)
        }
        return adj
    }

    private fun mergeTargetLits(numBoolVars: Int, merges: List<BoolMerge>, work: GraphWork): IntArray? {
        val targets = IntArray(numBoolVars)
        for (v in 0 until numBoolVars) {
            if (!work.visit()) return null
            targets[v] = Lit.make(v, true)
        }
        for (merge in merges) {
            if (!work.visit()) return null
            targets[merge.from] = Lit.make(merge.into, !merge.flipped)
        }
        return targets
    }

    private fun compatibleMatrixMerges(
        matrix: PresolveMatrix,
        candidates: List<BoolMerge>,
        work: GraphWork,
    ): List<BoolMerge>? {
        if (candidates.isEmpty()) return candidates
        val targetLit = mergeTargetLits(matrix.numBoolVars, candidates, work) ?: return null
        for (slot in 0 until matrix.slotCount) {
            if (!work.visit()) return null
            if (!matrix.isLive(slot)) continue
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                rejectIncompatibleRowMerges(row, targetLit, work)
            } else {
                val f = matrix.factorOrNull(slot) ?: continue
                if (f !is Clause) {
                    if (f is ReifiedPseudoBoolean) restoreAuxiliarySeparation(f, targetLit, work)
                    for (bv in f.boolVars) {
                        if (!work.visit()) return null
                        if (bv < targetLit.size && !Lit.isPositive(targetLit[bv])) {
                            targetLit[bv] = Lit.make(bv, true)
                        }
                    }
                }
            }
        }
        val compatible = ArrayList<BoolMerge>()
        for (candidate in candidates) {
            if (!work.visit()) return null
            if (targetLit[candidate.from] == Lit.make(candidate.into, !candidate.flipped)) compatible.add(candidate)
        }
        return compatible
    }

    private fun rejectIncompatibleRowMerges(row: MatrixRow, targetLit: IntArray, work: GraphWork) {
        val act = row.activator
        if (act != LinearRow.ALWAYS && !Lit.isPositive(targetLit[act])) {
            targetLit[act] = Lit.make(act, true)
        }
        if (!row.hasBools) return
        for (k in 0 until row.size) {
            if (!work.visit()) return
            val ref = row.refs[k]
            if (!Term.isBool(ref)) continue
            val bodyVar = Lit.variable(Term.lit(ref))
            if (!Lit.isPositive(targetLit[bodyVar])) {
                targetLit[bodyVar] = Lit.make(bodyVar, true)
            }
            if (act != LinearRow.ALWAYS && Lit.variable(targetLit[act]) == Lit.variable(targetLit[bodyVar])) {
                targetLit[act] = Lit.make(act, true)
                targetLit[bodyVar] = Lit.make(bodyVar, true)
            }
        }
    }

    private fun applyMatrixMerges(
        matrix: PresolveMatrix,
        merges: List<BoolMerge>,
        work: GraphWork,
        control: ExecutionControl,
    ): Boolean? {
        val targetLit = mergeTargetLits(matrix.numBoolVars, merges, work) ?: return null
        val boolMap = IntArray(matrix.numBoolVars)
        for (v in boolMap.indices) {
            if (!work.visit()) return null
            boolMap[v] = Lit.variable(targetLit[v])
        }
        val intMap = IntArray(matrix.numIntVars)
        for (v in intMap.indices) {
            if (!work.visit()) return null
            intMap[v] = v
        }
        val mapping = VarRemap(boolMap, intMap)

        val affected = IntArrayList()
        val seen = IntHashSet()
        for (m in merges) {
            if (!work.visit()) return null
            val slots = matrix.liveBoolSlots(m.from, control)
            for (slot in slots) {
                if (seen.add(slot)) affected.add(slot)
            }
        }
        val ordered = affected.toIntArray().also { it.sort() }
        val clauseLitsBuf = IntArrayList()
        val clauseSeen = IntHashSet()
        return matrix.runTransaction(control) {
            var anyMutated = false
            for (slot in ordered) {
                if (!work.visit()) return@runTransaction null
                if (!matrix.isLive(slot)) continue
                if (matrix.isNonLinear(slot)) {
                    val f = matrix.factorOrNull(slot) ?: continue
                    if (f is Clause) {
                        val rewritten = remapClauseLits(f.literals, targetLit, clauseLitsBuf, clauseSeen, work)
                        if (!work.check()) return@runTransaction null
                        if (rewritten == null) {
                            matrix.tombstone(slot, control)
                            anyMutated = true
                            continue
                        }
                        if (rewritten.isEmpty()) {
                            matrix.markInfeasible()
                            anyMutated = true
                            continue
                        }
                        if (rewritten.size == 1) {
                            val lit = rewritten[0]
                            val bv = Lit.variable(lit)
                            if (bv < matrix.numBoolVars) {
                                matrix.pinBool(bv, Lit.isPositive(lit), control)
                            }
                        }
                        matrix.replaceFactor(slot, Clause(rewritten), control)
                        anyMutated = true
                    } else {
                        val remapped = f.remap(mapping)
                        matrix.replaceFactor(slot, remapped, control)
                        anyMutated = true
                    }
                } else {
                    val row = matrix.rowOrNull(slot) ?: continue
                    val origin = matrix.originOrNull(slot)
                    val remappedRow = row.remapBools(boolMap)
                    if (remappedRow !== row) {
                        val remappedOrigin = origin?.remap(mapping)
                        matrix.replaceRow(
                            slot = slot,
                            newRow = remappedRow,
                            foldSingleVar = false,
                            control = control,
                            origin = remappedOrigin,
                        )
                        anyMutated = true
                    }
                }
            }
            if (!work.check()) return@runTransaction null
            if (anyMutated) {
                matrix.pushRebuild(merges.asRebuilds())
            }
            anyMutated
        }
    }

    // Remaps clause literals under `targetLit` (supporting polarity flips), deduplicating and returning null on
    // tautologies.
    private fun remapClauseLits(
        literals: IntArray,
        targetLit: IntArray,
        out: IntArrayList,
        seen: IntHashSet,
        work: GraphWork,
    ): IntArray? {
        out.clear()
        seen.clear()
        for (lit in literals) {
            if (!work.visit()) return null
            val v = Lit.variable(lit)
            val mapped = if (v < targetLit.size) {
                val target = targetLit[v]
                if (Lit.isPositive(lit)) target else Lit.negate(target)
            } else {
                lit
            }
            if (Lit.negate(mapped) in seen) return null
            if (seen.add(mapped)) out.add(mapped)
        }
        return out.toIntArray()
    }

    private fun dropTransitivelyRedundantMatrixBinaries(
        matrix: PresolveMatrix,
        work: GraphWork,
        control: ExecutionControl,
    ): Boolean {
        val nb = matrix.numBoolVars
        val binarySlots = IntArrayList()
        for (slot in 0 until matrix.slotCount) {
            if (!work.visit()) return false
            val f = matrix.factorOrNull(slot) ?: continue
            if (isCleanBinary(f, nb)) binarySlots.add(slot)
        }
        if (binarySlots.size < 2) return false

        val adj = Adjacency(2 * nb)
        val live = MutableLongIntMap()
        for (k in 0 until binarySlots.size) {
            if (!work.visit()) return false
            val c = matrix.factorOrNull(binarySlots[k]) as Clause
            val (e1, e2) = implicationEdges(c)
            adj.addEdge(e1.first, e1.second)
            adj.addEdge(e2.first, e2.second)
            live.addTo(e1.key, 1)
            live.addTo(e2.key, 1)
        }

        var dropped = false
        val stack = IntArrayList()
        val seenEpoch = IntArray(2 * nb)
        var epoch = 0
        for (k in 0 until binarySlots.size) {
            if (!work.visit()) break
            val slot = binarySlots[k]
            val c = matrix.factorOrNull(slot) as? Clause ?: continue
            val (e1, e2) = implicationEdges(c)
            live.addTo(e1.key, -1)
            live.addTo(e2.key, -1)
            if (++epoch == 0) {
                seenEpoch.fill(0)
                epoch = 1
            }
            val isReachable = reachable(adj, live, e1.first, e1.second, stack, seenEpoch, epoch, work)
            if (isReachable == true) {
                matrix.tombstone(slot, control)
                dropped = true
            } else {
                live.addTo(e1.key, 1)
                live.addTo(e2.key, 1)
            }
            if (isReachable == null) break
        }
        return dropped
    }

    // An atom literal has no node in the literal graph.
    private fun isCleanBinary(f: Factor, numBoolVars: Int): Boolean =
        f is Clause && f.literals.size == 2 && f.allLiteralsBool(numBoolVars)

    private class EquivalenceDiscovery(val merges: List<BoolMerge>, val infeasible: Boolean)

    // Merges each non-objective Boolean `w` into the smallest-id representative `r` in its SCC pair,
    // supporting both same-polarity (`w ⇔ r`) and opposite-polarity (`w ⇔ ¬r`) equivalences. Flipped
    // merges are later restricted to clause-only variables in `compatibleMatrixMerges`. A component
    // holding both polarities of any variable proves infeasibility immediately. Objective variables never
    // merge: a merged variable is left unconstrained, and the objective must keep reading a constrained one.
    private fun equivalentVariableMerges(
        numBoolVars: Int,
        adj: Adjacency,
        objectiveBoolVars: Set<Int>,
        work: GraphWork,
    ): EquivalenceDiscovery? {
        val componentOf = stronglyConnectedComponents(adj, work) ?: return null
        val repLitOfComponent = MutableIntIntMap()
        val merges = ArrayList<BoolMerge>()
        for (vv in 0 until numBoolVars) {
            if (!work.visit()) return null
            val pos = componentOf[Lit.make(vv, true)]
            val neg = componentOf[Lit.make(vv, false)]
            if (pos == neg) return EquivalenceDiscovery(emptyList(), infeasible = true)
            if (vv in objectiveBoolVars) continue
            if (repLitOfComponent.containsKey(pos)) {
                val targetLit = repLitOfComponent.getOrDefault(pos, 0)
                val rep = Lit.variable(targetLit)
                if (rep != vv) {
                    merges.add(BoolMerge(from = vv, into = rep, flipped = !Lit.isPositive(targetLit)))
                }
            } else {
                repLitOfComponent.put(pos, Lit.make(vv, true))
                repLitOfComponent.put(neg, Lit.make(vv, false))
            }
        }
        return EquivalenceDiscovery(merges, infeasible = false)
    }

    private fun restoreAuxiliarySeparation(factor: ReifiedPseudoBoolean, targetLit: IntArray, work: GraphWork) {
        val auxiliary = factor.auxBoolVar
        for (literal in factor.literals) {
            if (!work.visit()) return
            val bodyVariable = Lit.variable(literal)
            if (Lit.variable(targetLit[auxiliary]) == Lit.variable(targetLit[bodyVariable])) {
                targetLit[auxiliary] = Lit.make(auxiliary, true)
                targetLit[bodyVariable] = Lit.make(bodyVariable, true)
            }
        }
    }

    private fun implicationEdges(clause: Clause): Pair<Edge, Edge> {
        val p = clause.literals[0]
        val q = clause.literals[1]
        return Edge(Lit.negate(p), q) to Edge(Lit.negate(q), p)
    }

    private fun reachable(
        adj: Adjacency,
        live: MutableLongIntMap,
        source: Int,
        target: Int,
        stack: IntArrayList,
        seenEpoch: IntArray,
        epoch: Int,
        work: GraphWork,
    ): Boolean? {
        stack.clear()
        stack.add(source)
        seenEpoch[source] = epoch
        while (!stack.isEmpty()) {
            if (!work.visit()) return null
            val node = stack.last()
            stack.removeAtSwap(stack.size - 1)
            val neighbours = adj.neighbours(node)
            for (i in 0 until neighbours.size) {
                if (!work.visit()) return null
                val next = neighbours[i]
                if (seenEpoch[next] != epoch && live.getOrDefault(Edge(node, next).key, 0) > 0) {
                    if (next == target) return true
                    seenEpoch[next] = epoch
                    stack.add(next)
                }
            }
        }
        return false
    }

    // R. Tarjan, "Depth-first search and linear graph algorithms", SIAM J. Comput. 1972,
    // https://doi.org/10.1137/0201010. Iterative so a deep implication chain cannot overflow the native stack.
    private fun stronglyConnectedComponents(adj: Adjacency, work: GraphWork): IntArray? {
        if (!work.check()) return null
        val n = adj.nodeCount
        val index = IntArray(n)
        val low = IntArray(n)
        val onStack = BooleanArray(n)
        val component = IntArray(n)
        val tarjanStack = IntArrayList()
        var nextIndex = 1
        var nextComponent = 0

        // Explicit DFS: each frame tracks the node and how far its neighbour list has been walked.
        val callNode = IntArrayList()
        val callNeighbour = IntArrayList()
        for (root in 0 until n) {
            if (!work.visit()) return null
            if (index[root] != 0) continue
            callNode.add(root)
            callNeighbour.add(0)
            while (!callNode.isEmpty()) {
                if (!work.visit()) return null
                val node = callNode[callNode.size - 1]
                if (callNeighbour[callNeighbour.size - 1] == 0 && index[node] == 0) {
                    index[node] = nextIndex
                    low[node] = nextIndex
                    nextIndex++
                    tarjanStack.add(node)
                    onStack[node] = true
                }
                val neighbours = adj.neighbours(node)
                var ni = callNeighbour[callNeighbour.size - 1]
                var descended = false
                while (ni < neighbours.size) {
                    if (!work.visit()) return null
                    val next = neighbours[ni]
                    if (index[next] == 0) {
                        callNeighbour[callNeighbour.size - 1] = ni + 1
                        callNode.add(next)
                        callNeighbour.add(0)
                        descended = true
                        break
                    } else if (onStack[next]) {
                        if (index[next] < low[node]) low[node] = index[next]
                    }
                    ni++
                }
                if (descended) continue
                if (index[node] == low[node]) {
                    while (true) {
                        if (!work.visit()) return null
                        val w = tarjanStack.last()
                        tarjanStack.removeAtSwap(tarjanStack.size - 1)
                        onStack[w] = false
                        component[w] = nextComponent
                        if (w == node) break
                    }
                    nextComponent++
                }
                callNode.removeAtSwap(callNode.size - 1)
                callNeighbour.removeAtSwap(callNeighbour.size - 1)
                if (!callNode.isEmpty()) {
                    val parent = callNode[callNode.size - 1]
                    if (low[node] < low[parent]) low[parent] = low[node]
                }
            }
        }
        return if (work.check()) component else null
    }

    private class GraphWork(
        private val cancellation: ExecutionControl,
        private val workWeight: Long,
    ) {
        private val poll = PollStride()
        private val budget = cancellation.presolveBudget()
        private var stopped = false

        fun check(): Boolean {
            if (!stopped && cancellation()) stopped = true
            return !stopped
        }

        fun visit(): Boolean {
            if (stopped) return false
            cancellation.charge(workWeight)
            return if (budget?.remaining() == 0L || poll.due()) check() else true
        }
    }

    private data class Edge(val first: Int, val second: Int) {
        val key: Long get() = (first.toLong() shl Int.SIZE_BITS) or (second.toLong() and 0xFFFF_FFFFL)
    }

    internal class Adjacency(val nodeCount: Int) {
        private val out = arrayOfNulls<IntArrayList>(nodeCount)
        private val empty = IntArrayList()

        fun addEdge(from: Int, to: Int) {
            if (from == to) return
            (out[from] ?: IntArrayList().also { out[from] = it }).add(to)
        }

        fun neighbours(node: Int): IntArrayList = out[node] ?: empty
    }
}

internal class BoolMerge(val from: Int, val into: Int, val flipped: Boolean = false)

// A representative is never itself merged away, so the merges rebuild in the order they were found.
internal fun List<BoolMerge>.asRebuilds(): SourceRebuilds =
    SourceRebuilds(map { RebuildStep.CopyLiteral(it.from, Lit.make(it.into, !it.flipped)) })
