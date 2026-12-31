package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.OWN_ORIGIN
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.klause.util.LocalCoordinates
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

// Recovers 2..6-literal XOR equations (including 2-literal conjunction-camouflaged XORs) from clauses at a safe root,
// eliminates each connected component over GF(2) to derive root contradictions, units, and binary clauses, and attaches
// surviving pure-variable coupled components directly to the live PropagationSession as GaussianXor propagators.
internal class ParityInprocessingPass(
    private val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) : InprocessingPass {
    override val preservesVariables: Boolean get() = true
    override val spending = InprocessingSpending(InprocessingKind.Parity, tuning)

    private var initialAttempted = false
    private var completedOnce = false
    private var lastScannedPins = -1

    override fun needsInitialRoot(session: PropagationSession): Boolean =
        !initialAttempted && session.canSimplifyRoot &&
            session.problem.numBoolVars >= 2 && session.problem.numFactors >= 2

    override fun reset() {
        initialAttempted = false
        completedOnce = false
        lastScannedPins = -1
    }

    override fun run(
        session: PropagationSession,
        params: BacktrackParams,
        stats: SearchStatsSink?,
        containingWork: Long,
    ) {
        if (!session.canSimplifyRoot || session.problem.numBoolVars < 2 || session.problem.numFactors < 2) {
            initialAttempted = true
            return
        }
        val currentPins = session.explanationState.boolPinOrder.size
        if (completedOnce && currentPins == lastScannedPins) return
        initialAttempted = true
        spending.run(session, params, stats, containingWork = containingWork) { budget ->
            runParity(session, params, budget)
        }
    }

    private fun runParity(session: PropagationSession, params: BacktrackParams, budget: InprocessingBudget) {
        val scratchLimit = minOf(params.learnedMemoryScratchBytes, tuning.parityMaxBytes)
        val maxSlots = (scratchLimit / PARITY_CUBE_SLOT_BYTES).coerceIn(0L, Int.MAX_VALUE.toLong()).toInt()
            .takeHighestOneBit()
        if (maxSlots < PARITY_INITIAL_TABLE_CAPACITY) return

        val allowWide = session.problem.numIntVars == 0 ||
            params.inprocessingRootWork != Long.MAX_VALUE ||
            completedOnce
        val table = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, maxSlots)
        val wideIndices = if (allowWide) IntArrayList() else null
        if (!collectClauses(session, table, wideIndices, budget)) return
        val vars = IntArrayList()
        val offsets = IntArrayList().apply { add(0) }
        val rhs = IntArrayList()
        val gateLit1 = IntArrayList()
        val gateLit2 = IntArrayList()
        if (!table.extractInto(vars, offsets, rhs, budget)) return
        if (wideIndices != null && wideIndices.size >= 2 &&
            !collectWideRows(session, wideIndices, vars, offsets, rhs, gateLit1, gateLit2, budget)
        ) {
            return
        }
        val rows = ParityRows(
            vars.toIntArray(), offsets.toIntArray(), rhs.toIntArray(),
            session.problem.numBoolVars, gateLit1.toIntArray(), gateLit2.toIntArray(),
        )
        if (rows.count > 0 && !eliminate(session, rows, scratchLimit, budget)) return
        completedOnce = true
        lastScannedPins = session.explanationState.boolPinOrder.size
    }

    // False when the root is refuted or the budget runs out.
    private fun eliminate(
        session: PropagationSession,
        rows: ParityRows,
        scratchLimit: Long,
        budget: InprocessingBudget,
    ): Boolean {
        budget.note("Rows", rows.count.toLong())
        val derivedPins = IntArrayList()
        val derivedBinaries = IntArrayList()
        val attached = ArrayList<GaussianXor>()
        var attachedBytes = 0L
        val components = partitionComponents(rows, budget) ?: return false
        for (component in components) {
            if (budget.stopped()) return false
            if (component.rowIndices.size < 2) continue
            val outcome = eliminateComponent(
                rows, component, scratchLimit, scratchLimit - attachedBytes, budget, derivedPins, derivedBinaries,
            ) ?: return false
            if (outcome.unsat) {
                budget.note("RootUnsat")
                session.markRootUnsat()
                return false
            }
            outcome.gaussian?.let { gaussian ->
                attached.add(gaussian)
                attachedBytes += outcome.attachedBytes
            }
        }

        if (!applyDerived(session, derivedPins, derivedBinaries, budget)) return false
        if (attached.isNotEmpty() && !budget.stopped() && session.canSimplifyRoot) {
            val attachWork = attached.size * 16
            if (attachWork.toLong() > budget.remaining || !budget.visit(attachWork)) return false
            session.attachRootParities(attached)
            budget.note("AttachedSystems", attached.size.toLong())
            if (session.isUnsatAtRoot || session.fixpointCancelled) return false
        }
        return true
    }

    // Newest first, over at most the scan limit of binaries. False when the budget or action stops the scan.
    private inline fun forEachLearnedBinary(
        session: PropagationSession,
        budget: InprocessingBudget,
        action: (IntArray) -> Boolean,
    ): Boolean {
        var unscanned = tuning.parityMaxLearnedBinaryScan
        for (index in session.learnedClauseCount - 1 downTo 0) {
            if (unscanned <= 0) break
            if (!budget.visit(2)) return false
            if (!session.isLearnedClause(index) || session.learnedClauseLiteralCount(index) != 2) continue
            unscanned--
            if (!action(session.learnedClauseLiterals(index))) return false
        }
        return true
    }

    private fun applyDerived(
        session: PropagationSession,
        derivedPins: IntArrayList,
        derivedBinaries: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        fun addUnit(lit: Int): Boolean {
            if (budget.stopped() || !session.canSimplifyRoot) return false
            val existing = session.boolValue(Lit.variable(lit))
            if (existing != null) {
                if (existing != Lit.isPositive(lit)) {
                    budget.note("RootUnsat")
                    session.markRootUnsat()
                    return false
                }
                return true
            }
            if (!budget.visit(4)) return false
            session.addRootDerivedClause(Clause(intArrayOf(lit)), 1, OWN_ORIGIN, sourceReplacement = true)
            budget.note("Pins")
            return !session.isUnsatAtRoot && !session.fixpointCancelled
        }
        for (i in 0 until derivedPins.size) if (!addUnit(derivedPins[i])) return false
        var bi = 0
        while (bi < derivedBinaries.size) {
            if (budget.stopped() || !session.canSimplifyRoot) return false
            val a = derivedBinaries[bi++]
            val b = derivedBinaries[bi++]
            val va = session.boolValue(Lit.variable(a))
            val vb = session.boolValue(Lit.variable(b))
            if ((va != null && va == Lit.isPositive(a)) || (vb != null && vb == Lit.isPositive(b))) continue
            if (va != null && vb != null) {
                budget.note("RootUnsat")
                session.markRootUnsat()
                return false
            }
            if (va != null) {
                if (!addUnit(b)) return false
                continue
            }
            if (vb != null) {
                if (!addUnit(a)) return false
                continue
            }
            if (!budget.visit(8)) return false
            session.addRootDerivedClause(
                Clause(intArrayOf(a, b)), 2, OWN_ORIGIN, sourceReplacement = true, ownedLiterals = true,
            )
            budget.note("Binaries")
            if (session.isUnsatAtRoot || session.fixpointCancelled) return false
        }
        return true
    }

    private fun collectClauses(
        session: PropagationSession,
        table: ParityCubeTable,
        wideIndices: IntArrayList?,
        budget: InprocessingBudget,
    ): Boolean {
        val factors = session.problem.factors
        val active = IntArray(if (wideIndices != null) PARITY_MAX_WIDE_WIDTH else 3)
        for (index in factors.indices) {
            if (!budget.visit(2)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological || session.rootSourceClauseSize(index) == 0) continue
            val width = extractActiveClause(session, factor.literals, active, budget)
            if (width < 0) return false
            if (width in 2..3) {
                if (!recordCube(active, width, table, budget)) return false
            } else if (width >= 4) {
                wideIndices?.add(index)
            }
        }
        return forEachLearnedBinary(session, budget) { literals ->
            val width = extractActiveClause(session, literals, active, budget)
            width >= 0 && (width !in 2..3 || recordCube(active, width, table, budget))
        }
    }

    private fun extractActiveClause(
        session: PropagationSession,
        literals: IntArray,
        active: IntArray,
        budget: InprocessingBudget,
    ): Int {
        var width = 0
        var scanned = 0
        for (lit in literals) {
            scanned++
            if ((scanned and 63) == 0 && !budget.visit(64)) return -1
            val v = Lit.variable(lit)
            if (v >= session.problem.numBoolVars) return if (budget.visitRemainder(scanned)) 0 else -1
            val value = session.boolValue(v)
            if (value != null) {
                if (Lit.evaluate(lit, value)) return if (budget.visitRemainder(scanned)) 0 else -1
                continue
            }
            if (width == active.size) return if (budget.visitRemainder(scanned)) 0 else -1
            var slot = width++
            while (slot > 0 && Lit.variable(active[slot - 1]) > v) {
                active[slot] = active[slot - 1]
                slot--
            }
            active[slot] = lit
        }
        if (!budget.visitRemainder(scanned)) return -1
        if (width < 2) return 0
        for (i in 1 until width) if (Lit.variable(active[i]) == Lit.variable(active[i - 1])) return 0
        return width
    }

    private fun recordCube(active: IntArray, width: Int, table: ParityCubeTable, budget: InprocessingBudget): Boolean {
        var forbidden = 0
        for (i in 0 until width) if (!Lit.isPositive(active[i])) forbidden = forbidden or (1 shl i)
        val third = if (width == 3) Lit.variable(active[2]) else PARITY_BINARY_SENTINEL
        return table.record(Lit.variable(active[0]), Lit.variable(active[1]), third, forbidden, budget)
    }

    // Recovers plain 4..6-XORs and 2-literal conjunction-camouflaged XORs by identifying mutual wide-clause gate pairs
    // and verifying candidate supports (<= 6 variables) against the exact 64-bit truth table of clauses inside them.
    private fun collectWideRows(
        session: PropagationSession,
        wideIndices: IntArrayList,
        vars: IntArrayList,
        offsets: IntArrayList,
        rhs: IntArrayList,
        gateLit1: IntArrayList,
        gateLit2: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        val varToLocal = MutableIntIntMap()
        val localToVar = IntArrayList()
        val litWideCount = IntArrayList()
        val pairCounts = MutableLongIntMap()
        val active = IntArray(PARITY_MAX_WIDE_WIDTH)
        val localBuf = IntArray(PARITY_MAX_WIDE_WIDTH)
        val factors = session.problem.factors
        for (wi in 0 until wideIndices.size) {
            if (!budget.visit(1)) return false
            val w = extractActiveClause(session, (factors[wideIndices[wi]] as Clause).literals, active, budget)
            if (w < 0) return false
            if (w < 4) continue
            for (i in 0 until w) {
                val lit = active[i]
                val v = Lit.variable(lit)
                val lv = varToLocal.getOrDefault(v, -1).let { existing ->
                    if (existing >= 0) {
                        existing
                    } else {
                        localToVar.size.also {
                            localToVar.add(v)
                            varToLocal.put(v, it)
                            litWideCount.add(0)
                            litWideCount.add(0)
                        }
                    }
                }
                val ll = Lit.make(lv, Lit.isPositive(lit))
                localBuf[i] = ll
                litWideCount[ll] = litWideCount[ll] + 1
            }
            for (i in 0 until w) for (j in i + 1 until w) {
                val lo = minOf(localBuf[i], localBuf[j])
                val hi = maxOf(localBuf[i], localBuf[j])
                pairCounts.addTo((lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL), 1)
            }
        }
        val wVars = localToVar.size
        if (wVars < 4) return true
        if (pairCounts.size.toLong() > budget.remaining || !budget.visit(pairCounts.size)) return false
        val bestPartner = IntArray(wVars * 2) { -1 }
        val bestCo = IntArray(wVars * 2)
        val secondCo = IntArray(wVars * 2)
        fun note(a: Int, b: Int, co: Int) {
            if (co > bestCo[a]) {
                secondCo[a] = bestCo[a]
                bestCo[a] = co
                bestPartner[a] = b
            } else if (co > secondCo[a]) {
                secondCo[a] = co
            }
        }
        pairCounts.forEach { key, co ->
            if (co < 2) return@forEach
            val a = (key ushr 32).toInt()
            val b = key.toInt()
            note(a, b, co)
            note(b, a, co)
        }
        val gateOfVar = IntArray(wVars) { -1 }
        val gateLocalLit1 = IntArrayList()
        val gateLocalLit2 = IntArrayList()
        val gateGlobalCol = IntArrayList()
        val gateByPair = MutableLongIntMap()
        val numBoolVars = session.problem.numBoolVars
        fun registerGate(g1: Int, g2: Int): Int {
            val lo = minOf(g1, g2)
            val hi = maxOf(g1, g2)
            val key = (lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL)
            val existing = gateByPair.getOrDefault(key, -1)
            if (existing >= 0) return existing
            val col = numBoolVars + gateLit1.size
            gateLit1.add(lo)
            gateLit2.add(hi)
            gateByPair.put(key, col)
            return col
        }
        val candidates = ArrayList<Int>()
        for (a in bestPartner.indices) {
            val b = bestPartner[a]
            val co = bestCo[a]
            if (b > a && bestPartner[b] == a && co >= 2 && secondCo[a] < co && secondCo[b] < co &&
                co * 2 >= litWideCount[a] && co * 2 >= litWideCount[b]
            ) {
                candidates.add(a)
            }
        }
        candidates.sortByDescending { bestCo[it] }
        for (a in candidates) {
            val b = bestPartner[a]
            val va = Lit.variable(a)
            val vb = Lit.variable(b)
            if (gateOfVar[va] >= 0 || gateOfVar[vb] >= 0) continue
            val g = gateLocalLit1.size
            val l1 = Lit.negate(a)
            val l2 = Lit.negate(b)
            gateLocalLit1.add(l1)
            gateLocalLit2.add(l2)
            gateGlobalCol.add(
                registerGate(
                    Lit.make(localToVar[va], Lit.isPositive(l1)),
                    Lit.make(localToVar[vb], Lit.isPositive(l2)),
                ),
            )
            gateOfVar[va] = g
            gateOfVar[vb] = g
        }
        var hasSym = false
        for (v in 0 until wVars) if (litWideCount[v shl 1] >= 2 && litWideCount[(v shl 1) or 1] >= 2) hasSym = true
        if (gateLocalLit1.isEmpty() && !hasSym) return true

        val subLits = IntArrayList()
        val subOffsets = IntArrayList().apply { add(0) }
        val deg = IntArray(wVars)
        fun addIfSubset(literals: IntArray): Boolean {
            val w = extractActiveClause(session, literals, active, budget)
            if (w < 0) return false
            if (w < 2) return true
            for (i in 0 until w) {
                val lv = varToLocal.getOrDefault(Lit.variable(active[i]), -1)
                if (lv < 0) return true
                localBuf[i] = Lit.make(lv, Lit.isPositive(active[i]))
            }
            for (i in 0 until w) {
                subLits.add(localBuf[i])
                deg[Lit.variable(localBuf[i])]++
            }
            subOffsets.add(subLits.size)
            return true
        }
        for (index in factors.indices) {
            if (!budget.visit(1)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological || session.rootSourceClauseSize(index) == 0) continue
            if (!addIfSubset(factor.literals)) return false
        }
        if (!forEachLearnedBinary(session, budget, ::addIfSubset)) return false
        val totalLits = subLits.size
        if (totalLits.toLong() > budget.remaining || !budget.visit(totalLits)) return false
        val occStart = IntArray(wVars + 1)
        for (v in 0 until wVars) occStart[v + 1] = occStart[v] + deg[v]
        val fill = occStart.copyOf(wVars)
        val occ = IntArray(totalLits)
        val clauseCount = subOffsets.size - 1
        for (cid in 0 until clauseCount) {
            for (i in subOffsets[cid] until subOffsets[cid + 1]) occ[fill[Lit.variable(subLits[i])]++] = cid
        }

        val totalTerms = wVars + gateLocalLit1.size
        val varPos = IntArray(wVars) { -1 }
        val clauseMark = GenerationMarks(clauseCount)
        val checked3 = LongHashSet()
        val checkedWide = HashSet<List<Int>>()
        val terms = IntArray(PARITY_MAX_WIDE_WIDTH)
        val support = IntArray(PARITY_MAX_WIDE_WIDTH)
        for (cid in 0 until clauseCount) {
            val cs = subOffsets[cid]
            val ce = subOffsets[cid + 1]
            if (ce - cs < 3 || (ce - cs == 3 && gateLocalLit1.isEmpty())) continue
            var m = 0
            for (i in cs until ce) {
                val lv = Lit.variable(subLits[i])
                val g = gateOfVar[lv]
                val term = if (g >= 0) wVars + g else lv
                var dup = false
                for (j in 0 until m) {
                    if (terms[j] == term) {
                        dup = true
                        break
                    }
                }
                if (dup) continue
                var slot = m++
                while (slot > 0 && terms[slot - 1] > term) {
                    terms[slot] = terms[slot - 1]
                    slot--
                }
                terms[slot] = term
            }
            if (m < 2) continue
            val allPlain = terms[m - 1] < wVars
            if (allPlain && m <= 3) continue
            var k = 0
            for (i in 0 until m) {
                val t = terms[i]
                if (t < wVars) {
                    if (k >= PARITY_MAX_WIDE_WIDTH) {
                        k = -1
                        break
                    }
                    support[k++] = t
                } else {
                    if (k + 2 > PARITY_MAX_WIDE_WIDTH) {
                        k = -1
                        break
                    }
                    val g = t - wVars
                    support[k++] = Lit.variable(gateLocalLit1[g])
                    support[k++] = Lit.variable(gateLocalLit2[g])
                }
            }
            if (k !in 4..PARITY_MAX_WIDE_WIDTH) continue
            if (allPlain) {
                val minDeg = if (m == 4) 2 else 1 shl (m - 2)
                var ok = true
                for (i in 0 until m) {
                    val v = terms[i]
                    if (litWideCount[v shl 1] < minDeg || litWideCount[(v shl 1) or 1] < minDeg) {
                        ok = false
                        break
                    }
                }
                if (!ok) continue
            }
            if (m <= 3 && totalTerms < (1 shl 20)) {
                val key = (terms[0].toLong() shl 42) or (terms[1].toLong() shl 21) or
                    (if (m == 3) terms[2].toLong() else 0x1F_FFFFL)
                if (!checked3.add(key)) continue
            } else if (!checkedWide.add(IntArray(m) { terms[it] }.toList())) {
                continue
            }
            var maxDegIdx = 0
            var maxDeg = -1
            for (i in 0 until k) {
                val sv = support[i]
                varPos[sv] = i
                val d = occStart[sv + 1] - occStart[sv]
                if (d > maxDeg) {
                    maxDeg = d
                    maxDegIdx = i
                }
            }
            clauseMark.clear()
            var truthMask = 0L
            for (si in 0 until k) {
                if (si == maxDegIdx) continue
                val sv = support[si]
                for (oi in occStart[sv] until occStart[sv + 1]) {
                    if (!budget.visit(1)) return false
                    val c = occ[oi]
                    if (!clauseMark.add(c)) continue
                    var cm = -1L
                    var inside = true
                    for (j in subOffsets[c] until subOffsets[c + 1]) {
                        val lit = subLits[j]
                        val pos = varPos[Lit.variable(lit)]
                        if (pos < 0) {
                            inside = false
                            break
                        }
                        val vm = PARITY_VAR_MASKS[pos]
                        cm = cm and if (Lit.isPositive(lit)) vm.inv() else vm
                    }
                    if (inside) truthMask = truthMask or cm
                }
            }
            var parityMask = 0L
            for (i in 0 until m) {
                val t = terms[i]
                parityMask = parityMask xor if (t < wVars) {
                    PARITY_VAR_MASKS[varPos[t]]
                } else {
                    val g = t - wVars
                    val l1 = gateLocalLit1[g]
                    val l2 = gateLocalLit2[g]
                    val m1 = PARITY_VAR_MASKS[varPos[Lit.variable(l1)]].let { if (Lit.isPositive(l1)) it else it.inv() }
                    val m2 = PARITY_VAR_MASKS[varPos[Lit.variable(l2)]].let { if (Lit.isPositive(l2)) it else it.inv() }
                    m1 and m2
                }
            }
            var emitted = false
            for (p in 0..1) {
                val forbidden = if (p == 0) parityMask else parityMask.inv()
                if ((truthMask and forbidden) != forbidden) continue
                for (i in 0 until m) {
                    val t = terms[i]
                    vars.add(if (t < wVars) localToVar[t] else gateGlobalCol[t - wVars])
                }
                offsets.add(vars.size)
                rhs.add(p)
                emitted = true
            }
            if (!emitted && allPlain && m == 4 && truthMask.countOneBits() >= 32) {
                val vm = LongArray(4) { PARITY_VAR_MASKS[varPos[terms[it]]] }
                outer@ for (a in 0 until 4) for (b in a + 1 until 4) {
                    var px = 0L
                    for (i in 0 until 4) if (i != a && i != b) px = px xor vm[i]
                    for (pol in 0..3) {
                        val gp = px xor ((if ((pol and 1) == 0) vm[a] else vm[a].inv()) and
                            (if ((pol and 2) == 0) vm[b] else vm[b].inv()))
                        val match0 = (truthMask and gp) == gp
                        val match1 = (truthMask and gp.inv()) == gp.inv()
                        if (!match0 && !match1) continue
                        val gCol = registerGate(
                            Lit.make(localToVar[terms[a]], (pol and 1) == 0),
                            Lit.make(localToVar[terms[b]], (pol and 2) == 0),
                        )
                        for (p in 0..1) {
                            if ((p == 0 && !match0) || (p == 1 && !match1)) continue
                            for (i in 0 until 4) if (i != a && i != b) vars.add(localToVar[terms[i]])
                            vars.add(gCol)
                            offsets.add(vars.size)
                            rhs.add(p)
                        }
                        break@outer
                    }
                }
            }
            for (i in 0 until k) varPos[support[i]] = -1
        }
        return true
    }

    // The scan charges full blocks of 64 literals as it goes, and the rest of the last block when it ends.
    private fun InprocessingBudget.visitRemainder(scanned: Int): Boolean {
        val rem = scanned and 63
        return rem == 0 || visit(rem)
    }

    private fun partitionComponents(rows: ParityRows, budget: InprocessingBudget): List<ParityComponent>? {
        val locals = LocalCoordinates()
        val activeVars = locals.coordinates
        val rowLocals = IntArray(rows.vars.size)
        for (r in 0 until rows.count) {
            val start = rows.offsets[r]
            val end = rows.offsets[r + 1]
            if (!budget.visit(end - start + 1)) return null
            for (i in start until end) rowLocals[i] = locals.local(rows.vars[i])
        }
        val n = activeVars.size
        val sets = IntDisjointSet(n)
        for (r in 0 until rows.count) {
            val start = rows.offsets[r]
            val end = rows.offsets[r + 1]
            if (!budget.visit(end - start)) return null
            val first = rowLocals[start]
            for (i in start + 1 until end) sets.union(first, rowLocals[i])
        }
        val rootToComp = MutableIntIntMap()
        val compRows = ArrayList<IntArrayList>()
        val compVars = ArrayList<IntArrayList>()
        for (v in 0 until n) {
            if (!budget.visit(1)) return null
            val root = sets.find(v)
            var idx = rootToComp.getOrDefault(root, -1)
            if (idx < 0) {
                idx = compRows.size
                rootToComp.put(root, idx)
                compRows.add(IntArrayList())
                compVars.add(IntArrayList())
            }
            compVars[idx].add(activeVars[v])
        }
        for (r in 0 until rows.count) {
            if (!budget.visit(1)) return null
            val idx = rootToComp.getOrDefault(sets.find(rowLocals[rows.offsets[r]]), -1)
            compRows[idx].add(r)
        }
        return compRows.indices.map { i ->
            ParityComponent(compVars[i].toIntArray().also { it.sort() }, compRows[i].toIntArray())
        }
    }

    @Suppress("LongParameterList")
    private fun eliminateComponent(
        rows: ParityRows,
        component: ParityComponent,
        scratchLimit: Long,
        remainingAttachBytes: Long,
        budget: InprocessingBudget,
        derivedPins: IntArrayList,
        derivedBinaries: IntArrayList,
    ): ComponentOutcome? {
        val vars = component.variables
        val cols = vars.size
        // `vars` is sorted ascending, so plain vars (< numBoolVars) precede virtual gates and gates pivot out first.
        val plainCount = vars.indexOfFirst { it >= rows.numBoolVars }.let { if (it < 0) cols else it }
        val rowIndices = component.rowIndices
        val rowCount = rowIndices.size
        val words = (cols + 63) ushr 6
        val rowWords = (rowCount + 63) ushr 6
        val matrixBytes = rowCount.toLong() * words * Long.SIZE_BYTES +
            cols.toLong() * rowWords * Long.SIZE_BYTES +
            rowCount.toLong() * Int.SIZE_BYTES * 2L +
            cols.toLong() * Int.SIZE_BYTES * 2L
        if (matrixBytes > scratchLimit) return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        val setupWork = minOf(Int.MAX_VALUE.toLong(), rowCount.toLong() * words + cols.toLong() * rowWords).toInt()
        if (setupWork.toLong() > budget.remaining || !budget.visit(setupWork)) return null

        val colOfVar = MutableIntIntMap(cols * 2)
        for (i in vars.indices) colOfVar.put(vars[i], i)

        val masks = Array(rowCount) { LongArray(words) }
        val colRows = Array(cols) { LongArray(rowWords) }
        val rhs = IntArray(rowCount)
        val pivotColumns = IntArray(rowCount)
        for (r in 0 until rowCount) {
            val src = rowIndices[r]
            val start = rows.offsets[src]
            val end = rows.offsets[src + 1]
            if (!budget.visit(end - start + 1)) return null
            rhs[r] = rows.rhs[src]
            for (i in start until end) {
                setMatrixBit(masks, colRows, r, colOfVar.getOrDefault(rows.vars[i], -1))
            }
        }

        var rank = 0
        for (col in cols - 1 downTo 0) {
            if (!budget.visit(1)) return null
            val sel = selectPivotRow(colRows[col], rank, rowWords, budget) ?: return null
            if (sel < 0) continue
            if (sel != rank && !swapMatrixRows(masks, colRows, rhs, rank, sel, words, budget)) return null
            pivotColumns[rank] = col
            if (!eliminateBelow(masks, colRows, rhs, rank, col, rowWords, budget)) return null
            rank++
            if (rank == rowCount) break
        }

        for (r in rank until rowCount) {
            if (!budget.visit(1)) return null
            if (rhs[r] != 0) return ComponentOutcome(unsat = true, gaussian = null, attachedBytes = 0L)
        }
        if (rank == 0) return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)

        val coordinates = IntArray(cols) { -1 }
        for (r in 0 until rank) coordinates[pivotColumns[r]] = r
        var plainFreeCount = 0
        for (col in 0 until plainCount) if (coordinates[col] < 0) coordinates[col] = -(++plainFreeCount)
        var freeCount = plainFreeCount
        for (col in plainCount until cols) if (coordinates[col] < 0) coordinates[col] = -(++freeCount)
        val freeWords = (freeCount + 63) ushr 6
        val depBytes = rank.toLong() * freeWords * Long.SIZE_BYTES
        if (matrixBytes + depBytes > scratchLimit) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }
        val depWork = minOf(Int.MAX_VALUE.toLong(), rank.toLong() * (freeWords + 1L)).toInt()
        if (depWork.toLong() > budget.remaining || !budget.visit(depWork)) return null

        val dependencies = Array(rank) { LongArray(freeWords) }
        val pinnedCol = BooleanArray(cols)
        var pinnedPlainCount = 0
        var unpinnedPlainRank = 0
        for (r in rank - 1 downTo 0) {
            if (!budget.visit(2)) return null
            val pivotCol = pivotColumns[r]
            if (!expandDependencies(masks[r], r, pivotCol, coordinates, dependencies, rhs, budget)) return null
            var forced = true
            for (w in 0 until freeWords) {
                if (dependencies[r][w] != 0L) {
                    forced = false
                    break
                }
            }
            if (forced) {
                pinnedCol[pivotCol] = true
                if (pivotCol < plainCount) {
                    pinnedPlainCount++
                    derivedPins.add(Lit.make(vars[pivotCol], rhs[r] != 0))
                } else {
                    val gateIdx = vars[pivotCol] - rows.numBoolVars
                    val l1 = rows.gateLit1[gateIdx]
                    val l2 = rows.gateLit2[gateIdx]
                    if (rhs[r] != 0) {
                        derivedPins.add(l1)
                        derivedPins.add(l2)
                    } else {
                        derivedBinaries.add(Lit.negate(l1))
                        derivedBinaries.add(Lit.negate(l2))
                    }
                }
            } else if (pivotCol < plainCount) {
                unpinnedPlainRank++
            }
        }

        if (plainFreeCount == 0 || unpinnedPlainRank < 1 || unpinnedPlainRank + plainFreeCount < 3) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }

        val seedVarCount = plainCount - pinnedPlainCount
        val plainFreeWords = (plainFreeCount + 63) ushr 6
        val purePlain = plainCount == cols
        val eqLits = if (purePlain) {
            rowIndices.sumOf { (rows.offsets[it + 1] - rows.offsets[it]).toLong() }
        } else {
            (0 until plainCount).sumOf { col ->
                val coord = coordinates[col]
                if (pinnedCol[col] || coord < 0) 0L
                else 1L + (0 until plainFreeWords).sumOf { dependencies[coord][it].countOneBits().toLong() }
            }
        }
        val equationBytes = eqLits * 2L * Int.SIZE_BYTES
        val estimatedBytes = AffineXorSeed.modeledBytes(seedVarCount, unpinnedPlainRank, plainFreeCount) + equationBytes
        if (estimatedBytes > remainingAttachBytes ||
            AffineXorSeed.initializationWork(seedVarCount, plainFreeCount) > Int.MAX_VALUE
        ) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }

        val seedVars = IntArray(seedVarCount)
        val seedCoords = IntArray(seedVarCount)
        val seedRhs = IntArray(unpinnedPlainRank)
        val seedDeps = Array(unpinnedPlainRank) { LongArray(plainFreeWords) }
        val freePlainVars = IntArray(plainFreeCount)
        var nextRow = 0
        var nextVar = 0
        for (col in 0 until plainCount) {
            if (pinnedCol[col]) continue
            seedVars[nextVar] = vars[col]
            val coord = coordinates[col]
            if (coord >= 0) {
                seedCoords[nextVar] = nextRow
                seedRhs[nextRow] = rhs[coord]
                dependencies[coord].copyInto(seedDeps[nextRow], endIndex = plainFreeWords)
                nextRow++
            } else {
                seedCoords[nextVar] = coord
                freePlainVars[-coord - 1] = vars[col]
            }
            nextVar++
        }

        val equations = ArrayList<Xor>(if (purePlain) rowCount else unpinnedPlainRank)
        if (purePlain) {
            for (src in rowIndices) {
                val start = rows.offsets[src]
                val end = rows.offsets[src + 1]
                if (!budget.visit(end - start + 1)) return null
                equations.add(Xor(IntArray(end - start) { Lit.make(rows.vars[start + it], true) }, rows.rhs[src]))
            }
        } else {
            for (i in seedVars.indices) {
                val r = seedCoords[i]
                if (r < 0) continue
                val dep = seedDeps[r]
                val lits = IntArrayList().apply { add(Lit.make(seedVars[i], true)) }
                for (w in dep.indices) {
                    var bits = dep[w]
                    while (bits != 0L) {
                        lits.add(Lit.make(freePlainVars[(w shl 6) + bits.countTrailingZeroBits()], true))
                        bits = bits and (bits - 1L)
                    }
                }
                if (!budget.visit(lits.size + 1)) return null
                equations.add(Xor(lits.toIntArray(), seedRhs[r]))
            }
        }
        val seed = AffineXorSeed(seedVars, seedCoords, seedRhs, seedDeps, plainFreeCount)
        return ComponentOutcome(
            unsat = false,
            gaussian = GaussianXor(equations, seed),
            attachedBytes = seed.modeledBytes() + equationBytes,
        )
    }

    private fun setMatrixBit(masks: Array<LongArray>, colRows: Array<LongArray>, row: Int, col: Int) {
        masks[row][col ushr 6] = masks[row][col ushr 6] or (1L shl (col and 63))
        colRows[col][row ushr 6] = colRows[col][row ushr 6] or (1L shl (row and 63))
    }

    private fun selectPivotRow(
        candidates: LongArray,
        first: Int,
        rowWords: Int,
        budget: InprocessingBudget,
    ): Int? {
        val firstWord = first ushr 6
        for (w in firstWord until rowWords) {
            if (!budget.visit(1)) return null
            val bits = if (w == firstWord) candidates[w] and (-1L shl (first and 63)) else candidates[w]
            if (bits != 0L) return (w shl 6) + bits.countTrailingZeroBits()
        }
        return -1
    }

    private fun swapMatrixRows(
        masks: Array<LongArray>,
        colRows: Array<LongArray>,
        rhs: IntArray,
        first: Int,
        second: Int,
        words: Int,
        budget: InprocessingBudget,
    ): Boolean {
        val firstWord = first ushr 6
        val firstBit = 1L shl (first and 63)
        val secondWord = second ushr 6
        val secondBit = 1L shl (second and 63)
        for (w in 0 until words) {
            if (!budget.visit(1)) return false
            var diff = masks[first][w] xor masks[second][w]
            while (diff != 0L) {
                if (!budget.visit(2)) return false
                val col = (w shl 6) + diff.countTrailingZeroBits()
                diff = diff and (diff - 1L)
                val rows = colRows[col]
                rows[firstWord] = rows[firstWord] xor firstBit
                rows[secondWord] = rows[secondWord] xor secondBit
            }
        }
        val tmpMask = masks[first]
        masks[first] = masks[second]
        masks[second] = tmpMask
        val tmpRhs = rhs[first]
        rhs[first] = rhs[second]
        rhs[second] = tmpRhs
        return true
    }

    private fun eliminateBelow(
        masks: Array<LongArray>,
        colRows: Array<LongArray>,
        rhs: IntArray,
        pivot: Int,
        col: Int,
        rowWords: Int,
        budget: InprocessingBudget,
    ): Boolean {
        val first = pivot + 1
        val firstWord = first ushr 6
        val maxWord = col ushr 6
        for (w in firstWord until rowWords) {
            if (!budget.visit(1)) return false
            var bits = colRows[col][w]
            if (w == firstWord) bits = bits and (-1L shl (first and 63))
            while (bits != 0L) {
                val row = (w shl 6) + bits.countTrailingZeroBits()
                bits = bits and (bits - 1L)
                val rowWord = row ushr 6
                val rowBit = 1L shl (row and 63)
                for (mw in 0..maxWord) {
                    if (!budget.visit(2)) return false
                    val changed = masks[pivot][mw]
                    if (changed == 0L) continue
                    masks[row][mw] = masks[row][mw] xor changed
                    var toggled = changed
                    while (toggled != 0L) {
                        if (!budget.visit(1)) return false
                        val c = (mw shl 6) + toggled.countTrailingZeroBits()
                        toggled = toggled and (toggled - 1L)
                        colRows[c][rowWord] = colRows[c][rowWord] xor rowBit
                    }
                }
                rhs[row] = rhs[row] xor rhs[pivot]
            }
        }
        return true
    }

    private fun expandDependencies(
        rowMask: LongArray,
        row: Int,
        pivotCol: Int,
        coordinates: IntArray,
        dependencies: Array<LongArray>,
        rhs: IntArray,
        budget: InprocessingBudget,
    ): Boolean {
        val maxWord = pivotCol ushr 6
        val pivotBit = 1L shl (pivotCol and 63)
        val dst = dependencies[row]
        for (w in 0..maxWord) {
            if (!budget.visit(1)) return false
            var bits = rowMask[w]
            if (w == maxWord) bits = bits and pivotBit.inv()
            while (bits != 0L) {
                if (!budget.visit(2)) return false
                val col = (w shl 6) + bits.countTrailingZeroBits()
                bits = bits and (bits - 1L)
                val coord = coordinates[col]
                if (coord < 0) {
                    val free = -coord - 1
                    dst[free ushr 6] = dst[free ushr 6] xor (1L shl (free and 63))
                } else {
                    val src = dependencies[coord]
                    for (i in dst.indices) {
                        if (!budget.visit(1)) return false
                        dst[i] = dst[i] xor src[i]
                    }
                    rhs[row] = rhs[row] xor rhs[coord]
                }
            }
        }
        return true
    }

    private class ParityComponent(val variables: IntArray, val rowIndices: IntArray)

    private class ComponentOutcome(
        val unsat: Boolean,
        val gaussian: GaussianXor?,
        val attachedBytes: Long,
    )
}
