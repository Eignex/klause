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

// Recovers 2- and 3-literal XOR equations (plain and 2-literal conjunction-camouflaged) from clauses at a safe root,
// eliminates each component over GF(2) to derive root contradictions, units, and binary clauses, and attaches
// surviving pure-variable coupled components directly to the live PropagationSession as GaussianXor propagators.
internal class ParityInprocessingPass(
    private val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) : InprocessingPass {
    override val preservesVariables: Boolean get() = true
    override val spending = InprocessingSpending(InprocessingKind.Parity, tuning)

    private var initialAttempted = false
    private var wideAttempted = false
    private var completedOnce = false
    private var lastScannedPins = -1

    override fun needsInitialRoot(session: PropagationSession): Boolean =
        !initialAttempted && session.canSimplifyRoot &&
            session.problem.numBoolVars >= 2 && session.problem.numFactors >= 2

    override fun reset() {
        initialAttempted = false
        wideAttempted = false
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

        val allowWide = session.problem.numIntVars == 0 && !wideAttempted
        if (allowWide) wideAttempted = true
        val table = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, maxSlots)
        val wideLits = if (allowWide) IntArrayList() else null
        val wideOffsets = if (allowWide) IntArrayList().apply { add(0) } else null
        if (!collectClauses(session, table, wideLits, wideOffsets, budget)) return
        val vars = IntArrayList()
        val offsets = IntArrayList().apply { add(0) }
        val rhs = IntArrayList()
        val gateLit1 = IntArrayList()
        val gateLit2 = IntArrayList()
        if (!table.extractInto(vars, offsets, rhs, budget)) return
        if (wideLits != null && wideOffsets != null && wideOffsets.size >= 3 &&
            !collectGateRows(session, wideLits, wideOffsets, vars, offsets, rhs, gateLit1, gateLit2, budget)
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
            if (va != null || vb != null) {
                if (!addUnit(if (va != null) b else a)) return false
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
        wideLits: IntArrayList?,
        wideOffsets: IntArrayList?,
        budget: InprocessingBudget,
    ): Boolean {
        val factors = session.problem.factors
        val active = IntArray(if (wideLits != null) PARITY_MAX_WIDE_WIDTH else 3)
        fun recordCube(width: Int): Boolean {
            var forbidden = 0
            for (i in 0 until width) if (!Lit.isPositive(active[i])) forbidden = forbidden or (1 shl i)
            val third = if (width == 3) Lit.variable(active[2]) else PARITY_BINARY_SENTINEL
            return table.record(Lit.variable(active[0]), Lit.variable(active[1]), third, forbidden, budget)
        }
        for (index in factors.indices) {
            if (!budget.visit(2)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological || session.rootSourceClauseSize(index) == 0) continue
            val width = extractActiveClause(session, factor.literals, active, budget)
            if (width < 0) return false
            if (width in 2..3 && !recordCube(width)) return false
            if (width >= 4 && wideLits != null && wideOffsets != null) {
                for (i in 0 until width) wideLits.add(active[i])
                wideOffsets.add(wideLits.size)
            }
        }
        return forEachLearnedBinary(session, budget) { literals ->
            val width = extractActiveClause(session, literals, active, budget)
            width >= 0 && (width !in 2..3 || recordCube(width))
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

    // Recovers 2-literal conjunction-camouflaged XORs (<= 6 variables) by pairing literals that uniquely
    // co-occur most in wide clauses and verifying each candidate support against an exact 64-bit truth table.
    @Suppress("LongParameterList")
    private fun collectGateRows(
        session: PropagationSession,
        lits: IntArrayList,
        offsets: IntArrayList,
        vars: IntArrayList,
        rowOffsets: IntArrayList,
        rhs: IntArrayList,
        gateLit1: IntArrayList,
        gateLit2: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        val varToLocal = MutableIntIntMap()
        val localToVar = IntArrayList()
        val pairs = MutableLongIntMap()
        for (c in 0 until offsets.size - 1) {
            val s = offsets[c]
            val e = offsets[c + 1]
            if (!budget.visit(e - s)) return false
            for (i in s until e) {
                val v = Lit.variable(lits[i])
                var lv = varToLocal.getOrDefault(v, -1)
                if (lv < 0) {
                    lv = localToVar.size
                    localToVar.add(v)
                    varToLocal.put(v, lv)
                }
                lits[i] = Lit.make(lv, Lit.isPositive(lits[i]))
            }
            for (i in s until e) {
                for (j in i + 1 until e) {
                    val lo = minOf(lits[i], lits[j])
                    val hi = maxOf(lits[i], lits[j])
                    pairs.addTo((lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL), 1)
                }
            }
        }
        val wVars = localToVar.size
        if (wVars < 4 || pairs.size.toLong() > budget.remaining || !budget.visit(pairs.size)) return wVars < 4
        val best = IntArray(wVars * 2) { -1 }
        val top1 = IntArray(wVars * 2)
        val top2 = IntArray(wVars * 2)
        fun note(a: Int, b: Int, co: Int) {
            if (co > top1[a]) {
                top2[a] = top1[a]
                top1[a] = co
                best[a] = b
            } else if (co > top2[a]) {
                top2[a] = co
            }
        }
        pairs.forEach { key, co ->
            // Every camouflaged 3-XOR emits (~l1 | ~l2) in at least two wide clauses.
            if (co >= 2) {
                val a = (key ushr 32).toInt()
                val b = key.toInt()
                note(a, b, co)
                note(b, a, co)
            }
        }
        val candidates = ArrayList<Int>()
        for (a in best.indices) {
            val b = best[a]
            val co = top1[a]
            if (b > a && best[b] == a && top2[a] < co && top2[b] < co) candidates.add(a)
        }
        candidates.sortByDescending { top1[it] }
        val gateOfVar = IntArray(wVars) { -1 }
        val gateLocal1 = IntArrayList()
        val gateLocal2 = IntArrayList()
        for (a in candidates) {
            val b = best[a]
            val va = Lit.variable(a)
            val vb = Lit.variable(b)
            if (gateOfVar[va] < 0 && gateOfVar[vb] < 0) {
                gateOfVar[va] = gateLit1.size
                gateOfVar[vb] = gateLit1.size
                gateLocal1.add(Lit.negate(a))
                gateLocal2.add(Lit.negate(b))
                gateLit1.add(Lit.make(localToVar[va], !Lit.isPositive(a)))
                gateLit2.add(Lit.make(localToVar[vb], !Lit.isPositive(b)))
            }
        }
        if (gateLit1.isEmpty()) return true
        val active = IntArray(3)
        val localBuf = IntArray(3)
        fun addShort(clauseLits: IntArray): Boolean {
            val w = extractActiveClause(session, clauseLits, active, budget)
            if (w < 0) return false
            if (w < 2) return true
            for (i in 0 until w) {
                val lv = varToLocal.getOrDefault(Lit.variable(active[i]), -1)
                if (lv < 0) return true
                localBuf[i] = Lit.make(lv, Lit.isPositive(active[i]))
            }
            for (i in 0 until w) lits.add(localBuf[i])
            offsets.add(lits.size)
            return true
        }
        val factors = session.problem.factors
        for (index in factors.indices) {
            if (!budget.visit(1)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological || session.rootSourceClauseSize(index) == 0) continue
            if (!addShort(factor.literals)) return false
        }
        if (!forEachLearnedBinary(session, budget, ::addShort)) return false
        val occ = Array(wVars) { IntArrayList() }
        val clauseCount = offsets.size - 1
        if (lits.size.toLong() > budget.remaining || !budget.visit(lits.size)) return false
        for (cid in 0 until clauseCount) {
            for (i in offsets[cid] until offsets[cid + 1]) occ[Lit.variable(lits[i])].add(cid)
        }
        val totalTerms = wVars + gateLit1.size
        val varPos = IntArray(wVars) { -1 }
        val clauseMark = GenerationMarks(clauseCount)
        val checked = LongHashSet()
        val terms = IntArray(3)
        val support = IntArray(PARITY_MAX_WIDE_WIDTH)
        val numBoolVars = session.problem.numBoolVars
        fun litMask(localLit: Int): Long =
            PARITY_VAR_MASKS[varPos[Lit.variable(localLit)]].let { if (Lit.isPositive(localLit)) it else it.inv() }
        for (cid in 0 until clauseCount) {
            val cs = offsets[cid]
            val ce = offsets[cid + 1]
            if (ce - cs < 3 || totalTerms >= (1 shl 20)) continue
            var m = 0
            var k = 0
            for (i in cs until ce) {
                val lv = Lit.variable(lits[i])
                val g = gateOfVar[lv]
                val term = if (g >= 0) wVars + g else lv
                if ((0 until m).any { terms[it] == term }) continue
                if (m == 3 || k + (if (g >= 0) 2 else 1) > PARITY_MAX_WIDE_WIDTH) {
                    m = 0
                    break
                }
                terms[m++] = term
                if (g < 0) {
                    support[k++] = lv
                } else {
                    support[k++] = Lit.variable(gateLocal1[g])
                    support[k++] = Lit.variable(gateLocal2[g])
                }
            }
            if (m < 2 || k < 4) continue
            terms.sort(0, m)
            val key = (terms[0].toLong() shl 42) or (terms[1].toLong() shl 21) or
                (if (m == 3) terms[2].toLong() else 0x1F_FFFFL)
            if (!checked.add(key)) continue
            for (i in 0 until k) varPos[support[i]] = i
            clauseMark.clear()
            var truthMask = 0L
            for (si in 0 until k) {
                val list = occ[support[si]]
                for (oi in 0 until list.size) {
                    if (!budget.visit(1)) return false
                    val c = list[oi]
                    if (!clauseMark.add(c)) continue
                    var cm = -1L
                    var inside = true
                    for (j in offsets[c] until offsets[c + 1]) {
                        val pos = varPos[Lit.variable(lits[j])]
                        if (pos < 0) {
                            inside = false
                            break
                        }
                        val vm = PARITY_VAR_MASKS[pos]
                        cm = cm and if (Lit.isPositive(lits[j])) vm.inv() else vm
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
                    litMask(gateLocal1[t - wVars]) and litMask(gateLocal2[t - wVars])
                }
            }
            for (p in 0..1) {
                val forbidden = if (p == 0) parityMask else parityMask.inv()
                if ((truthMask and forbidden) != forbidden) continue
                for (i in 0 until m) {
                    val t = terms[i]
                    vars.add(if (t < wVars) localToVar[t] else numBoolVars + t - wVars)
                }
                rowOffsets.add(vars.size)
                rhs.add(p)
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
            for (i in start until end) setMatrixBit(masks, colRows, r, colOfVar.getOrDefault(rows.vars[i], -1))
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
        var freeCount = 0
        for (col in 0 until cols) if (coordinates[col] < 0) coordinates[col] = -(++freeCount)
        val freeWords = (freeCount + 63) ushr 6
        val depBytes = rank.toLong() * freeWords * Long.SIZE_BYTES
        if (matrixBytes + depBytes > scratchLimit) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }
        val depWork = minOf(Int.MAX_VALUE.toLong(), rank.toLong() * (freeWords + 1L)).toInt()
        if (depWork.toLong() > budget.remaining || !budget.visit(depWork)) return null

        val dependencies = Array(rank) { LongArray(freeWords) }
        val pinnedCol = BooleanArray(cols)
        var pinnedCount = 0
        for (r in rank - 1 downTo 0) {
            if (!budget.visit(2)) return null
            val pivotCol = pivotColumns[r]
            if (!expandDependencies(masks[r], r, pivotCol, coordinates, dependencies, rhs, budget)) return null
            if (dependencies[r].all { it == 0L }) {
                pinnedCol[pivotCol] = true
                pinnedCount++
                if (pivotCol < plainCount) {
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
            }
        }

        val unpinnedRank = rank - pinnedCount
        if (plainCount < cols || freeCount == 0 || unpinnedRank < 1 || unpinnedRank + freeCount < 3) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }

        val seedVarCount = cols - pinnedCount
        // Each attached equation retains its literals and its variables.
        val equationBytes = rowIndices.sumOf { (rows.offsets[it + 1] - rows.offsets[it]).toLong() } *
            2L * Int.SIZE_BYTES
        val estimatedBytes = AffineXorSeed.modeledBytes(seedVarCount, unpinnedRank, freeCount) + equationBytes
        if (estimatedBytes > remainingAttachBytes ||
            AffineXorSeed.initializationWork(seedVarCount, freeCount) > Int.MAX_VALUE
        ) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }

        val seedVars = IntArray(seedVarCount)
        val seedCoords = IntArray(seedVarCount)
        val seedRhs = IntArray(unpinnedRank)
        val seedDeps = Array(unpinnedRank) { LongArray(freeWords) }
        var nextRow = 0
        var nextVar = 0
        for (col in 0 until cols) {
            if (pinnedCol[col]) continue
            seedVars[nextVar] = vars[col]
            val coord = coordinates[col]
            if (coord >= 0) {
                seedCoords[nextVar] = nextRow
                seedRhs[nextRow] = rhs[coord]
                dependencies[coord].copyInto(seedDeps[nextRow])
                nextRow++
            } else {
                seedCoords[nextVar] = coord
            }
            nextVar++
        }

        val equations = ArrayList<Xor>(rowCount)
        for (src in rowIndices) {
            val start = rows.offsets[src]
            val end = rows.offsets[src + 1]
            if (!budget.visit(end - start + 1)) return null
            equations.add(Xor(IntArray(end - start) { Lit.make(rows.vars[start + it], true) }, rows.rhs[src]))
        }
        val seed = AffineXorSeed(seedVars, seedCoords, seedRhs, seedDeps, freeCount)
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
