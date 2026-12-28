package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.OWN_ORIGIN
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.MutableIntIntMap

// Recovers plain 2..6-literal XOR cubes and 2-literal conjunction-camouflaged XOR equations from
// clauses at a safe root, eliminates each connected component over GF(2) (pivoting virtual gate
// columns first) to derive root contradictions, units, and binary clauses, and attaches surviving
// pure-variable coupled components directly to the live PropagationSession as GaussianXor propagators.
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

    private fun runParity(
        session: PropagationSession,
        params: BacktrackParams,
        budget: InprocessingBudget,
    ) {
        val scratchLimit = minOf(params.learnedMemoryScratchBytes, tuning.parityMaxBytes)
        val maxSlots = parityHighestPowerOfTwo(
            (scratchLimit / PARITY_CUBE_SLOT_BYTES).coerceIn(0L, Int.MAX_VALUE.toLong()).toInt(),
        )
        if (maxSlots < PARITY_INITIAL_TABLE_CAPACITY) return

        val maxWidth = tuning.parityMaxClauseWidth
        val wideTable = if (maxWidth >= 4) WideParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY) else null

        val beforePins = session.explanationState.boolPinOrder.size
        val table = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, maxSlots)
        val buffer = if (maxWidth >= 4) ParityClauseBuffer() else null
        val widePosCount = if (maxWidth >= 4) MutableIntIntMap() else null
        val wideNegCount = if (maxWidth >= 4) MutableIntIntMap() else null
        val wideSpan = collectClauses(
            session, table, buffer, maxWidth, widePosCount, wideNegCount, budget,
        ) ?: return

        val derivedPins = IntArrayList()
        val derivedBinaries = IntArrayList()
        val zeroGates = IntArrayList()
        val rowsBuilder = ExtractedRowsBuilder(session.problem.numBoolVars)
        if (wideSpan.hasWide && wideSpan.hasPlainCandidate &&
            wideTable != null && widePosCount != null && wideNegCount != null
        ) {
            if (!recordPlainWideCubes(session, wideSpan, widePosCount, wideNegCount, wideTable, maxWidth, budget)) {
                return
            }
        }

        // Eliminate plain 4..6-literal XOR cubes before gate folding so solved plain wide systems finish
        // immediately without running conjunction discovery over dense plain XOR clauses.
        var ranElimination = false
        if (wideTable?.hasCompleteCube == true) {
            if (!extractAndEliminate(
                    session, params, table, null, wideTable, rowsBuilder, derivedPins, derivedBinaries, zeroGates,
                    scratchLimit, budget,
                )
            ) {
                return
            }
            ranElimination = true
        }

        if (wideSpan.hasWide && widePosCount != null && wideNegCount != null) {
            val gateBuffer = if (ranElimination && session.explanationState.boolPinOrder.size > beforePins) {
                ParityClauseBuffer().also { fresh ->
                    if (!fillGateBuffer(session, maxWidth, widePosCount, wideNegCount, fresh, budget)) return
                }
            } else {
                buffer
            }
            if (gateBuffer != null && gateBuffer.hasWideClauses) {
                val folded = foldAndEliminateGates(
                    session, params, table, wideTable, gateBuffer, rowsBuilder, derivedPins, derivedBinaries,
                    zeroGates, scratchLimit, budget,
                ) ?: return
                if (folded) ranElimination = true
            }
        }

        if (!ranElimination && table.hasCompleteCube) {
            if (!extractAndEliminate(
                    session, params, table, null, wideTable, rowsBuilder, derivedPins, derivedBinaries, zeroGates,
                    scratchLimit, budget,
                )
            ) {
                return
            }
            ranElimination = true
        }

        completedOnce = true
        lastScannedPins = if (ranElimination) session.explanationState.boolPinOrder.size else beforePins
    }

    @Suppress("LongParameterList")
    private fun foldAndEliminateGates(
        session: PropagationSession,
        params: BacktrackParams,
        table: ParityCubeTable,
        wideTable: WideParityCubeTable?,
        buffer: ParityClauseBuffer,
        rowsBuilder: ExtractedRowsBuilder,
        derivedPins: IntArrayList,
        derivedBinaries: IntArrayList,
        zeroGates: IntArrayList,
        scratchLimit: Long,
        budget: InprocessingBudget,
    ): Boolean? {
        // Folded clauses always carry a virtual gate column (>= numBoolVars), so they are disjoint from
        // source cubes and use a work-budgeted table that grows past tight parityMaxBytes caps.
        val foldedTable = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, 1 shl 29)
        val gateFolder = ParityGateFolder(buffer = buffer, tuning = tuning, scratchLimit = scratchLimit)
        if (!gateFolder.foldPriority(foldedTable, wideTable, rowsBuilder, derivedPins, zeroGates, budget)) return null
        var ran = false
        if (gateFolder.foldedPriority || derivedPins.size > 0) {
            if (!extractAndEliminate(
                    session, params, table, foldedTable, wideTable, rowsBuilder, derivedPins, derivedBinaries,
                    zeroGates, scratchLimit, budget,
                )
            ) {
                return null
            }
            ran = true
        }
        if (gateFolder.hasRemainingWideClauses) {
            if (!gateFolder.foldRemaining(foldedTable, wideTable, rowsBuilder, derivedPins, zeroGates, budget)) {
                return null
            }
            if (gateFolder.addedRemainingGates || derivedPins.size > 0) {
                if (!extractAndEliminate(
                        session, params, table, foldedTable, wideTable, rowsBuilder, derivedPins, derivedBinaries,
                        zeroGates, scratchLimit, budget,
                    )
                ) {
                    return null
                }
                ran = true
            }
        }
        return ran
    }

    @Suppress("LongParameterList")
    private fun fillGateBuffer(
        session: PropagationSession,
        maxWidth: Int,
        widePosCount: MutableIntIntMap,
        wideNegCount: MutableIntIntMap,
        buffer: ParityClauseBuffer,
        budget: InprocessingBudget,
    ): Boolean {
        val problem = session.problem
        val numBoolVars = problem.numBoolVars
        val factors = problem.factors
        val litBuf = IntArray(maxWidth)
        val localScratch = IntArray(maxWidth)
        for (index in factors.indices) {
            if (!budget.visit(1)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological || session.rootSourceClauseSize(index) == 0) continue
            val width = extractActiveSortedClause(session, factor.literals, numBoolVars, maxWidth, litBuf, budget)
            if (width < 0) return false
            if (width < 2 || !touchesWideVar(litBuf, width, widePosCount, wideNegCount)) continue
            if (!buffer.addSortedGlobalClause(litBuf, width, localScratch, budget)) return false
        }
        val learnedCount = session.learnedClauseCount
        if (learnedCount > 0) {
            val scanLimit = minOf(learnedCount, tuning.parityMaxLearnedBinaryScan)
            var checked = 0
            for (li in learnedCount - 1 downTo 0) {
                if (checked >= scanLimit) break
                if (!budget.visit(1)) return false
                if (!session.isLearnedClause(li) || session.learnedClauseLiteralCount(li) != 2) continue
                checked++
                val width = extractActiveSortedClause(
                    session, session.learnedClauseLiterals(li), numBoolVars, maxWidth, litBuf, budget,
                )
                if (width < 0) return false
                if (width >= 2 && touchesWideVar(litBuf, width, widePosCount, wideNegCount)) {
                    if (!buffer.addSortedGlobalClause(litBuf, width, localScratch, budget)) return false
                }
            }
        }
        return true
    }

    private fun hasPlainWideDegree(
        litBuf: IntArray,
        width: Int,
        widePosCount: MutableIntIntMap,
        wideNegCount: MutableIntIntMap,
    ): Boolean {
        for (i in 0 until width) {
            val v = Lit.variable(litBuf[i])
            if (widePosCount.getOrDefault(v, 0) >= 4 && wideNegCount.getOrDefault(v, 0) >= 4) return true
        }
        return false
    }

    private fun touchesWideVar(
        lits: IntArray,
        width: Int,
        widePosCount: MutableIntIntMap,
        wideNegCount: MutableIntIntMap,
    ): Boolean {
        for (i in 0 until width) {
            val v = Lit.variable(lits[i])
            if (widePosCount.getOrDefault(v, 0) > 0 || wideNegCount.getOrDefault(v, 0) > 0) return true
        }
        return false
    }

    @Suppress("LongParameterList")
    private fun recordPlainWideCubes(
        session: PropagationSession,
        wideSpan: WideClauseSpan,
        widePosCount: MutableIntIntMap,
        wideNegCount: MutableIntIntMap,
        wideTable: WideParityCubeTable,
        maxWidth: Int,
        budget: InprocessingBudget,
    ): Boolean {
        val problem = session.problem
        val numBoolVars = problem.numBoolVars
        val factors = problem.factors
        val litBuf = IntArray(maxWidth)
        val colsScratch = IntArray(maxWidth)
        for (index in wideSpan.first..wideSpan.last) {
            if (!budget.visit(1)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological || session.rootSourceClauseSize(index) == 0) continue
            val width = extractActiveSortedClause(session, factor.literals, numBoolVars, maxWidth, litBuf, budget)
            if (width < 0) return false
            if (width < 4) continue
            val minDeg = 1 shl (width - 2)
            var eligible = true
            for (i in 0 until width) {
                val v = Lit.variable(litBuf[i])
                if (widePosCount.getOrDefault(v, 0) < minDeg || wideNegCount.getOrDefault(v, 0) < minDeg) {
                    eligible = false
                    break
                }
            }
            if (!eligible) continue
            var forbidden = 0
            for (i in 0 until width) {
                val lit = litBuf[i]
                colsScratch[i] = Lit.variable(lit)
                if (!Lit.isPositive(lit)) forbidden = forbidden or (1 shl i)
            }
            if (!wideTable.record(colsScratch, width, forbidden, budget)) return false
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun extractAndEliminate(
        session: PropagationSession,
        params: BacktrackParams,
        table: ParityCubeTable,
        foldedTable: ParityCubeTable?,
        wideTable: WideParityCubeTable?,
        rowsBuilder: ExtractedRowsBuilder,
        derivedPins: IntArrayList,
        derivedBinaries: IntArrayList,
        zeroGates: IntArrayList,
        scratchLimit: Long,
        budget: InprocessingBudget,
    ): Boolean {
        rowsBuilder.clearRows()
        if (!table.extractInto(rowsBuilder, budget)) return false
        if (foldedTable != null && !foldedTable.extractInto(rowsBuilder, budget)) return false
        if (wideTable != null && !wideTable.extractInto(rowsBuilder, budget)) return false
        for (i in 0 until zeroGates.size) {
            if (!budget.visit(1)) return false
            val gateCol = zeroGates[i]
            if (rowsBuilder.hasGateRow(gateCol)) rowsBuilder.addRow1(gateCol, 0)
        }
        val extracted = rowsBuilder.build()
        if (extracted.count == 0 && derivedPins.size == 0) return true
        if (extracted.count > 0) budget.note("Rows", extracted.count.toLong())

        val attached = ArrayList<GaussianXor>()
        val attachByteCap = minOf(params.learnedMemoryScratchBytes, tuning.parityMaxBytes)
        var attachedBytes = 0L
        if (extracted.count > 0) {
            val components = partitionComponents(extracted, budget) ?: return false
            for (component in components) {
                if (budget.stopped()) return false
                if (component.rowIndices.size < 2) continue
                val outcome = eliminateComponent(
                    extracted, component, scratchLimit, attachByteCap - attachedBytes, budget,
                    derivedPins, derivedBinaries, rowsBuilder,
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
        }

        if (!applyDerivedClauses(session, derivedPins, derivedBinaries, budget)) return false
        derivedPins.clear()
        derivedBinaries.clear()
        if (attached.isNotEmpty() && !budget.stopped() && session.canSimplifyRoot) {
            if (!budget.visit(attached.size * 16)) return false
            session.attachRootParities(attached)
            budget.note("AttachedSystems", attached.size.toLong())
            if (session.isUnsatAtRoot || session.fixpointCancelled) return false
        }
        return true
    }

    private fun applyDerivedClauses(
        session: PropagationSession,
        derivedPins: IntArrayList,
        derivedBinaries: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        for (i in 0 until derivedPins.size) {
            if (budget.stopped() || !session.canSimplifyRoot) return false
            val lit = derivedPins[i]
            val existing = session.boolValue(Lit.variable(lit))
            if (existing != null) {
                if (existing != Lit.isPositive(lit)) {
                    budget.note("RootUnsat")
                    session.markRootUnsat()
                    return false
                }
                continue
            }
            if (!budget.visit(4)) return false
            session.addRootDerivedClause(Clause(intArrayOf(lit)), 1, OWN_ORIGIN, sourceReplacement = true)
            budget.note("Pins")
            if (session.isUnsatAtRoot || session.fixpointCancelled) return false
        }

        var bi = 0
        while (bi < derivedBinaries.size) {
            if (budget.stopped() || !session.canSimplifyRoot) return false
            val a = derivedBinaries[bi++]
            val b = derivedBinaries[bi++]
            val va = session.boolValue(Lit.variable(a))
            val vb = session.boolValue(Lit.variable(b))
            if (va != null && va == Lit.isPositive(a)) continue
            if (vb != null && vb == Lit.isPositive(b)) continue
            if (va != null && vb != null) {
                budget.note("RootUnsat")
                session.markRootUnsat()
                return false
            }
            if (!budget.visit(8)) return false
            if (va != null) {
                session.addRootDerivedClause(Clause(intArrayOf(b)), 1, OWN_ORIGIN, sourceReplacement = true)
                budget.note("Pins")
            } else if (vb != null) {
                session.addRootDerivedClause(Clause(intArrayOf(a)), 1, OWN_ORIGIN, sourceReplacement = true)
                budget.note("Pins")
            } else {
                session.addRootDerivedClause(
                    Clause(intArrayOf(a, b)), 2, OWN_ORIGIN, sourceReplacement = true, ownedLiterals = true,
                )
                budget.note("Binaries")
            }
            if (session.isUnsatAtRoot || session.fixpointCancelled) return false
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun collectClauses(
        session: PropagationSession,
        table: ParityCubeTable,
        buffer: ParityClauseBuffer?,
        maxWidth: Int,
        widePosCount: MutableIntIntMap?,
        wideNegCount: MutableIntIntMap?,
        budget: InprocessingBudget,
    ): WideClauseSpan? {
        val problem = session.problem
        val numBoolVars = problem.numBoolVars
        val factors = problem.factors
        val litBuf = IntArray(maxWidth)
        val localScratch = IntArray(maxWidth)
        var firstWide = -1
        var lastWide = -1
        var hasPlainCandidate = false
        for (index in factors.indices) {
            if (!budget.visit(2)) return null
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological) continue
            if (session.rootSourceClauseSize(index) == 0) continue
            val width = recordClause(
                session, factor.literals, numBoolVars, maxWidth, litBuf, localScratch, table, buffer,
                widePosCount, wideNegCount, budget,
            )
            if (width < 0) return null
            if (width >= 4) {
                if (firstWide < 0) firstWide = index
                lastWide = index
                if (!hasPlainCandidate && widePosCount != null && wideNegCount != null &&
                    hasPlainWideDegree(litBuf, width, widePosCount, wideNegCount)
                ) {
                    hasPlainCandidate = true
                }
            }
        }
        val learnedCount = session.learnedClauseCount
        if (learnedCount > 0) {
            val scanLimit = minOf(learnedCount, tuning.parityMaxLearnedBinaryScan)
            var checked = 0
            for (index in learnedCount - 1 downTo 0) {
                if (checked >= scanLimit) break
                if (!budget.visit(2)) return null
                if (!session.isLearnedClause(index) || session.learnedClauseLiteralCount(index) != 2) continue
                checked++
                val literals = session.learnedClauseLiterals(index)
                if (recordClause(
                        session, literals, numBoolVars, maxWidth, litBuf, localScratch, table, buffer,
                        null, null, budget,
                    ) < 0
                ) {
                    return null
                }
            }
        }
        return WideClauseSpan(firstWide, lastWide, hasPlainCandidate)
    }

    @Suppress("LongParameterList")
    private fun recordClause(
        session: PropagationSession,
        literals: IntArray,
        numBoolVars: Int,
        maxWidth: Int,
        litBuf: IntArray,
        localScratch: IntArray,
        table: ParityCubeTable,
        buffer: ParityClauseBuffer?,
        widePosCount: MutableIntIntMap?,
        wideNegCount: MutableIntIntMap?,
        budget: InprocessingBudget,
    ): Int {
        val width = extractActiveSortedClause(session, literals, numBoolVars, maxWidth, litBuf, budget)
        if (width <= 0) return width
        if (buffer != null && !buffer.addSortedGlobalClause(litBuf, width, localScratch, budget)) return -1
        if (width == 2) {
            val a = litBuf[0]
            val b = litBuf[1]
            val forbidden = (if (Lit.isPositive(a)) 0 else 1) or (if (Lit.isPositive(b)) 0 else 2)
            return if (table.record(Lit.variable(a), Lit.variable(b), PARITY_BINARY_SENTINEL, forbidden, budget)) {
                width
            } else {
                -1
            }
        }
        if (width == 3) {
            val a = litBuf[0]
            val b = litBuf[1]
            val c = litBuf[2]
            val forbidden = (if (Lit.isPositive(a)) 0 else 1) or
                (if (Lit.isPositive(b)) 0 else 2) or
                (if (Lit.isPositive(c)) 0 else 4)
            return if (table.record(Lit.variable(a), Lit.variable(b), Lit.variable(c), forbidden, budget)) {
                width
            } else {
                -1
            }
        }
        if (widePosCount != null && wideNegCount != null) {
            for (i in 0 until width) {
                val lit = litBuf[i]
                val v = Lit.variable(lit)
                if (Lit.isPositive(lit)) widePosCount.put(v, widePosCount.getOrDefault(v, 0) + 1)
                else wideNegCount.put(v, wideNegCount.getOrDefault(v, 0) + 1)
            }
        }
        return width
    }

    @Suppress("LongParameterList")
    private fun extractActiveSortedClause(
        session: PropagationSession,
        literals: IntArray,
        numBoolVars: Int,
        maxWidth: Int,
        litBuf: IntArray,
        budget: InprocessingBudget,
    ): Int {
        var width = 0
        var scanned = 0
        for (i in literals.indices) {
            scanned++
            if ((scanned and 63) == 0 && !budget.visit(64)) return -1
            val lit = literals[i]
            val v = Lit.variable(lit)
            if (v >= numBoolVars) return if (budget.visitRemainder(scanned)) 0 else -1
            val value = session.boolValue(v)
            if (value != null) {
                if (Lit.evaluate(lit, value)) return if (budget.visitRemainder(scanned)) 0 else -1
                continue
            }
            if (width >= maxWidth) return if (budget.visitRemainder(scanned)) 0 else -1
            litBuf[width++] = lit
        }
        if (!budget.visitRemainder(scanned)) return -1
        if (width < 2) return 0
        for (i in 1 until width) {
            val cur = litBuf[i]
            val curVar = Lit.variable(cur)
            var j = i - 1
            while (j >= 0 && Lit.variable(litBuf[j]) > curVar) {
                litBuf[j + 1] = litBuf[j]
                j--
            }
            litBuf[j + 1] = cur
        }
        for (i in 1 until width) {
            if (Lit.variable(litBuf[i]) == Lit.variable(litBuf[i - 1])) return 0
        }
        return width
    }

    // The scan charges full blocks of 64 literals as it goes, and the rest of the last block when it ends.
    private fun InprocessingBudget.visitRemainder(scanned: Int): Boolean {
        val rem = scanned and 63
        return rem == 0 || visit(rem)
    }

    private fun partitionComponents(rows: ExtractedRows, budget: InprocessingBudget): List<ParityComponent>? {
        val varToLocal = MutableIntIntMap(rows.count * 2)
        val activeVars = IntArrayList()
        fun intern(v: Int): Int {
            val existing = varToLocal.getOrDefault(v, -1)
            if (existing >= 0) return existing
            val id = activeVars.size
            activeVars.add(v)
            varToLocal.put(v, id)
            return id
        }
        val rowLocals = IntArray(rows.vars.size)
        for (r in 0 until rows.count) {
            val start = rows.offsets[r]
            val end = rows.offsets[r + 1]
            if (!budget.visit(end - start + 1)) return null
            for (i in start until end) rowLocals[i] = intern(rows.vars[i])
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
        val numBoolVars = rows.numBoolVars
        val result = ArrayList<ParityComponent>(compRows.size)
        for (i in compRows.indices) {
            // Sorting places plain variables (< numBoolVars) before virtual gates (>= numBoolVars), so
            // elimination from cols - 1 downTo 0 pivots all virtual gates out before plain variables.
            val vars = compVars[i].toIntArray().also { it.sort() }
            var plainCount = vars.size
            for (k in vars.indices) {
                if (vars[k] >= numBoolVars) {
                    plainCount = k
                    break
                }
            }
            result.add(ParityComponent(vars, plainCount, compRows[i].toIntArray()))
        }
        return result
    }

    @Suppress("LongParameterList")
    private fun eliminateComponent(
        rows: ExtractedRows,
        component: ParityComponent,
        scratchLimit: Long,
        remainingAttachBytes: Long,
        budget: InprocessingBudget,
        derivedPins: IntArrayList,
        derivedBinaries: IntArrayList,
        rowsBuilder: ExtractedRowsBuilder,
    ): ComponentOutcome? {
        val vars = component.variables
        val plainCount = component.plainCount
        val cols = vars.size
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
        if (!budget.visit(setupWork)) return null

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
        for (col in 0 until plainCount) {
            if (coordinates[col] < 0) coordinates[col] = -(++plainFreeCount)
        }
        var freeCount = plainFreeCount
        for (col in plainCount until cols) {
            if (coordinates[col] < 0) coordinates[col] = -(++freeCount)
        }
        val freeWords = (freeCount + 63) ushr 6
        val depBytes = rank.toLong() * freeWords * Long.SIZE_BYTES
        if (matrixBytes + depBytes > scratchLimit) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }
        if (!budget.visit(minOf(Int.MAX_VALUE.toLong(), rank.toLong() * (freeWords + 1L)).toInt())) return null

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
                    val lit1 = rows.gateLit1[gateIdx]
                    val lit2 = rows.gateLit2[gateIdx]
                    if (rhs[r] != 0) {
                        derivedPins.add(lit1)
                        derivedPins.add(lit2)
                    } else if (!rows.gateAlreadyBinaryZero[gateIdx]) {
                        rowsBuilder.markGateAlreadyBinaryZero(vars[pivotCol])
                        derivedBinaries.add(Lit.negate(lit1))
                        derivedBinaries.add(Lit.negate(lit2))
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
        val purePlainComponent = plainCount == cols
        val expandedXorBytes = estimateGaussianXorPayloadBytes(
            rows, rowIndices, purePlainComponent, plainCount, pinnedCol, coordinates, dependencies, plainFreeWords,
        )
        val estimatedBytes = AffineXorSeed.modeledBytes(seedVarCount, unpinnedPlainRank, plainFreeCount) +
            expandedXorBytes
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

        val xorConstraints = buildGaussianXors(
            rows, rowIndices, purePlainComponent, seedVars, seedCoords, seedRhs, seedDeps, freePlainVars, budget,
        ) ?: return null
        val seed = AffineXorSeed.compact(seedVars, seedCoords, seedRhs, seedDeps, plainFreeCount)
        val gaussian = GaussianXor(xorConstraints, seed)
        return ComponentOutcome(
            unsat = false,
            gaussian = gaussian,
            attachedBytes = seed.modeledBytes() + expandedXorBytes,
        )
    }

    // Accounts for the literals and variables IntArrays retained by each materialized Xor constraint.
    @Suppress("LongParameterList")
    private fun estimateGaussianXorPayloadBytes(
        rows: ExtractedRows,
        rowIndices: IntArray,
        purePlainComponent: Boolean,
        plainCount: Int,
        pinnedCol: BooleanArray,
        coordinates: IntArray,
        dependencies: Array<LongArray>,
        plainFreeWords: Int,
    ): Long {
        var totalLiterals = 0L
        if (purePlainComponent) {
            for (r in rowIndices.indices) {
                val src = rowIndices[r]
                totalLiterals += (rows.offsets[src + 1] - rows.offsets[src]).toLong()
            }
        } else {
            for (col in 0 until plainCount) {
                if (pinnedCol[col]) continue
                val coord = coordinates[col]
                if (coord < 0) continue
                totalLiterals++
                val dep = dependencies[coord]
                for (w in 0 until plainFreeWords) {
                    totalLiterals += dep[w].countOneBits().toLong()
                }
            }
        }
        return totalLiterals * 2L * Int.SIZE_BYTES
    }

    @Suppress("LongParameterList")
    private fun buildGaussianXors(
        rows: ExtractedRows,
        rowIndices: IntArray,
        purePlainComponent: Boolean,
        seedVars: IntArray,
        seedCoords: IntArray,
        seedRhs: IntArray,
        seedDeps: Array<LongArray>,
        freePlainVars: IntArray,
        budget: InprocessingBudget,
    ): List<Xor>? {
        if (purePlainComponent) {
            val xorConstraints = ArrayList<Xor>(rowIndices.size)
            for (r in rowIndices.indices) {
                val src = rowIndices[r]
                val start = rows.offsets[src]
                val end = rows.offsets[src + 1]
                if (!budget.visit(end - start + 1)) return null
                val lits = IntArray(end - start) { i -> Lit.make(rows.vars[start + i], true) }
                xorConstraints.add(Xor(lits, rows.rhs[src]))
            }
            return xorConstraints
        }
        val xorConstraints = ArrayList<Xor>(seedRhs.size)
        val litScratch = IntArrayList()
        for (i in seedVars.indices) {
            val row = seedCoords[i]
            if (row < 0) continue
            litScratch.clear()
            litScratch.add(Lit.make(seedVars[i], true))
            val dep = seedDeps[row]
            for (w in dep.indices) {
                if (!budget.visit(1)) return null
                var bits = dep[w]
                while (bits != 0L) {
                    val freeIdx = (w shl 6) + bits.countTrailingZeroBits()
                    bits = bits and (bits - 1L)
                    litScratch.add(Lit.make(freePlainVars[freeIdx], true))
                }
            }
            xorConstraints.add(Xor(litScratch.toIntArray(), seedRhs[row]))
        }
        return xorConstraints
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

    private class WideClauseSpan(
        val first: Int,
        val last: Int,
        val hasPlainCandidate: Boolean,
    ) {
        val hasWide: Boolean get() = first >= 0
    }

    private class ParityComponent(
        val variables: IntArray,
        val plainCount: Int,
        val rowIndices: IntArray,
    )

    private class ComponentOutcome(
        val unsat: Boolean,
        val gaussian: GaussianXor?,
        val attachedBytes: Long,
    )
}
