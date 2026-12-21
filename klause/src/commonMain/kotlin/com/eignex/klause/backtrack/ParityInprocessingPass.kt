package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.OWN_ORIGIN
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.result.SearchStatsSink
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Recovers 2- and 3-literal XOR equations from clauses at a safe root, eliminates each connected
// component over GF(2) to derive root contradictions and units, and attaches surviving coupled
// components directly to the live PropagationSession as GaussianXor propagators.
internal class ParityInprocessingPass : InprocessingPass {
    override val preservesVariables: Boolean get() = true
    override val spending = InprocessingSpending(InprocessingKind.Parity)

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
        val scratchLimit = minOf(params.learnedMemoryScratchBytes, MAX_SCRATCH_BYTES)
        val maxSlots = highestPowerOfTwo((scratchLimit / CUBE_SLOT_BYTES).toInt().coerceAtLeast(0))
        if (maxSlots < INITIAL_TABLE_CAPACITY) return

        val beforePins = session.explanationState.boolPinOrder.size
        val table = ParityCubeTable(INITIAL_TABLE_CAPACITY, maxSlots)
        if (!collectClauses(session, table, budget)) return

        val extracted = extractRows(table, budget) ?: return
        if (extracted.count == 0) {
            completedOnce = true
            lastScannedPins = beforePins
            return
        }
        budget.note("Rows", extracted.count.toLong())

        val derivedPins = IntArrayList()
        val attached = ArrayList<GaussianXor>()
        val attachByteCap = minOf(params.learnedMemoryScratchBytes, MAX_ATTACH_BYTES)
        var attachedBytes = 0L
        val components = partitionComponents(extracted, budget) ?: return
        for (component in components) {
            if (budget.stopped()) return
            if (component.rowIndices.size < 2) continue
            val outcome = eliminateComponent(
                extracted, component, scratchLimit, attachByteCap - attachedBytes, budget, derivedPins,
            ) ?: return
            if (outcome.unsat) {
                budget.note("RootUnsat")
                session.markRootUnsat()
                return
            }
            outcome.gaussian?.let { gaussian ->
                attached.add(gaussian)
                attachedBytes += outcome.attachedBytes
            }
        }

        for (i in 0 until derivedPins.size) {
            if (budget.stopped() || !session.canSimplifyRoot) return
            val lit = derivedPins[i]
            val existing = session.boolValue(Lit.variable(lit))
            if (existing != null) {
                if (existing != Lit.isPositive(lit)) {
                    budget.note("RootUnsat")
                    session.markRootUnsat()
                    return
                }
                continue
            }
            if (!budget.visit(4)) return
            session.addRootDerivedClause(Clause(intArrayOf(lit)), 1, OWN_ORIGIN, sourceReplacement = true)
            budget.note("Pins")
            if (session.isUnsatAtRoot || session.fixpointCancelled) return
        }

        if (attached.isNotEmpty() && !budget.stopped() && session.canSimplifyRoot) {
            if (!budget.visit(attached.size * 16)) return
            session.attachRootParities(attached)
            budget.note("AttachedSystems", attached.size.toLong())
            if (session.isUnsatAtRoot || session.fixpointCancelled) return
        }

        completedOnce = true
        lastScannedPins = session.explanationState.boolPinOrder.size
    }

    private fun collectClauses(
        session: PropagationSession,
        table: ParityCubeTable,
        budget: InprocessingBudget,
    ): Boolean {
        val problem = session.problem
        val numBoolVars = problem.numBoolVars
        val factors = problem.factors
        for (index in factors.indices) {
            if (!budget.visit(2)) return false
            val factor = factors[index] as? Clause ?: continue
            if (factor.tautological) continue
            if (session.rootSourceClauseSize(index) == 0) continue
            if (!recordClause(session, factor.literals, numBoolVars, table, budget)) return false
        }
        val learnedCount = session.learnedClauseCount
        if (learnedCount > 0) {
            val scanLimit = minOf(learnedCount, MAX_LEARNED_BINARY_SCAN)
            var checked = 0
            for (index in learnedCount - 1 downTo 0) {
                if (checked >= scanLimit) break
                if (!budget.visit(2)) return false
                if (!session.isLearnedClause(index) || session.learnedClauseLiteralCount(index) != 2) continue
                checked++
                val literals = session.learnedClauseLiterals(index)
                if (!recordClause(session, literals, numBoolVars, table, budget)) return false
            }
        }
        return true
    }

    private fun recordClause(
        session: PropagationSession,
        literals: IntArray,
        numBoolVars: Int,
        table: ParityCubeTable,
        budget: InprocessingBudget,
    ): Boolean {
        var width = 0
        var a = 0
        var b = 0
        var c = 0
        var scanned = 0
        for (i in literals.indices) {
            scanned++
            if ((scanned and 63) == 0 && !budget.visit(64)) return false
            val lit = literals[i]
            val v = Lit.variable(lit)
            if (v >= numBoolVars) {
                val rem = scanned and 63
                return rem == 0 || budget.visit(rem)
            }
            val value = session.boolValue(v)
            if (value != null) {
                if (Lit.evaluate(lit, value)) {
                    val rem = scanned and 63
                    return rem == 0 || budget.visit(rem)
                }
                continue
            }
            when (width) {
                0 -> a = lit
                1 -> b = lit
                2 -> c = lit
                else -> {
                    val rem = scanned and 63
                    return rem == 0 || budget.visit(rem)
                }
            }
            width++
        }
        val rem = scanned and 63
        if (rem > 0 && !budget.visit(rem)) return false
        if (width < 2) return true
        if (width == 2) {
            if (Lit.variable(a) > Lit.variable(b)) {
                val tmp = a
                a = b
                b = tmp
            }
            val c0 = Lit.variable(a)
            val c1 = Lit.variable(b)
            if (c0 == c1) return true
            val forbidden = (if (Lit.isPositive(a)) 0 else 1) or (if (Lit.isPositive(b)) 0 else 2)
            return table.record(c0, c1, BINARY_SENTINEL, forbidden, budget)
        }
        if (Lit.variable(a) > Lit.variable(b)) {
            val tmp = a
            a = b
            b = tmp
        }
        if (Lit.variable(b) > Lit.variable(c)) {
            val tmp = b
            b = c
            c = tmp
        }
        if (Lit.variable(a) > Lit.variable(b)) {
            val tmp = a
            a = b
            b = tmp
        }
        val c0 = Lit.variable(a)
        val c1 = Lit.variable(b)
        val c2 = Lit.variable(c)
        if (c0 == c1 || c1 == c2) return true
        val forbidden = (if (Lit.isPositive(a)) 0 else 1) or
            (if (Lit.isPositive(b)) 0 else 2) or
            (if (Lit.isPositive(c)) 0 else 4)
        return table.record(c0, c1, c2, forbidden, budget)
    }

    private fun extractRows(table: ParityCubeTable, budget: InprocessingBudget): ExtractedRows? {
        val rowC0 = IntArrayList()
        val rowC1 = IntArrayList()
        val rowC2 = IntArrayList()
        val rowRhs = IntArrayList()
        for (slot in 0 until table.capacity) {
            if (!budget.visit(1)) return null
            val c0 = table.col0[slot]
            if (c0 == EMPTY_COL) continue
            val c1 = table.col1[slot]
            val c2 = table.col2[slot]
            val mask = table.masks[slot].toInt() and 0xFF
            if (c2 == BINARY_SENTINEL) {
                if (mask and BINARY_EVEN_MASK == BINARY_EVEN_MASK) {
                    rowC0.add(c0)
                    rowC1.add(c1)
                    rowC2.add(BINARY_SENTINEL)
                    rowRhs.add(1)
                }
                if (mask and BINARY_ODD_MASK == BINARY_ODD_MASK) {
                    rowC0.add(c0)
                    rowC1.add(c1)
                    rowC2.add(BINARY_SENTINEL)
                    rowRhs.add(0)
                }
            } else {
                if (mask and TERNARY_EVEN_MASK == TERNARY_EVEN_MASK) {
                    rowC0.add(c0)
                    rowC1.add(c1)
                    rowC2.add(c2)
                    rowRhs.add(1)
                }
                if (mask and TERNARY_ODD_MASK == TERNARY_ODD_MASK) {
                    rowC0.add(c0)
                    rowC1.add(c1)
                    rowC2.add(c2)
                    rowRhs.add(0)
                }
            }
        }
        return ExtractedRows(rowC0.toIntArray(), rowC1.toIntArray(), rowC2.toIntArray(), rowRhs.toIntArray())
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
        val rowLocal0 = IntArray(rows.count)
        val rowLocal1 = IntArray(rows.count)
        val rowLocal2 = IntArray(rows.count)
        for (r in 0 until rows.count) {
            if (!budget.visit(3)) return null
            rowLocal0[r] = intern(rows.c0[r])
            rowLocal1[r] = intern(rows.c1[r])
            rowLocal2[r] = if (rows.c2[r] == BINARY_SENTINEL) BINARY_SENTINEL else intern(rows.c2[r])
        }
        val n = activeVars.size
        val parent = IntArray(n) { it }
        fun find(x: Int): Int {
            var cur = x
            while (parent[cur] != cur) {
                parent[cur] = parent[parent[cur]]
                cur = parent[cur]
            }
            return cur
        }
        fun union(a: Int, b: Int) {
            val ra = find(a)
            val rb = find(b)
            if (ra != rb) parent[rb] = ra
        }
        for (r in 0 until rows.count) {
            if (!budget.visit(2)) return null
            union(rowLocal0[r], rowLocal1[r])
            if (rowLocal2[r] != BINARY_SENTINEL) union(rowLocal1[r], rowLocal2[r])
        }
        val rootToComp = MutableIntIntMap()
        val compRows = ArrayList<IntArrayList>()
        val compVars = ArrayList<IntArrayList>()
        for (v in 0 until n) {
            if (!budget.visit(1)) return null
            val root = find(v)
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
            val idx = rootToComp.getOrDefault(find(rowLocal0[r]), -1)
            compRows[idx].add(r)
        }
        val result = ArrayList<ParityComponent>(compRows.size)
        for (i in compRows.indices) {
            val vars = compVars[i].toIntArray().also { it.sort() }
            result.add(ParityComponent(vars, compRows[i].toIntArray()))
        }
        return result
    }

    private fun eliminateComponent(
        rows: ExtractedRows,
        component: ParityComponent,
        scratchLimit: Long,
        remainingAttachBytes: Long,
        budget: InprocessingBudget,
        derivedPins: IntArrayList,
    ): ComponentOutcome? {
        val vars = component.variables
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
        if (!budget.visit(setupWork)) {
            return null
        }

        val colOfVar = MutableIntIntMap(cols * 2)
        for (i in vars.indices) colOfVar.put(vars[i], i)

        val masks = Array(rowCount) { LongArray(words) }
        val colRows = Array(cols) { LongArray(rowWords) }
        val rhs = IntArray(rowCount)
        val pivotColumns = IntArray(rowCount)
        for (r in 0 until rowCount) {
            if (!budget.visit(4)) return null
            val src = rowIndices[r]
            rhs[r] = rows.rhs[src]
            setMatrixBit(masks, colRows, r, colOfVar.getOrDefault(rows.c0[src], -1))
            setMatrixBit(masks, colRows, r, colOfVar.getOrDefault(rows.c1[src], -1))
            if (rows.c2[src] != BINARY_SENTINEL) {
                setMatrixBit(masks, colRows, r, colOfVar.getOrDefault(rows.c2[src], -1))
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
        var freeCount = 0
        for (col in 0 until cols) {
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
        var pinnedCount = 0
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
                pinnedCount++
                derivedPins.add(Lit.make(vars[pivotCol], rhs[r] != 0))
            }
        }

        val unpinnedRank = rank - pinnedCount
        if (freeCount == 0 || unpinnedRank < 1 || unpinnedRank + freeCount < 3) {
            return ComponentOutcome(unsat = false, gaussian = null, attachedBytes = 0L)
        }

        val seedVarCount = cols - pinnedCount
        val estimatedBytes = AffineXorSeed.modeledBytes(seedVarCount, unpinnedRank, freeCount)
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

        val xorConstraints = ArrayList<Xor>(rowCount)
        for (r in 0 until rowCount) {
            if (!budget.visit(2)) return null
            val src = rowIndices[r]
            val lits = if (rows.c2[src] == BINARY_SENTINEL) {
                intArrayOf(Lit.make(rows.c0[src], true), Lit.make(rows.c1[src], true))
            } else {
                intArrayOf(Lit.make(rows.c0[src], true), Lit.make(rows.c1[src], true), Lit.make(rows.c2[src], true))
            }
            xorConstraints.add(Xor(lits, rows.rhs[src]))
        }
        val seed = AffineXorSeed.compact(seedVars, seedCoords, seedRhs, seedDeps, freeCount)
        val gaussian = GaussianXor(xorConstraints, seed)
        return ComponentOutcome(unsat = false, gaussian = gaussian, attachedBytes = seed.modeledBytes())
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

    private class ParityCubeTable(initialCapacity: Int, private val maxCapacity: Int) {
        var capacity: Int = initialCapacity
            private set
        var col0: IntArray = IntArray(initialCapacity) { EMPTY_COL }
            private set
        var col1: IntArray = IntArray(initialCapacity)
            private set
        var col2: IntArray = IntArray(initialCapacity)
            private set
        var masks: ByteArray = ByteArray(initialCapacity)
            private set
        private var size = 0

        fun record(c0: Int, c1: Int, c2: Int, forbidden: Int, budget: InprocessingBudget): Boolean {
            if (size * 2 >= capacity && capacity < maxCapacity) {
                if (!grow(budget)) return false
            }
            val mask = capacity - 1
            var slot = hash(c0, c1, c2) and mask
            var probes = 0
            while (true) {
                if (!budget.visit(1)) return false
                val existing0 = col0[slot]
                if (existing0 == EMPTY_COL) {
                    if (size * 2 >= capacity) return true
                    col0[slot] = c0
                    col1[slot] = c1
                    col2[slot] = c2
                    masks[slot] = (1 shl forbidden).toByte()
                    size++
                    return true
                }
                if (existing0 == c0 && col1[slot] == c1 && col2[slot] == c2) {
                    masks[slot] = (masks[slot].toInt() or (1 shl forbidden)).toByte()
                    return true
                }
                if (++probes >= capacity) return true
                slot = (slot + 1) and mask
            }
        }

        private fun grow(budget: InprocessingBudget): Boolean {
            val newCapacity = capacity * 2
            if (!budget.visit(capacity)) return false
            val old0 = col0
            val old1 = col1
            val old2 = col2
            val oldMasks = masks
            val new0 = IntArray(newCapacity) { EMPTY_COL }
            val new1 = IntArray(newCapacity)
            val new2 = IntArray(newCapacity)
            val newMasks = ByteArray(newCapacity)
            val mask = newCapacity - 1
            for (i in old0.indices) {
                val c0 = old0[i]
                if (c0 == EMPTY_COL) continue
                val c1 = old1[i]
                val c2 = old2[i]
                var slot = hash(c0, c1, c2) and mask
                while (new0[slot] != EMPTY_COL) slot = (slot + 1) and mask
                new0[slot] = c0
                new1[slot] = c1
                new2[slot] = c2
                newMasks[slot] = oldMasks[i]
            }
            col0 = new0
            col1 = new1
            col2 = new2
            masks = newMasks
            capacity = newCapacity
            return true
        }

        private fun hash(c0: Int, c1: Int, c2: Int): Int {
            var h = c0 * -1640531527
            h = (h xor (c1 * -2048144777))
            h = (h xor (c2 * -1028477379))
            return h xor (h ushr 16)
        }
    }

    private class ExtractedRows(
        val c0: IntArray,
        val c1: IntArray,
        val c2: IntArray,
        val rhs: IntArray,
    ) {
        val count: Int get() = c0.size
    }

    private class ParityComponent(
        val variables: IntArray,
        val rowIndices: IntArray,
    )

    private class ComponentOutcome(
        val unsat: Boolean,
        val gaussian: GaussianXor?,
        val attachedBytes: Long,
    )

    companion object {
        internal const val DEFAULT_WORK_CAP = 4_194_304L
        private const val MAX_SCRATCH_BYTES = 4L * 1024L * 1024L
        private const val MAX_ATTACH_BYTES = 4L * 1024L * 1024L
        private const val CUBE_SLOT_BYTES = 13L
        private const val INITIAL_TABLE_CAPACITY = 256
        private const val MAX_LEARNED_BINARY_SCAN = 256
        private const val EMPTY_COL = -1
        private const val BINARY_SENTINEL = -2
        private const val BINARY_EVEN_MASK = 0x9
        private const val BINARY_ODD_MASK = 0x6
        private const val TERNARY_EVEN_MASK = 0x69
        private const val TERNARY_ODD_MASK = 0x96

        private fun highestPowerOfTwo(value: Int): Int =
            if (value <= 0) 0 else 1 shl (Int.SIZE_BITS - 1 - value.countLeadingZeroBits())
    }
}
