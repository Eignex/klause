package com.eignex.klause.factor.table

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.factor.table.internals.TableStr2State
import com.eignex.klause.factor.table.internals.mergeIntervals
import com.eignex.klause.factor.table.internals.setBitRange
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.ExtensionalSupportProvider
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RETAINED_REASON_TERMS
import com.eignex.klause.propagation.carvedAt
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.excludeInteriorIntValues
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

internal class TablePropagator(
    private val xs: IntArray,
    private val tuples: LongArray,
    private val arity: Int,
    private val numTuples: Int,
    private val hi: LongArray?,
    // Shared by a group's rows over one relation, so later rows with the same column bounds skip re-sweeping.
    private val groupCache: TableGroupCache? = null,
) : InterruptiblePropagator, ExtensionalSupportProvider {

    private val unarySupports = boundedUnarySupports()
    private val supportCache = groupCache ?: TableGroupCache(arity, tuples, hi)

    override val expensiveBake: Boolean get() = unarySupports == null

    override fun interrupted(state: PropagationState, factorId: Int) {
        (state.refPayload[factorId] as? TableStr2State)?.started = false
    }

    override fun supportCounts(
        state: PropagationState,
        factorId: Int,
        variable: Int,
        values: LongArray,
        visit: () -> Boolean,
    ): ExtensionalSupportCounts? {
        val support = state.refPayload[factorId] as? TableStr2State ?: return null
        if (hi != null || !support.started || support.numValid == 0) return null
        var col = -1
        for (i in xs.indices) {
            if (!visit()) return null
            if (xs[i] == variable) {
                col = i
                break
            }
        }
        if (col < 0) return null
        val index = support.index
        val counts = IntArray(values.size)
        if (index != null) {
            if (!support.baselineMatches(visit)) return null
            val live = requireNotNull(support.live)
            for (i in values.indices) {
                counts[i] = index.columns[col].countLive(values[i], { live[it] }, visit) ?: return null
            }
        } else {
            for (i in 0 until support.numValid) {
                if (!visit()) return null
                val candidate = values.binarySearchLong(cellLo(support.validTuples[i], col))
                if (candidate >= 0) counts[candidate]++
            }
        }
        return ExtensionalSupportCounts(counts, support.numValid)
    }

    private fun cellLo(row: Int, col: Int): Long = tuples[row * arity + col]
    private fun cellHi(row: Int, col: Int): Long = hi?.get(row * arity + col) ?: tuples[row * arity + col]

    // Keep short-circuit scans on primitive indices even when explaining every discarded tuple.
    private inline fun allIndices(size: Int, matches: (Int) -> Boolean): Boolean {
        for (i in 0 until size) if (!matches(i)) return false
        return true
    }

    private fun boundedUnarySupports(): LongArray? {
        if (arity != 1 || numTuples > DEFAULT_DOMAIN_WALK_CAP) return null
        val supports = LongArrayList()
        for (row in 0 until numTuples) {
            val lo = cellLo(row, 0)
            val upper = cellHi(row, 0)
            val distance = upper - lo
            if (upper < lo || distance < 0 || distance >= DEFAULT_DOMAIN_WALK_CAP - supports.size) return null
            var value = lo
            while (true) {
                supports.add(value)
                if (value == upper) break
                value++
            }
        }
        val values = supports.toLongArray()
        values.sort()
        var kept = 0
        for (value in values) {
            if (kept == 0 || values[kept - 1] != value) values[kept++] = value
        }
        return values.copyOf(kept)
    }

    // STR2 is hole-aware GAC, so it watches every event kind.
    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(xs)

    override val consumesIntEventDelta: Boolean = true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        if (state.undoLogging) supportLoss(state, -1, state.undo.size) else collectHoleAndBoundAntecedents(state, xs)

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        if (payload.size == 1) return supportLoss(state, payload[0], atTrail)
        val value = (payload[2].toLong() shl 32) or (payload[3].toLong() and 0xFFFFFFFFL)
        return groundSupportLoss(state, payload[0], payload[1], value, atTrail)
    }

    // The conclusion identifies the ground cells that lost support. Other values' surviving tuples
    // cannot justify this deduction, so they need no historical support reconstruction.
    private fun groundSupportLoss(state: PropagationState, col: Int, kind: Int, value: Long, atTrail: Int): IntArray {
        val snapshot = ExplanationSnapshot(state, xs, atTrail)
        val out = LitSet()
        if (kind != VALUE) columnLiterals(state, col, snapshot, out)
        val pick = IntArrayList()
        visitRemovedRows(state, col, kind, value) { row ->
            state.checkFiniteWork()
            if (kind != VALUE && cellAt(state, row, col, snapshot, null) == Cell.KILLED) return@visitRemovedRows
            var chosen = Lit.NONE
            var killed = false
            for (c in 0 until arity) {
                state.checkFiniteWork()
                if (c == col) continue
                pick.clear()
                if (cellAt(state, row, c, snapshot, pick) == Cell.LIVE) continue
                killed = true
                if (pick.size == 0 || out.has(pick[0])) {
                    chosen = Lit.NONE
                    break
                }
                if (chosen == Lit.NONE) chosen = pick[0]
            }
            check(killed) { "a removed ground value must have no historical support" }
            if (chosen != Lit.NONE) out.add(chosen)
        }
        return out.toArray()
    }

    private fun visitRemovedRows(state: PropagationState, col: Int, kind: Int, value: Long, visit: (Int) -> Unit) {
        if ((kind == LOWER && value == Long.MIN_VALUE) || (kind == UPPER && value == Long.MAX_VALUE)) return
        val lower = if (kind == LOWER) Long.MIN_VALUE else if (kind == UPPER) value + 1 else value
        val upper = if (kind == UPPER) Long.MAX_VALUE else if (kind == LOWER) value - 1 else value
        val column = supportCache.supports { state.checkFiniteWork() }?.columns?.get(col)
        if (column != null) {
            column.forEachRow(lower, upper, visit) { state.checkFiniteWork() }
        } else {
            for (row in 0 until numTuples) {
                state.checkFiniteWork()
                if (cellLo(row, col) in lower..upper) visit(row)
            }
        }
    }

    // Reason for `col`'s prune at `atTrail`, or for running out of tuples when `col` = -1: the column's own domain,
    // and for each ruled-out tuple that held a removed value one column that ruled it out, preferring one already
    // cited, else the one needing fewest literals.
    private fun supportLoss(state: PropagationState, col: Int, atTrail: Int): IntArray {
        if (numTuples > RETAINED_REASON_TERMS) return supportLoss(state, col, atTrail, IntArrayList())
        val ruledOut = state.tableReasonRows ?: IntArrayList()
        // A nested explanation must not overwrite the outer scan's rows.
        state.tableReasonRows = null
        return try {
            supportLoss(state, col, atTrail, ruledOut)
        } finally {
            ruledOut.clear()
            state.tableReasonRows = ruledOut
        }
    }

    private fun supportLoss(state: PropagationState, col: Int, atTrail: Int, ruledOut: IntArrayList): IntArray {
        val snapshot = ExplanationSnapshot(state, xs, atTrail)
        val out = LitSet()
        if (col >= 0) columnLiterals(state, col, snapshot, out)
        val keptLo = if (hi != null && col >= 0) LongArrayList() else null
        val keptHi = if (hi != null && col >= 0) LongArrayList() else null
        val groundSupport = if (hi == null && col >= 0) LongHashSet() else null
        for (row in 0 until numTuples) {
            state.checkFiniteWork()
            if (col >= 0 && cellAt(state, row, col, snapshot, null) == Cell.KILLED) continue
            val stood = allIndices(arity) { c -> c == col || cellAt(state, row, c, snapshot, null) == Cell.LIVE }
            when {
                !stood -> ruledOut.add(row)

                groundSupport != null -> groundSupport.add(cellLo(row, col))

                keptLo != null && keptHi != null -> {
                    val d = snapshot.domains[col]
                    keptLo.add(maxOf(cellLo(row, col), d.min))
                    keptHi.add(minOf(cellHi(row, col), d.max))
                }

                // The table cannot fail with a tuple standing, so a conflict found elsewhere rests on every domain.
                else -> for (c in 0 until arity) columnLiterals(state, c, snapshot, out)
            }
        }
        val support = if (keptLo != null && keptHi != null) {
            mergeIntervals(keptLo, keptHi) { state.checkFiniteWork() }
        } else {
            null
        }
        val pick = IntArrayList()
        for (k in 0 until ruledOut.size) {
            state.checkFiniteWork()
            val row = ruledOut[k]
            if (col >= 0) {
                val supported = if (groundSupport != null) {
                    cellLo(row, col) in groundSupport
                } else {
                    val d = snapshot.domains[col]
                    requireNotNull(support).covers(maxOf(cellLo(row, col), d.min), minOf(cellHi(row, col), d.max))
                }
                if (supported) continue
            }
            var covered = false
            var best = -1
            var bestCost = Int.MAX_VALUE
            for (c in 0 until arity) {
                state.checkFiniteWork()
                if (c == col) continue
                pick.clear()
                if (cellAt(state, row, c, snapshot, pick) == Cell.LIVE) continue
                if (allIndices(pick.size) { out.has(pick[it]) }) {
                    covered = true
                    break
                }
                if (pick.size < bestCost) {
                    best = c
                    bestCost = pick.size
                }
            }
            if (covered) continue
            pick.clear()
            cellAt(state, row, best, snapshot, pick)
            for (i in 0 until pick.size) out.add(pick[i])
        }
        return out.toArray()
    }

    private enum class Cell { LIVE, KILLED }

    // When the cell missed column c's historical domain, adds the literals saying so: the bound it fell past and
    // each hole carved on the path. Root holes and survivor restrictions are unconditional and need none.
    private fun cellAt(
        state: PropagationState,
        row: Int,
        c: Int,
        snapshot: ExplanationSnapshot,
        into: IntArrayList?,
    ): Cell {
        state.checkFiniteWork()
        val v = xs[c]
        val lo = cellLo(row, c)
        val hiC = cellHi(row, c)
        val d = snapshot.domains[c]
        val root = state.rootDomains[v]
        if (hiC < d.min || lo > d.max) {
            if (into != null) {
                if (hiC < d.min && hiC >= root.min) into.add(snapshot.lowerLiteral(c))
                if (lo > d.max && lo <= root.max) into.add(snapshot.upperLiteral(c))
            }
            return Cell.KILLED
        }
        if (lo == hiC) {
            if (lo in d) return Cell.LIVE
            val hole = snapshot.hole(c, lo, into != null)
            if (hole == CARVED_LATER) return Cell.LIVE
            if (hole >= 0) into?.add(hole)
            return Cell.KILLED
        }
        val a = maxOf(lo, d.min)
        val b = minOf(hiC, d.max)
        if (d.overlapsRange(a, b)) return Cell.LIVE
        if (snapshot.hasLaterCarvedHole(c, a, b)) return Cell.LIVE
        if (into != null) {
            snapshot.citeCarvedHoles(c, a, b, into)
            if (lo < d.min && d.min > root.min) into.add(snapshot.lowerLiteral(c))
            if (hiC > d.max && d.max < root.max) into.add(snapshot.upperLiteral(c))
        }
        return Cell.KILLED
    }

    // Historical bounds above the root and the holes carved on the path inside them.
    private fun columnLiterals(state: PropagationState, col: Int, snapshot: ExplanationSnapshot, out: LitSet) {
        val v = xs[col]
        val root = state.rootDomains[v]
        val d = snapshot.domains[col]
        if (d.min > root.min) out.add(snapshot.lowerLiteral(col))
        if (d.max < root.max) out.add(snapshot.upperLiteral(col))
        val cite: (Long) -> Unit = { k ->
            state.checkFiniteWork()
            val hole = snapshot.hole(col, k, cite = true)
            if (hole >= 0) out.add(hole)
        }
        // Root holes need no literal; sparse root members can be much fewer than the span's holes.
        val members = root.spanOrNull(d.holeCount)
        if (members != null) {
            members.forEach { k -> if (k in d.min..d.max && k !in d) cite(k) }
        } else {
            d.forEachHole { k -> cite(k) }
        }
    }

    // One explanation is synchronous, so its historical reads are stable. Keeping this cache local
    // avoids carrying domain references or carve positions across subsequent propagation and undo.
    private class ExplanationSnapshot(
        private val state: PropagationState,
        private val xs: IntArray,
        private val atTrail: Int,
    ) {
        val domains = Array(xs.size) {
            state.checkFiniteWork()
            state.domainAt(xs[it], atTrail)
        }
        private val firstKey = LongArray(xs.size)
        private val firstHole = IntArray(xs.size) { UNKNOWN }
        private val holes = arrayOfNulls<MutableLongIntMap>(xs.size)
        private val lower = IntArray(xs.size) { -1 }
        private val upper = IntArray(xs.size) { -1 }

        fun lowerLiteral(col: Int): Int {
            if (lower[col] < 0) lower[col] = Lit.make(state.atomVarGe(xs[col], domains[col].min), false)
            return lower[col]
        }

        fun upperLiteral(col: Int): Int {
            if (upper[col] < 0) upper[col] = Lit.make(state.atomVarLe(xs[col], domains[col].max), false)
            return upper[col]
        }

        // Keep one hole inline per column. A lookup without a citation must not intern an atom.
        // Nonnegative entries are literals, negative entries describe the historical membership.
        fun hole(col: Int, value: Long, cite: Boolean): Int {
            val first = firstHole[col] == UNKNOWN || firstKey[col] == value
            var entry = if (first) firstHole[col] else holes[col]?.getOrDefault(value, UNKNOWN) ?: UNKNOWN
            if (entry == UNKNOWN) {
                val pos = state.carvedAt(xs[col], value)
                entry = when {
                    pos < 0 -> UNRECORDED
                    pos > atTrail -> CARVED_LATER
                    else -> UNCITED
                }
            } else if (entry != UNCITED || !cite) {
                return entry
            }
            if (entry == UNCITED && cite) entry = Lit.make(state.atomVarEq(xs[col], value), true)
            if (first) {
                firstKey[col] = value
                firstHole[col] = entry
            } else {
                val cache = holes[col] ?: MutableLongIntMap().also { holes[col] = it }
                cache.put(value, entry)
            }
            return entry
        }

        // Only root members in [a, b] can be carved during search; skipping root gaps keeps wide spans bounded.
        fun hasLaterCarvedHole(col: Int, a: Long, b: Long): Boolean {
            val root = state.rootDomains[xs[col]]
            var k = root.ceilingOrNull(a)
            while (k != null && k <= b) {
                state.checkFiniteWork()
                if (hole(col, k, cite = false) == CARVED_LATER) return true
                if (k == b) break
                k = root.ceilingOrNull(k + 1)
            }
            return false
        }

        fun citeCarvedHoles(col: Int, a: Long, b: Long, into: IntArrayList) {
            val root = state.rootDomains[xs[col]]
            var k = root.ceilingOrNull(a)
            while (k != null && k <= b) {
                state.checkFiniteWork()
                val lit = hole(col, k, cite = true)
                if (lit >= 0) into.add(lit)
                if (k == b) break
                k = root.ceilingOrNull(k + 1)
            }
        }
    }

    private class LitSet {
        private var first = Lit.NONE
        private var seen: IntHashSet? = null
        private var lits: IntArrayList? = null

        fun has(lit: Int) = first == lit || seen?.contains(lit) == true

        fun add(lit: Int) {
            if (first == lit) return
            if (first == Lit.NONE) {
                first = lit
                return
            }
            val rest = seen ?: IntHashSet().also { seen = it }
            if (rest.add(lit)) {
                val out = lits ?: IntArrayList().also {
                    it.add(first)
                    lits = it
                }
                out.add(lit)
            }
        }

        fun toArray(): IntArray = lits?.toIntArray() ?: if (first == Lit.NONE) intArrayOf() else intArrayOf(first)
    }

    // STR2 (Lecoutre, "STR2: optimized simple tabular reduction for table constraints", Constraints 16(4), 2011,
    // https://doi.org/10.1007/s10601-011-9107-6) over a sparse set of live tuples whose size
    // `TableStr2State.numValid` is trailed, so a pop restores it in O(1). A short-support cell is feasible when its
    // interval meets the live domain, and supports every live value it covers.
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        val payload = state.refPayload[factorId]
        val existing = payload as? TableStr2State
        val dirty = state.drainIntEventDirtyVars(factorId)
        if ((existing?.started ?: (payload === NoopStarted)) && dirty.isEmpty()) return true
        // Unary supports are unconditional facts. Root folding retains them without walking the span;
        // search pruning uses STR2 to preserve its bound and hole explanations.
        val supports = unarySupports
        if (supports != null && state.currentLevel == 0 && !state.undoLogging) {
            val ok = state.restrictIntToSurvivors(xs[0], supports)
            if (ok) state.refPayload[factorId] = NoopStarted
            return ok
        }
        // The bitset support map is sized to the column span; wider columns take the value-keyed path.
        val bitsetEligible = allIndices(arity) { col ->
            val d = state.intDomains[xs[col]]
            d.min >= Int.MIN_VALUE.toLong() && d.max <= Int.MAX_VALUE.toLong() && d.max - d.min < TABLE_MAX_BITSET_SPAN
        }
        // Under full contiguous domains, whether the sweep prunes is a function of (relation, column bounds), so
        // once one row of a group records a no-prune verdict, siblings with the same bounds skip their sweep. A
        // hole could remove a value's only support, so contiguity is required.
        val gc = groupCache
        if (gc != null && bitsetEligible) {
            var contiguous = true
            val mins = LongArray(arity)
            val maxs = LongArray(arity)
            for (col in 0 until arity) {
                state.checkFiniteWork()
                val d = state.intDomains[xs[col]]
                mins[col] = d.min
                maxs[col] = d.max
                if (d.holeCount != 0L) contiguous = false
            }
            if (contiguous && gc.isNoop(mins, maxs)) {
                // No live set: each row would otherwise allocate its own O(numTuples) index, which dominates peak
                // memory on the largest tables.
                if (existing == null) state.refPayload[factorId] = NoopStarted
                return true
            }
            val s = existing ?: newLiveSet(state, factorId)
            val ok = propagateBitset(state, s)
            if (ok) {
                s.commit()
                // Under full contiguous bounds the sweep pruned nothing iff every column still spans its bounds.
                if (contiguous && gc.noopMins == null) {
                    var noPrune = true
                    for (col in 0 until arity) {
                        state.checkFiniteWork()
                        if (state.intDomains[xs[col]].holeCount != 0L) {
                            noPrune = false
                            break
                        }
                    }
                    if (noPrune) gc.setNoop(mins, maxs)
                }
            }
            return ok
        }
        val s = existing ?: newLiveSet(state, factorId)
        val ok = if (bitsetEligible) propagateBitset(state, s) else propagateWide(state, s)
        if (ok) s.commit()
        return ok
    }

    // Every tuple starts live: a row reaching here has filtered nothing yet.
    private fun newLiveSet(state: PropagationState, factorId: Int): TableStr2State {
        val index = if (hi == null && numTuples >= TABLE_SUPPORT_INDEX_MIN_TUPLES) {
            supportCache.supports { state.checkFiniteWork() }
        } else null
        val fresh = TableStr2State(
            IntArray(numTuples) {
                state.checkFiniteWork()
                it
            }, numTuples, state, xs, index,
        )
        state.refPayload[factorId] = fresh
        return fresh
    }

    private fun rowFeasible(state: PropagationState, row: Int): Boolean {
        for (col in 0 until arity) {
            state.checkFiniteWork()
            val domain = state.intDomains[xs[col]]
            val lo = cellLo(row, col)
            val upper = cellHi(row, col)
            if (lo == upper) {
                if (lo !in domain) return false
            } else if (!domain.overlapsRange(lo, upper)) return false
        }
        return true
    }

    internal class BitsetScratch(val capacity: Int) {
        val domLo = LongArray(capacity)
        val domHi = LongArray(capacity)
        val supportBits = arrayOfNulls<LongArray>(capacity)
        val wordCounts = IntArray(capacity)
        val remainingSupports = IntArray(capacity)
        val fullySupported = BooleanArray(capacity)
        val removeBuf = LongArrayList()
        var allocatedWords = 0L
            private set

        fun resetColumn(col: Int, d: IntDomain) {
            domLo[col] = d.min
            domHi[col] = d.max
            remainingSupports[col] = d.valueCount.toInt()
            fullySupported[col] = false
            // The forward and reverse scans visit exactly the current span, including after undo.
            val words = ((d.max - d.min + 64) ushr 6).toInt()
            wordCounts[col] = words
            val bits = supportBits[col]
            if (bits != null && bits.size >= words) {
                bits.fill(0L, 0, words)
            } else {
                allocatedWords += words - (bits?.size ?: 0)
                supportBits[col] = LongArray(words)
            }
        }
    }

    private fun propagateBitset(state: PropagationState, s: TableStr2State): Boolean {
        val delta = s.beginSweep()
        val scratch = state.tableBitsetScratch?.takeIf { it.capacity >= arity } ?: BitsetScratch(arity)
        state.tableBitsetScratch = null
        val ok = sweepBitset(state, s, scratch, delta)
        if (scratch.capacity <= TABLE_RETAINED_COLUMNS && scratch.allocatedWords <= TABLE_RETAINED_WORDS) {
            state.tableBitsetScratch = scratch
        }
        return ok
    }

    private fun sweepBitset(
        state: PropagationState,
        s: TableStr2State,
        scratch: BitsetScratch,
        delta: Boolean,
    ): Boolean {
        val domLo = scratch.domLo
        val domHi = scratch.domHi
        val supportBits = scratch.supportBits
        val remainingSupports = scratch.remainingSupports
        // A cell whose interval covers the whole domain supports every value of that column.
        val fullySupported = scratch.fullySupported
        for (col in 0 until arity) {
            state.checkFiniteWork()
            scratch.resetColumn(col, state.intDomains[xs[col]])
        }
        val anyValid = sweepRows(state, s, delta) { row ->
            for (col in 0 until arity) {
                state.checkFiniteWork()
                if (fullySupported[col]) continue
                val lo = cellLo(row, col)
                val hiC = cellHi(row, col)
                if (lo <= domLo[col] && hiC >= domHi[col]) {
                    fullySupported[col] = true
                    continue
                }
                // Bits over non-domain offsets are harmless: the prune consults only in-domain positions.
                val bits = requireNotNull(supportBits[col])
                val first = (maxOf(lo, domLo[col]) - domLo[col]).toInt()
                val last = (minOf(hiC, domHi[col]) - domLo[col]).toInt()
                if (first == last) {
                    val word = first ushr 6
                    val mask = 1L shl (first and 63)
                    if (bits[word] and mask == 0L) {
                        bits[word] = bits[word] or mask
                        // Ground cells contribute only live values; the count includes sparse domains.
                        if (hi == null && --remainingSupports[col] == 0) fullySupported[col] = true
                    }
                } else {
                    setBitRange(state, bits, first, last)
                }
            }
        }
        if (!anyValid) return false
        if (allIndices(arity) { fullySupported[it] }) return true
        val coarse by lazy(LazyThreadSafetyMode.NONE) { collectHoleAndBoundAntecedents(state, xs) }
        val wordCounts = scratch.wordCounts
        val removeBuf = scratch.removeBuf
        for (col in 0 until arity) {
            state.checkFiniteWork()
            if (fullySupported[col]) continue
            val bits = requireNotNull(supportBits[col])
            val words = wordCounts[col]
            var firstSet = -1
            for (w in 0 until words) {
                state.checkFiniteWork()
                if (bits[w] != 0L) {
                    firstSet = (w shl 6) + bits[w].countTrailingZeroBits()
                    break
                }
            }
            if (firstSet < 0) return false
            var lastSet = -1
            for (w in words - 1 downTo 0) {
                state.checkFiniteWork()
                if (bits[w] != 0L) {
                    lastSet = (w shl 6) + (63 - bits[w].countLeadingZeroBits())
                    break
                }
            }
            val minSup = domLo[col] + firstSet
            val maxSup = domLo[col] + lastSet
            var cachedAnt: IntArray? = UNSET_REASON
            if (!tightenToSupport(
                    state,
                    col,
                    minSup,
                    maxSup,
                    intervalReason = {
                        if (cachedAnt === UNSET_REASON) cachedAnt = columnReason(state, col) { coarse }
                        cachedAnt
                    },
                ) { coarse }
            ) {
                return false
            }
            val d = state.intDomains[xs[col]]
            val colLo = domLo[col]
            val colHi = domHi[col]
            removeBuf.clear()
            d.values.forEachValue { value ->
                state.checkFiniteWork()
                if (value in colLo..colHi) {
                    val off = (value - colLo).toInt()
                    if (((bits[off ushr 6] ushr (off and 63)) and 1L) == 0L) removeBuf.add(value)
                } else {
                    removeBuf.add(value)
                }
            }
            if (!removeBuf.isEmpty()) {
                val removed = removeBuf.toLongArray()
                val excluded = excludeUnsupported(
                    state,
                    col,
                    removed,
                    intervalReason = {
                        if (cachedAnt === UNSET_REASON) cachedAnt = columnReason(state, col) { coarse }
                        cachedAnt
                    },
                ) { coarse }
                if (!excluded) return false
            }
        }
        return true
    }

    // Visits every live row and swaps the others out of the valid prefix. False when no row is left.
    private inline fun sweepRows(
        state: PropagationState,
        s: TableStr2State,
        delta: Boolean,
        visit: (row: Int) -> Unit,
    ): Boolean {
        var numValid = s.numValid
        var i = 0
        while (i < numValid) {
            state.checkFiniteWork()
            val row = s.validTuples[i]
            val feasible = if (delta) {
                requireNotNull(s.live)[row ushr 6] and (1L shl (row and 63)) != 0L
            } else {
                rowFeasible(state, row)
            }
            if (feasible) {
                visit(row)
                i++
                continue
            }
            if (!delta) s.rejectRow(row)
            val last = numValid - 1
            if (i != last) {
                s.validTuples[i] = s.validTuples[last]
                s.validTuples[last] = row
            }
            numValid = last
        }
        // The sparse-set permutation restores every removed row when the prefix size is undone.
        s.numValid = numValid
        if (!delta) s.rebuildLive()
        return numValid > 0
    }

    private inline fun tightenToSupport(
        state: PropagationState,
        col: Int,
        minSup: Long,
        maxSup: Long,
        intervalReason: () -> IntArray?,
        coarse: () -> IntArray?,
    ): Boolean {
        val v = xs[col]
        if (minSup > state.intDomains[v].min &&
            !state.tightenIntMin(v, minSup, deductionReason(state, col, LOWER, minSup, intervalReason, coarse))
        ) {
            return false
        }
        return maxSup >= state.intDomains[v].max ||
            state.tightenIntMax(v, maxSup, deductionReason(state, col, UPPER, maxSup, intervalReason, coarse))
    }

    // Keeps wide supports compact: ground tables hash points, interval tables record clipped intervals without
    // enumerating their integers.
    private class WideSupports(
        arity: Int,
        state: PropagationState,
        xs: IntArray,
        hasIntervals: Boolean,
    ) {
        private val domLo = LongArray(arity)
        private val domHi = LongArray(arity)
        val minSup = LongArray(arity) { Long.MAX_VALUE }
        val maxSup = LongArray(arity) { Long.MIN_VALUE }
        val fullySupported = BooleanArray(arity)
        private val ground = if (hasIntervals) null else arrayOfNulls<LongHashSet>(arity)
        private val intervalLo = if (hasIntervals) arrayOfNulls<LongArrayList>(arity) else null
        private val intervalHi = if (hasIntervals) arrayOfNulls<LongArrayList>(arity) else null

        init {
            for (col in 0 until arity) {
                state.checkFiniteWork()
                val d = state.intDomains[xs[col]]
                domLo[col] = d.min
                domHi[col] = d.max
            }
        }

        fun addCell(col: Int, lo: Long, hi: Long) {
            if (fullySupported[col]) return
            val dLo = domLo[col]
            val dHi = domHi[col]
            if (lo <= dLo && hi >= dHi) {
                fullySupported[col] = true
                return
            }
            val a = maxOf(lo, dLo)
            val b = minOf(hi, dHi)
            if (a < minSup[col]) minSup[col] = a
            if (b > maxSup[col]) maxSup[col] = b
            val groundSets = ground
            if (groundSets != null) {
                val set = groundSets[col] ?: LongHashSet().also { groundSets[col] = it }
                set.add(a)
            } else {
                addInterval(col, a, b, dLo, dHi)
            }
        }

        private fun addInterval(col: Int, a: Long, b: Long, dLo: Long, dHi: Long) {
            val los = requireNotNull(intervalLo).let { arr -> arr[col] ?: LongArrayList().also { arr[col] = it } }
            val his = requireNotNull(intervalHi).let { arr -> arr[col] ?: LongArrayList().also { arr[col] = it } }
            val last = los.size - 1
            if (last >= 0 && los[last] <= a && (his[last] == Long.MAX_VALUE || a <= his[last] + 1L)) {
                if (b > his[last]) his[last] = b
                if (los[last] == dLo && his[last] == dHi) fullySupported[col] = true
            } else {
                los.add(a)
                his.add(b)
            }
        }

        fun collectUnsupported(state: PropagationState, col: Int, walkable: IntSpan): LongArrayList {
            val toRemove = LongArrayList()
            val groundSets = ground
            if (groundSets != null) {
                val sup = requireNotNull(groundSets[col])
                walkable.forEachValue { value ->
                    state.checkFiniteWork()
                    if (value !in sup) toRemove.add(value)
                }
                return toRemove
            }
            val los = requireNotNull(requireNotNull(intervalLo)[col])
            val his = requireNotNull(requireNotNull(intervalHi)[col])
            val survivors = mergeIntervals(los, his) { state.checkFiniteWork() }
            val mergedLo = survivors.lo
            val mergedHi = survivors.hi
            val count = mergedLo.size
            var idx = 0
            walkable.forEachValue { value ->
                state.checkFiniteWork()
                while (idx < count && mergedHi[idx] < value) {
                    state.checkFiniteWork()
                    idx++
                }
                if (idx >= count || value < mergedLo[idx]) toRemove.add(value)
            }
            return toRemove
        }
    }

    // Interval-keyed supports for columns outside Int range or too wide for a bitset.
    private fun propagateWide(state: PropagationState, s: TableStr2State): Boolean {
        val delta = s.beginSweep()
        val supports = WideSupports(arity, state, xs, hi != null)
        val anyValid = sweepRows(state, s, delta) { row ->
            for (col in 0 until arity) {
                state.checkFiniteWork()
                supports.addCell(col, cellLo(row, col), cellHi(row, col))
            }
        }
        if (!anyValid) return false
        val coarse by lazy(LazyThreadSafetyMode.NONE) { collectHoleAndBoundAntecedents(state, xs) }
        for (col in 0 until arity) {
            state.checkFiniteWork()
            if (supports.fullySupported[col]) continue
            var cachedAnt: IntArray? = UNSET_REASON
            // A valid row leaves every column at least one supported value.
            if (!tightenToSupport(
                    state,
                    col,
                    supports.minSup[col],
                    supports.maxSup[col],
                    intervalReason = {
                        if (cachedAnt === UNSET_REASON) cachedAnt = columnReason(state, col) { coarse }
                        cachedAnt
                    },
                ) { coarse }
            ) {
                return false
            }
            // Skipping a column too large to walk is sound: removal runs once it narrows, and leaves are singletons.
            val walkable = state.intDomains[xs[col]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: continue
            val toRemove = supports.collectUnsupported(state, col, walkable)
            if (!toRemove.isEmpty()) {
                val excluded = excludeUnsupported(
                    state,
                    col,
                    toRemove.toLongArray(),
                    intervalReason = {
                        if (cachedAnt === UNSET_REASON) cachedAnt = columnReason(state, col) { coarse }
                        cachedAnt
                    },
                ) { coarse }
                if (!excluded) return false
            }
        }
        return true
    }

    private inline fun excludeUnsupported(
        state: PropagationState,
        col: Int,
        values: LongArray,
        crossinline intervalReason: () -> IntArray?,
        crossinline coarse: () -> IntArray?,
    ): Boolean {
        if (values.isEmpty()) return true
        val v = xs[col]
        val d = state.intDomains[v]
        // Repeated coordinates can expose an endpoint after another column has pruned the same variable.
        if (values.size == 1 || values.first() <= d.min || values.last() >= d.max) {
            for (value in values) {
                state.checkFiniteWork()
                val reason = deductionReason(state, col, VALUE, value, intervalReason, coarse)
                if (!state.excludeIntValue(v, value, reason)) return false
            }
            return true
        }
        if (hi != null || state.currentLevel == 0 || !state.undoLogging) {
            return state.excludeIntValues(
                v,
                values,
                deductionReason(state, col, VALUE, values[0], intervalReason, coarse),
            )
        }
        return state.excludeInteriorIntValues(v, values) { value ->
            deductionReason(state, col, VALUE, value, intervalReason, coarse)
        }
    }

    // Without the undo log nothing reads reasons, so every column's current domain stands in.
    private inline fun columnReason(state: PropagationState, col: Int, coarse: () -> IntArray?): IntArray? =
        if (state.currentLevel == 0) {
            null
        } else if (state.undoLogging) {
            state.lazyReason(intArrayOf(col))
        } else {
            coarse()
        }

    private inline fun deductionReason(
        state: PropagationState,
        col: Int,
        kind: Int,
        value: Long,
        intervalReason: () -> IntArray?,
        coarse: () -> IntArray?,
    ): IntArray? = when {
        hi != null -> intervalReason()
        state.currentLevel == 0 -> null
        state.undoLogging -> state.lazyReason(intArrayOf(col, kind, (value ushr 32).toInt(), value.toInt()))
        else -> coarse()
    }

    private companion object {
        const val UNKNOWN = -4
        const val UNRECORDED = -3
        const val CARVED_LATER = -2
        const val UNCITED = -1
        const val LOWER = 0
        const val UPPER = 1
        const val VALUE = 2
        val UNSET_REASON = IntArray(0)
    }
}

// Marks a started table with no STR2 live set yet; the first fire that must sweep replaces it.
private object NoopStarted
