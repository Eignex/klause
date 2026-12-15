package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.IntervalBounds
import com.eignex.klause.lp.propagateRow
import com.eignex.klause.lp.rowRefuted
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.freeBooleanProbeCandidates
import com.eignex.klause.propagation.sweepBooleanProbes
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact

internal object Probing {

    // Pins each free Boolean both ways and keeps only deductions that hold in every solution: a failed
    // literal (propagation is sound, so its conflict is a proof) forces the other polarity, and a bound
    // implied under both polarities holds as their union. Taking the tighter of the pair would discard the
    // weaker case's solutions. Binary implications are not kept. Unused and root-fixed Booleans are not
    // probed and no bound is re-applied, so the round engine reaches a fixpoint.
    // Savelsbergh, "Preprocessing and probing techniques for mixed integer programming problems",
    // ORSA J. Computing 6(4), 1994, https://doi.org/10.1287/ijoc.6.4.445
    fun probe(
        problem: BakedProblem,
        maxCandidates: Int,
        cancellation: ExecutionControl,
        replay: FiniteBooleanProbeReplay? = null,
    ): PassDelta {
        replay?.clear()
        var incomplete = false
        val observeIncomplete: (() -> Unit)? = if (replay == null) null else {
            { incomplete = true }
        }
        val candidates = problem.freeBooleanProbeCandidates(maxCandidates, cancellation, observeIncomplete)
        if (candidates.isEmpty()) return PassDelta()
        var recording = replay?.takeUnless { incomplete }
            ?.let { FiniteBooleanProbeReplay.Recording(problem, maxCandidates, candidates.size) }
        val units = ArrayList<Factor>()
        val domains = problem.rootIntDomains()
        var domainsChanged = false
        problem.sweepBooleanProbes(candidates, cancellation, { v, tryTrue ->
            val failed = tryTrue is PropagationResult.Unsat
            if (failed) {
                units.add(Clause(intArrayOf(Lit.make(v, false))))
                recording = null
            }
            !failed
        }, observeIncomplete) { v, tryTrue, tryFalse ->
            if (tryFalse is PropagationResult.Unsat) {
                units.add(Clause(intArrayOf(Lit.make(v, true))))
                recording = null
            } else {
                val positive = tryTrue as PropagationResult.Implied
                val negative = tryFalse as PropagationResult.Implied
                domainsChanged = harvestCommonBounds(positive, negative, problem, domains) || domainsChanged
                if (domainsChanged || incomplete || recording?.record(v, positive, negative) == false) recording = null
            }
        }

        if (units.isEmpty() && !domainsChanged) {
            val finished = recording
            if (finished != null && !cancellation()) replay?.publish(finished)
            return PassDelta()
        }
        return PassDelta(addedFactors = units, domains = if (domainsChanged) domains else null)
    }

    // Propagates only the individually implied rows by interval reasoning over declared ranges, so an open
    // side never gains a value it lacks; a reified row propagates both ways, and a Boolean is a 0/1 column.
    // Ignoring factors that declare no rows weakens propagation but never invents a conflict. The root
    // fixpoint is kept, then each free Boolean is probed with the same harvest as [probe]. Stopping early
    // keeps whatever was proved.
    fun probeSource(problem: Problem, maxCandidates: Int, cancellation: ExecutionControl): SourceDelta {
        if (cancellation()) return SourceDelta()
        val probe = OpenRangeProbe(problem, cancellation)
        if (!probe.hasRows) return SourceDelta()
        if (!probe.propagateRoot() || !probe.probeAll(maxCandidates)) return SourceDelta(infeasible = true)
        return probe.delta()
    }

    // Every solution lies under `v = true` or `v = false`, so the union of the two ranges is valid.
    private fun harvestCommonBounds(
        whenTrue: PropagationResult.Implied,
        whenFalse: PropagationResult.Implied,
        problem: Problem,
        domains: Array<IntDomain>,
    ): Boolean {
        var changed = false
        for (i in 0 until problem.numIntVars) {
            val d = domains[i]
            val loTrue = impliedMin(whenTrue, i)
            val loFalse = impliedMin(whenFalse, i)
            if (loTrue != null && loFalse != null) {
                val common = minOf(loTrue, loFalse)
                if (common > d.min) {
                    domains[i] = domains[i].withMinAtLeast(common)
                    changed = true
                }
            }
            val hiTrue = impliedMax(whenTrue, i)
            val hiFalse = impliedMax(whenFalse, i)
            if (hiTrue != null && hiFalse != null) {
                val common = maxOf(hiTrue, hiFalse)
                if (common < domains[i].max) {
                    domains[i] = domains[i].withMaxAtMost(common)
                    changed = true
                }
            }
        }
        return changed
    }

    private fun impliedMin(implied: PropagationResult.Implied, i: Int): Long? =
        implied.intValueOrNull(i) ?: implied.intMinOrNullCompat(i)

    private fun impliedMax(implied: PropagationResult.Implied, i: Int): Long? =
        implied.intValueOrNull(i) ?: implied.intMaxOrNullCompat(i)
}

// Columns are the model's integers followed by one 0/1 column per Boolean; a half-row is
// `Σ (sign·coeffs(k))·cols(k) ≤ sign·bound`, active unconditionally or only while its guard column holds
// `guardValue`.
@Suppress("TooManyFunctions")
private class OpenRangeProbe(private val problem: Problem,
    private val cancellation: ExecutionControl) : IntervalBounds {
    private val numInts = problem.numIntVars
    private val numCols = numInts + problem.numBoolVars
    private val lo = LongArray(numCols)
    private val hi = LongArray(numCols)
    private val loOpen = BooleanArray(numCols)
    private val hiOpen = BooleanArray(numCols)

    private val rowCoeffs = ArrayList<LongArray>()
    private val rowCols = ArrayList<IntArray>()
    private val rowBound = LongArrayList()
    private val rowSign = LongArrayList()
    private val rowGuard = IntArrayList()
    private val rowGuardValue = LongArrayList()
    private val rowClauses = ArrayList<Clause?>()
    private var incidenceStart = IntArray(0)
    private var incidence = IntArray(0)
    private var prepared = false

    // Each entry packs `(col shl 2) | (wasOpen shl 1) | side`, side 0 for the lower bound; the value is the
    // bound the entry replaced.
    private val trail = IntArrayList()
    private val trailValue = LongArrayList()
    private val queue = IntArrayDeque()
    private val queued = BooleanArray(numCols)
    private val poll = PollStride()
    private val meter = cancellation.accounting
    private var stopped = false

    private var conflict = false
    override val crossed: Boolean get() = conflict

    val hasRows: Boolean get() = prepared && rowCols.isNotEmpty()

    init {
        prepare()
    }

    private fun visit(): Boolean {
        if (stopped) return false
        meter?.charge(PROBE_SOURCE_WORK_WEIGHT)
        if (poll.due(PROBE_SOURCE_WORK_WEIGHT)) checkStop()
        return !stopped
    }

    private fun checkStop(): Boolean {
        if (!stopped && cancellation()) stopped = true
        return stopped
    }

    private fun prepare() {
        val bounds = problem.intBounds
        for (v in 0 until numInts) {
            if (!visit()) return
            loOpen[v] = bounds.isOpenLower(v)
            hiOpen[v] = bounds.isOpenUpper(v)
            if (!loOpen[v]) lo[v] = bounds.lower(v)
            if (!hiOpen[v]) hi[v] = bounds.upper(v)
        }
        for (v in numInts until numCols) {
            if (!visit()) return
            hi[v] = 1L
        }
        for (factor in problem.factors) {
            if (!visit()) return
            for (row in factor.impliedLinearRows) {
                if (!visit()) return
                compile(row)
            }
        }
        val counts = IntArray(numCols + 1)
        if (!forEachIncidence { col, _ -> counts[col + 1]++ }) return
        for (c in 0 until numCols) {
            if (!visit()) return
            counts[c + 1] += counts[c]
        }
        incidenceStart = counts.copyOf()
        incidence = IntArray(counts[numCols])
        prepared = forEachIncidence { col, row -> incidence[counts[col]++] = row }
    }

    private inline fun forEachIncidence(action: (col: Int, row: Int) -> Unit): Boolean {
        for (h in rowCols.indices) {
            if (!visit()) return false
            for (col in rowCols[h]) {
                if (!visit()) return false
                action(col, h)
            }
            val guard = rowGuard[h]
            if (guard >= 0) {
                if (!visit()) return false
                action(guard, h)
            }
        }
        return true
    }

    // Literal terms become 0/1 columns: a negative literal `c·¬b` is `c − c·b`, so its constant moves to
    // the right-hand side. A row past 64 bits, over reals, or with wide constants is left out.
    private fun compile(row: LinearRow) {
        val constants = row.constants as? IntegerConstants ?: return
        val cols = IntArray(row.size)
        val coeffs = LongArray(row.size)
        var shift = 0L
        try {
            for (k in 0 until row.size) {
                if (!visit()) return
                val ref = row.ref(k)
                val c = constants.coeff(k)
                when {
                    Term.isInt(ref) -> {
                        cols[k] = Term.intVar(ref)
                        coeffs[k] = c
                    }

                    Term.isBool(ref) -> {
                        val literal = Term.lit(ref)
                        cols[k] = numInts + Lit.variable(literal)
                        if (Lit.isPositive(literal)) {
                            coeffs[k] = c
                        } else {
                            coeffs[k] = subExact(0L, c)
                            shift = addExact(shift, c)
                        }
                    }

                    else -> return
                }
            }
            val bound = subExact(constants.bound, shift)
            val guard = if (row.activator == LinearRow.ALWAYS) -1 else numInts + row.activator
            addRow(coeffs, cols, row.relation, bound, guard, row as? Clause)
        } catch (_: CheckedLongOverflowException) {
            return
        }
    }

    private fun addRow(
        coeffs: LongArray,
        cols: IntArray,
        relation: LinearOp,
        bound: Long,
        guard: Int,
        clause: Clause?,
    ) {
        fun half(rhs: Long, sign: Long, guardValue: Long) {
            rowCoeffs.add(coeffs)
            rowCols.add(cols)
            rowBound.add(rhs)
            rowSign.add(sign)
            rowGuard.add(guard)
            rowGuardValue.add(guardValue)
            rowClauses.add(clause)
        }
        if (relation == LinearOp.LE || relation == LinearOp.EQ) half(bound, 1L, 1L)
        if (relation == LinearOp.GE || relation == LinearOp.EQ) half(bound, -1L, 1L)
        if (guard < 0) return
        // The complement of an integer `≤ b` is `≥ b + 1`, and of `≥ b` is `≤ b − 1`.
        when (relation) {
            LinearOp.LE -> half(addExact(bound, 1L), -1L, 0L)

            LinearOp.GE -> half(subExact(bound, 1L), 1L, 0L)

            LinearOp.NE -> {
                half(bound, 1L, 0L)
                half(bound, -1L, 0L)
            }

            LinearOp.EQ -> Unit
        }
    }

    override fun loOpen(i: Int) = loOpen[i]
    override fun hiOpen(i: Int) = hiOpen[i]
    override fun loVal(i: Int) = lo[i]
    override fun hiVal(i: Int) = hi[i]

    override fun setLo(i: Int, v: Long) {
        if (!loOpen[i] && v <= lo[i]) return
        if (!hiOpen[i] && v > hi[i]) {
            conflict = true
            return
        }
        trail.add((i shl 2) or (if (loOpen[i]) 2 else 0))
        trailValue.add(lo[i])
        lo[i] = v
        loOpen[i] = false
        enqueue(i)
    }

    override fun setHi(i: Int, v: Long) {
        if (!hiOpen[i] && v >= hi[i]) return
        if (!loOpen[i] && v < lo[i]) {
            conflict = true
            return
        }
        trail.add((i shl 2) or (if (hiOpen[i]) 2 else 0) or 1)
        trailValue.add(hi[i])
        hi[i] = v
        hiOpen[i] = false
        enqueue(i)
    }

    private fun enqueue(col: Int) {
        if (queued[col]) return
        queued[col] = true
        queue.addLast(col)
    }

    private fun fixed(col: Int): Boolean = !loOpen[col] && !hiOpen[col] && lo[col] == hi[col]

    // Retraction must finish even after cancellation so no hypothetical bound reaches the root delta.
    private fun undoTo(mark: Int) {
        while (trail.size > mark) {
            val last = trail.size - 1
            val entry = trail[last]
            val col = entry ushr 2
            val wasOpen = (entry and 2) != 0
            if ((entry and 1) == 0) {
                lo[col] = trailValue[last]
                loOpen[col] = wasOpen
            } else {
                hi[col] = trailValue[last]
                hiOpen[col] = wasOpen
            }
            trail.truncateTo(last)
            trailValue.truncateTo(last)
        }
        while (queue.isNotEmpty()) queued[queue.removeFirst()] = false
        conflict = false
    }

    private fun process(h: Int) {
        if (!visit()) return
        if (rowClauses[h] != null) {
            propagateClause(rowCoeffs[h], rowCols[h])
            return
        }
        val cols = rowCols[h]
        val guard = rowGuard[h]
        val coeffs = rowCoeffs[h]
        val bound = rowBound[h]
        val sign = rowSign[h]
        if (guard >= 0 && !fixed(guard)) {
            if (rowRefuted(coeffs, cols, bound, sign, this, ::visit)) {
                if (rowGuardValue[h] == 1L) setHi(guard, 0L) else setLo(guard, 1L)
            }
        } else if (guard < 0 || lo[guard] == rowGuardValue[h]) {
            // A row with no column left has nothing to narrow, so only the refutation can fire.
            if (cols.isEmpty()) {
                if (rowRefuted(coeffs, cols, bound, sign, this, ::visit)) conflict = true
            } else {
                propagateRow(coeffs, cols, bound, sign, this, ::visit)
            }
        }
    }

    private fun propagateClause(coefficients: LongArray, columns: IntArray) {
        var unassigned = -1
        for (index in columns.indices) {
            if (!visit()) return
            val column = columns[index]
            if (lo[column] == hi[column]) {
                if ((lo[column] == 1L) == (coefficients[index] > 0L)) return
            } else {
                if (unassigned >= 0) return
                unassigned = index
            }
        }
        if (unassigned < 0) {
            conflict = true
        } else if (coefficients[unassigned] > 0L) {
            setLo(columns[unassigned], 1L)
        } else {
            setHi(columns[unassigned], 0L)
        }
    }

    // Run queued columns to a fixpoint; false on a conflict. Interval reasoning over a cycle of rows can
    // creep a bound inward one unit per visit, so each fixpoint is capped at a few visits per row; stopping
    // there, or on a spent budget, leaves the bounds derived so far, every one of them implied.
    private fun propagate(): Boolean {
        var visits = 0L
        val cap = PROBE_SOURCE_VISITS_PER_ROW * (1L + rowCols.size)
        while (!crossed && !stopped && queue.isNotEmpty()) {
            val col = queue.removeFirst()
            queued[col] = false
            for (k in incidenceStart[col] until incidenceStart[col + 1]) {
                if (!visit()) break
                visits++
                if (visits > cap) {
                    stopped = true
                    break
                }
                process(incidence[k])
                if (crossed || stopped) break
            }
        }
        while (queue.isNotEmpty()) queued[queue.removeFirst()] = false
        return !crossed
    }

    fun propagateRoot(): Boolean {
        for (h in rowCols.indices) {
            if (checkStop()) break
            process(h)
            if (crossed) return false
        }
        return propagate()
    }

    // Per-probe scratch: the columns the `true` branch touched, stamped by probe, and their bounds there.
    private val stamp = IntArray(numCols)
    private val slot = IntArray(numCols)
    private var probeId = 0
    private val touchedLo = LongArrayList()
    private val touchedHi = LongArrayList()
    private val touchedLoOpen = DynamicBits()
    private val touchedHiOpen = DynamicBits()
    private val pending = IntArrayList()
    private val pendingValue = LongArrayList()

    // Probe up to `maxCandidates` free Booleans; false when the model is refuted.
    fun probeAll(maxCandidates: Int): Boolean {
        if (checkStop()) return true
        var probed = 0
        var b = 0
        while (b < problem.numBoolVars && probed < maxCandidates && !stopped) {
            if (checkStop() || !visit()) break
            val col = numInts + b++
            if (fixed(col) || incidenceStart[col] == incidenceStart[col + 1]) continue
            probed++
            if (!probe(col)) return false
            checkStop()
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun probe(col: Int): Boolean {
        val mark = trail.size
        setLo(col, 1L)
        val trueHolds = propagate()
        if (trueHolds && !stopped) recordTouched(mark)
        undoTo(mark)
        if (checkStop()) return true
        setHi(col, 0L)
        val falseHolds = propagate()
        if (trueHolds && falseHolds && !stopped) collectCommon(mark)
        undoTo(mark)
        if (checkStop()) return true
        when {
            !trueHolds && !falseHolds -> return false
            !trueHolds -> setHi(col, 0L)
            !falseHolds -> setLo(col, 1L)
            else -> applyPending()
        }
        return !crossed && propagate()
    }

    private fun applyPending() {
        for (k in 0 until pending.size) {
            if (!visit()) return
            val entry = pending[k]
            if ((entry and 1) == 0) setLo(entry ushr 1, pendingValue[k]) else setHi(entry ushr 1, pendingValue[k])
        }
    }

    private fun recordTouched(mark: Int) {
        probeId++
        touchedLo.clear()
        touchedHi.clear()
        touchedLoOpen.reset()
        touchedHiOpen.reset()
        for (k in mark until trail.size) {
            if (!visit()) return
            val col = trail[k] ushr 2
            if (stamp[col] == probeId) continue
            stamp[col] = probeId
            slot[col] = touchedLo.size
            touchedLo.add(lo[col])
            touchedHi.add(hi[col])
            touchedLoOpen.add(loOpen[col])
            touchedHiOpen.add(hiOpen[col])
        }
    }

    // A column narrowed under both polarities is narrowed in every solution, to the union of the two.
    // Read off the `false` branch's trail before it is undone; applied once the root is restored.
    private fun collectCommon(mark: Int) {
        pending.clear()
        pendingValue.clear()
        for (k in mark until trail.size) {
            if (!visit()) return
            val entry = trail[k]
            val col = entry ushr 2
            if (stamp[col] != probeId) continue
            val s = slot[col]
            if ((entry and 1) == 0) {
                if (!touchedLoOpen[s] && !loOpen[col]) {
                    pending.add(col shl 1)
                    pendingValue.add(minOf(touchedLo[s], lo[col]))
                }
            } else if (!touchedHiOpen[s] && !hiOpen[col]) {
                pending.add((col shl 1) or 1)
                pendingValue.add(maxOf(touchedHi[s], hi[col]))
            }
        }
    }

    fun delta(): SourceDelta {
        val present = IntHashSet()
        for (f in problem.factors) if (f is Clause && f.literals.size == 1) present.add(f.literals[0])
        val units = ArrayList<Factor>()
        for (b in 0 until problem.numBoolVars) {
            val col = numInts + b
            if (!fixed(col)) continue
            val literal = Lit.make(b, lo[col] == 1L)
            if (literal !in present) units.add(Clause(intArrayOf(literal)))
        }
        val tightening = problem.intBounds.tightening()
        for (v in 0 until numInts) {
            if (!loOpen[v]) tightening.atLeast(v, lo[v])
            if (!hiOpen[v]) tightening.atMost(v, hi[v])
        }
        return SourceDelta(addedFactors = units, bounds = tightening.build())
    }
}

// Work units per row term visited, scaled like the other source passes.
private const val PROBE_SOURCE_WORK_WEIGHT = 10L

// Row visits one fixpoint may spend, per row of the model.
private const val PROBE_SOURCE_VISITS_PER_ROW = 8L
