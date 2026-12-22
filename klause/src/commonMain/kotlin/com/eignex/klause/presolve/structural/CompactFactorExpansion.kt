package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.SparseRegular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.fitsPresolveWork
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd

// Budgeted optional lowering of compact XCSP3 factors (BinPacking, ConflictTable, SparseRegular) onto
// stronger presolve/search encodings when candidate sizes are narrow. Construction runs off-matrix under
// PresolveScan so interruption or oversized expansions leave the matrix and source Problem untouched.
internal object CompactFactorExpansion {

    enum class Outcome { EXPANDED, SKIPPED, INTERRUPTED }

    private enum class BuildStatus { READY, INFEASIBLE, SKIPPED, INTERRUPTED }

    fun expandOnMatrix(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Factor,
        scan: PresolveScan,
    ): Outcome {
        val wasImplied = matrix.isImplied(slot)
        val sourceBoolVars = matrix.numBoolVars
        var nextBool = sourceBoolVars
        val emitted = ArrayList<Factor>()

        fun visit(): Boolean {
            if (scan.poll()) return false
            scan.charge(EXPANSION_WORK_WEIGHT)
            return !scan.poll()
        }

        fun freshBool(): Int = nextBool++

        val status = when (factor) {
            is BinPacking -> buildBinPacking(matrix, factor, emitted, ::visit, ::freshBool)
            is ConflictTable -> buildConflictTable(matrix, factor, emitted, ::visit)
            is SparseRegular -> buildSparseRegular(factor, emitted, ::visit)
            else -> BuildStatus.SKIPPED
        }
        when (status) {
            BuildStatus.SKIPPED -> return Outcome.SKIPPED
            BuildStatus.INTERRUPTED -> return Outcome.INTERRUPTED
            BuildStatus.INFEASIBLE -> {
                val commitWork = 2L + factor.boolVars.size + factor.intVars.size
                if (!scan.fitsPresolveWork(commitWork) || scan.isCancelled()) return Outcome.INTERRUPTED
                matrix.tombstone(slot, scan)
                matrix.markInfeasible()
                return Outcome.EXPANDED
            }
            BuildStatus.READY -> Unit
        }
        if (scan.isCancelled()) return Outcome.INTERRUPTED

        val addedBools = nextBool - sourceBoolVars
        val commitWork = estimateCommitWork(factor, addedBools, emitted)
        if (!scan.fitsPresolveWork(commitWork) || scan.isCancelled()) return Outcome.INTERRUPTED

        if (addedBools > 0) matrix.appendBoolColumns(addedBools, scan)
        matrix.tombstone(slot, scan)
        for (rep in emitted) {
            val slotId = PresolveMatrixCodec.ingestFactor(
                matrix = matrix,
                factor = rep,
                isImplied = wasImplied,
                scan = scan,
                foldSingleVar = false,
                markAsModified = true,
            )
            check(slotId != PresolveMatrixCodec.INGEST_STOPPED) {
                "reserved compact factor expansion commit work unexpectedly exhausted during ingestion"
            }
        }
        if (addedBools > 0) matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
        return Outcome.EXPANDED
    }

    private fun estimateCommitWork(original: Factor, addedBools: Int, emitted: List<Factor>): Long {
        var work = addedBools.toLong()
        work = saturatedAdd(work, 2L + original.boolVars.size + original.intVars.size)
        for (rep in emitted) {
            val extra = when (rep) {
                is PseudoBoolean -> rep.literals.size.toLong()
                else -> 0L
            }
            val perFactor = 4L + 3L * (rep.boolVars.size + rep.intVars.size) + extra
            work = saturatedAdd(work, perFactor)
        }
        return work
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildBinPacking(
        matrix: PresolveMatrix,
        factor: BinPacking,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
        freshBool: () -> Int,
    ): BuildStatus {
        val capBig = bigIntOf(factor.capacity)
        val aggByVar = MutableIntObjectMap<BigInt>()
        val activeVars = IntArrayList()
        for (i in factor.bins.indices) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val s = factor.sizes[i]
            if (s == 0L) continue
            val v = factor.bins[i]
            val prev = aggByVar[v]
            val next = if (prev == null) {
                activeVars.add(v)
                bigIntOf(s)
            } else {
                prev + bigIntOf(s)
            }
            if (next > capBig) return BuildStatus.INFEASIBLE
            aggByVar.put(v, next)
        }
        if (activeVars.isEmpty()) return BuildStatus.READY

        val varDomains = arrayOfNulls<LongArray>(activeVars.size)
        val binCounts = MutableLongIntMap()
        val candidateBins = LongArrayList()
        for (idx in 0 until activeVars.size) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val dom = matrix.columns.closedIntDomainOrNull(activeVars[idx]) ?: return BuildStatus.SKIPPED
            val span = dom.spanOrNull(MAX_EXPANDED_BINS.toLong()) ?: return BuildStatus.SKIPPED
            val values = LongArray(span.size)
            for (k in 0 until span.size) {
                if (!visit()) return BuildStatus.INTERRUPTED
                val b = span.valueAt(k)
                values[k] = b
                val prevCount = binCounts.getOrDefault(b, 0)
                if (prevCount == 0) {
                    if (candidateBins.size >= MAX_EXPANDED_BINS) return BuildStatus.SKIPPED
                    candidateBins.add(b)
                }
                binCounts.put(b, prevCount + 1)
            }
            varDomains[idx] = values
        }

        val sharedBins = LongArrayList()
        for (i in 0 until candidateBins.size) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val b = candidateBins[i]
            if (binCounts.getOrDefault(b, 0) >= 2) sharedBins.add(b)
        }
        if (sharedBins.isEmpty()) return BuildStatus.READY
        val sortedShared = sharedBins.toLongArray().also { it.sort() }

        val eqByVarBin = MutableIntObjectMap<MutableLongIntMap>()
        fun eqLit(v: Int, bin: Long): Int {
            val map = eqByVarBin.getOrPut(v) { MutableLongIntMap() }
            val existing = map.getOrDefault(bin, -1)
            if (existing >= 0) return existing
            val boolVar = freshBool()
            val lit = Lit.make(boolVar, true)
            emitted.add(Linear.reified(lit, longArrayOf(1L), intArrayOf(v), LinearOp.EQ, bin))
            map.put(bin, lit)
            return lit
        }

        for (bin in sortedShared) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val members = IntArrayList()
            var maxLoad = BIG_ZERO
            for (idx in 0 until activeVars.size) {
                if (!visit()) return BuildStatus.INTERRUPTED
                val dom = checkNotNull(varDomains[idx])
                if (dom.binarySearchLong(bin) < 0) continue
                val v = activeVars[idx]
                members.add(v)
                maxLoad += checkNotNull(aggByVar[v])
            }
            if (maxLoad > capBig) {
                val lits = IntArray(members.size) { k -> eqLit(members[k], bin) }
                val weights = Array(members.size) { k -> checkNotNull(aggByVar[members[k]]) }
                emitted.add(PseudoBoolean(weights, lits, PbOp.LE, capBig))
            }
        }
        return BuildStatus.READY
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildConflictTable(
        matrix: PresolveMatrix,
        factor: ConflictTable,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
    ): BuildStatus {
        val arity = factor.arity
        val doms = arrayOfNulls<LongArray>(arity)
        var product = 1L
        for (c in 0 until arity) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val dom = matrix.columns.closedIntDomainOrNull(factor.xs[c]) ?: return BuildStatus.SKIPPED
            val span = dom.spanOrNull(COMPLEMENT_EXPAND_CAP / product) ?: return BuildStatus.SKIPPED
            val values = LongArray(span.size)
            for (k in 0 until span.size) {
                if (!visit()) return BuildStatus.INTERRUPTED
                values[k] = span.valueAt(k)
            }
            doms[c] = values
            product *= values.size
        }

        val stride = LongArray(arity)
        var acc = 1L
        for (c in 0 until arity) {
            stride[c] = acc
            acc *= checkNotNull(doms[c]).size
        }

        val forbiddenPoints = LongHashSet()
        val intervalRows = IntArrayList()
        val nRows = factor.numTuples
        for (r in 0 until nRows) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val base = r * arity
            var point = true
            if (factor.hi != null) {
                for (c in 0 until arity) {
                    if (factor.tuples[base + c] != factor.hi[base + c]) {
                        point = false
                        break
                    }
                }
            }
            if (!point) {
                intervalRows.add(r)
                continue
            }
            var code = 0L
            var inDomain = true
            for (c in 0 until arity) {
                val idx = checkNotNull(doms[c]).binarySearchLong(factor.tuples[base + c])
                if (idx < 0) {
                    inDomain = false
                    break
                }
                code += idx * stride[c]
            }
            if (inDomain) forbiddenPoints.add(code)
        }

        val allowed = LongArrayList()
        var allowedCount = 0
        val combo = LongArray(arity)
        var interrupted = false

        fun matchesInterval(): Boolean {
            val hi = factor.hi ?: return false
            for (ii in 0 until intervalRows.size) {
                if (!visit()) {
                    interrupted = true
                    return false
                }
                val base = intervalRows[ii] * arity
                var all = true
                for (c in 0 until arity) {
                    val v = combo[c]
                    if (v < factor.tuples[base + c] || v > hi[base + c]) {
                        all = false
                        break
                    }
                }
                if (all) return true
            }
            return false
        }

        fun rec(p: Int, code: Long) {
            if (interrupted) return
            if (p == arity) {
                if (!visit()) {
                    interrupted = true
                    return
                }
                if (code !in forbiddenPoints && !matchesInterval() && !interrupted) {
                    for (c in 0 until arity) allowed.add(combo[c])
                    allowedCount++
                }
                return
            }
            val dom = checkNotNull(doms[p])
            val s = stride[p]
            for (idx in dom.indices) {
                if (interrupted) return
                combo[p] = dom[idx]
                rec(p + 1, code + idx * s)
            }
        }

        rec(0, 0L)
        if (interrupted) return BuildStatus.INTERRUPTED
        if (allowedCount == 0) return BuildStatus.INFEASIBLE
        emitted.add(Table(xs = factor.xs, tuples = allowed.toLongArray()))
        return BuildStatus.READY
    }

    private fun buildSparseRegular(
        factor: SparseRegular,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
    ): BuildStatus {
        var maxSym = 0L
        for (k in factor.symbols.indices) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val sym = factor.symbols[k]
            if (sym < 1L || sym > DENSE_REGULAR_CAP) return BuildStatus.SKIPPED
            if (sym > maxSym) maxSym = sym
        }
        val alphabetSize = maxSym.toInt()
        if (alphabetSize <= 0) return BuildStatus.SKIPPED
        val tableCells = factor.numStates.toLong() * alphabetSize.toLong()
        if (tableCells > DENSE_REGULAR_CAP) return BuildStatus.SKIPPED
        val table = LongArray(tableCells.toInt())
        for (k in factor.symbols.indices) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val cell = (factor.srcStates[k] - 1) * alphabetSize + (factor.symbols[k].toInt() - 1)
            table[cell] = factor.dstStates[k].toLong()
        }
        emitted.add(
            Regular(
                seq = factor.seq,
                numStates = factor.numStates,
                alphabetSize = alphabetSize,
                transitions = table,
                q0 = factor.q0,
                accepting = factor.accepting,
            ),
        )
        return BuildStatus.READY
    }

    private const val EXPANSION_WORK_WEIGHT = 4L
    private const val MAX_EXPANDED_BINS = 64
    private const val COMPLEMENT_EXPAND_CAP = 65_536L
    private const val DENSE_REGULAR_CAP = 65_536L
}
