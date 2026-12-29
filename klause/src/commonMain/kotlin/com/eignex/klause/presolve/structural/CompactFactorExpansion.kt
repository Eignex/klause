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
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.COMPACT_EXPANSION_WORK_WEIGHT
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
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

// Budgeted optional lowering of compact XCSP3 factors (BinPacking, ConflictTable, SparseRegular) onto
// stronger presolve/search encodings when candidate sizes are narrow. Construction runs off-matrix under
// PresolveScan so interruption or oversized expansions leave the matrix and source Problem untouched.
internal object CompactFactorExpansion {

    private enum class BuildStatus { READY, INFEASIBLE, SKIPPED, INTERRUPTED }

    fun expandOnMatrix(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Factor,
        scan: PresolveScan,
    ): ExpansionOutcome {
        val tuning = matrix.tuning
        val expansion = FactorExpansion(matrix, slot, scan, COMPACT_EXPANSION_WORK_WEIGHT)
        val emitted = expansion.emitted
        val status = when (factor) {
            is BinPacking -> buildBinPacking(matrix, factor, emitted, expansion::visit, expansion::freshBool)
            is ConflictTable -> buildConflictTable(matrix, factor, emitted, expansion::visit)
            is SparseRegular -> buildSparseRegular(factor, tuning.compactExpansionTableCap, emitted, expansion::visit)
            else -> BuildStatus.SKIPPED
        }
        when (status) {
            BuildStatus.SKIPPED -> return ExpansionOutcome.SKIPPED
            BuildStatus.INTERRUPTED -> return ExpansionOutcome.INTERRUPTED
            BuildStatus.INFEASIBLE -> {
                val commitWork = 2L + factor.boolVars.size + factor.intVars.size
                if (!scan.fitsPresolveWork(commitWork) || scan.isCancelled()) return ExpansionOutcome.INTERRUPTED
                matrix.tombstone(slot, scan)
                matrix.markInfeasible()
                return ExpansionOutcome.EXPANDED
            }
            BuildStatus.READY -> Unit
        }
        if (scan.isCancelled()) return ExpansionOutcome.INTERRUPTED

        return expansion.commit(factor) { rep ->
            val extra = if (rep is PseudoBoolean) rep.literals.size.toLong() else 0L
            4L + 3L * (rep.boolVars.size + rep.intVars.size) + extra
        }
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

        val maxExpandedBins = matrix.tuning.maxExpandedBins
        val varDomains = arrayOfNulls<LongArray>(activeVars.size)
        val binCounts = MutableLongIntMap()
        val candidateBins = LongArrayList()
        for (idx in 0 until activeVars.size) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val dom = matrix.columns.closedIntDomainOrNull(activeVars[idx]) ?: return BuildStatus.SKIPPED
            val span = dom.spanOrNull(maxExpandedBins.toLong()) ?: return BuildStatus.SKIPPED
            val values = LongArray(span.size)
            var k = 0
            span.forEachValue { b ->
                if (!visit()) return BuildStatus.INTERRUPTED
                values[k++] = b
                val prevCount = binCounts.getOrDefault(b, 0)
                if (prevCount == 0) {
                    if (candidateBins.size >= maxExpandedBins) return BuildStatus.SKIPPED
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun buildConflictTable(
        matrix: PresolveMatrix,
        factor: ConflictTable,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
    ): BuildStatus {
        val tableCap = matrix.tuning.compactExpansionTableCap
        if (tableCap <= 0L) return BuildStatus.SKIPPED
        val cellCap = minOf(tableCap, Int.MAX_VALUE.toLong())
        val arity = factor.arity
        val fixedValues = LongArray(arity)
        val isFixed = BooleanArray(arity)
        val varyingCols = IntArrayList()
        val varyingDoms = ArrayList<LongArray>()
        var product = 1L
        for (c in 0 until arity) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val dom = matrix.columns.closedIntDomainOrNull(factor.xs[c]) ?: return BuildStatus.SKIPPED
            if (dom.min == dom.max) {
                isFixed[c] = true
                fixedValues[c] = dom.min
                continue
            }
            val nextVarying = varyingCols.size + 1
            val maxSpan = (cellCap / nextVarying) / product
            val span = dom.spanOrNull(maxSpan) ?: return BuildStatus.SKIPPED
            val values = LongArray(span.size)
            var k = 0
            span.forEachValue { value ->
                if (!visit()) return BuildStatus.INTERRUPTED
                values[k++] = value
            }
            varyingCols.add(c)
            varyingDoms.add(values)
            product *= values.size
        }

        val varyingCount = varyingCols.size
        val nRows = factor.numTuples
        val hi = factor.hi

        if (varyingCount == 0) {
            for (r in 0 until nRows) {
                val base = r * arity
                var matches = true
                for (c in 0 until arity) {
                    if (!visit()) return BuildStatus.INTERRUPTED
                    val fv = fixedValues[c]
                    val loVal = factor.tuples[base + c]
                    val hiVal = hi?.get(base + c) ?: loVal
                    if (fv < loVal || fv > hiVal) {
                        matches = false
                        break
                    }
                }
                if (matches) return BuildStatus.INFEASIBLE
            }
            return BuildStatus.READY
        }

        val stride = LongArray(varyingCount)
        var acc = 1L
        for (vc in varyingCount - 1 downTo 0) {
            stride[vc] = acc
            acc *= varyingDoms[vc].size
        }

        val forbiddenPoints = LongHashSet()
        val intervalRows = IntArrayList()
        for (r in 0 until nRows) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val base = r * arity
            var matchesFixed = true
            for (c in 0 until arity) {
                if (!isFixed[c]) continue
                if (!visit()) return BuildStatus.INTERRUPTED
                val fv = fixedValues[c]
                val loVal = factor.tuples[base + c]
                val hiVal = hi?.get(base + c) ?: loVal
                if (fv < loVal || fv > hiVal) {
                    matchesFixed = false
                    break
                }
            }
            if (!matchesFixed) continue

            var point = true
            var feasible = true
            for (vc in 0 until varyingCount) {
                if (!visit()) return BuildStatus.INTERRUPTED
                val c = varyingCols[vc]
                val loVal = factor.tuples[base + c]
                val hiVal = hi?.get(base + c) ?: loVal
                val dom = varyingDoms[vc]
                if (hiVal < dom[0] || loVal > dom[dom.lastIndex]) {
                    feasible = false
                    break
                }
                if (loVal != hiVal) point = false
            }
            if (!feasible) continue
            if (!point) {
                intervalRows.add(r)
                continue
            }
            var code = 0L
            var inDomain = true
            for (vc in 0 until varyingCount) {
                val c = varyingCols[vc]
                val idx = varyingDoms[vc].binarySearchLong(factor.tuples[base + c])
                if (idx < 0) {
                    inDomain = false
                    break
                }
                code += idx * stride[vc]
            }
            if (inDomain) forbiddenPoints.add(code)
        }

        if (forbiddenPoints.isEmpty() && intervalRows.isEmpty()) return BuildStatus.READY
        if (intervalRows.isEmpty() && forbiddenPoints.size.toLong() == product) return BuildStatus.INFEASIBLE

        val maxAllowedRows = (product - forbiddenPoints.size).toInt()
        val buffer = LongArray(maxAllowedRows * varyingCount)
        var writePos = 0
        val indices = IntArray(varyingCount)
        val combo = LongArray(varyingCount) { varyingDoms[it][0] }
        var interrupted = false

        fun matchesInterval(): Boolean {
            val upper = hi ?: return false
            for (ii in 0 until intervalRows.size) {
                if (!visit()) {
                    interrupted = true
                    return false
                }
                val base = intervalRows[ii] * arity
                var all = true
                for (vc in 0 until varyingCount) {
                    val c = varyingCols[vc]
                    val v = combo[vc]
                    if (v < factor.tuples[base + c] || v > upper[base + c]) {
                        all = false
                        break
                    }
                }
                if (all) return true
            }
            return false
        }

        for (code in 0L until product) {
            if (!visit()) return BuildStatus.INTERRUPTED
            if (code !in forbiddenPoints && !matchesInterval()) {
                if (interrupted) return BuildStatus.INTERRUPTED
                for (vc in 0 until varyingCount) buffer[writePos++] = combo[vc]
            } else if (interrupted) {
                return BuildStatus.INTERRUPTED
            }
            var p = varyingCount - 1
            while (p >= 0) {
                val nextIdx = indices[p] + 1
                if (nextIdx < varyingDoms[p].size) {
                    indices[p] = nextIdx
                    combo[p] = varyingDoms[p][nextIdx]
                    break
                }
                indices[p] = 0
                combo[p] = varyingDoms[p][0]
                p--
            }
        }

        if (writePos == 0) return BuildStatus.INFEASIBLE
        val tuples = if (writePos == buffer.size) buffer else buffer.copyOf(writePos)
        val varyingXs = IntArray(varyingCount) { factor.xs[varyingCols[it]] }
        emitted.add(Table(xs = varyingXs, tuples = tuples))
        return BuildStatus.READY
    }

    private fun buildSparseRegular(
        factor: SparseRegular,
        tableCap: Long,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
    ): BuildStatus {
        var maxSym = 0L
        for (k in factor.symbols.indices) {
            if (!visit()) return BuildStatus.INTERRUPTED
            val sym = factor.symbols[k]
            if (sym < 1L || sym > tableCap) return BuildStatus.SKIPPED
            if (sym > maxSym) maxSym = sym
        }
        val alphabetSize = maxSym.toInt()
        if (alphabetSize <= 0) return BuildStatus.SKIPPED
        val tableCells = factor.numStates.toLong() * alphabetSize.toLong()
        if (tableCells > tableCap) return BuildStatus.SKIPPED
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
}
