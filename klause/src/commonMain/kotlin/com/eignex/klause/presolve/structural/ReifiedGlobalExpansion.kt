package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.fitsPresolveWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd

// Budgeted full-width decomposition of compact reified globals on PresolveMatrix. Construction runs off-matrix
// under PresolveScan so interruption leaves the matrix and source Problem completely unchanged.
internal object ReifiedGlobalExpansion {

    enum class Outcome { EXPANDED, SKIPPED, INTERRUPTED }

    fun expandOnMatrix(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Reified,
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

        fun resetToUnit(auxBoolVar: Int, positive: Boolean) {
            emitted.clear()
            nextBool = sourceBoolVars
            emitted.add(Clause(intArrayOf(Lit.make(auxBoolVar, positive))))
        }

        fun emitTseitinAnd(lits: IntArray): Int {
            if (lits.size == 1) return lits[0]
            val out = Lit.make(freshBool(), true)
            val negOut = Lit.negate(out)
            val allNeg = IntArray(lits.size + 1)
            allNeg[0] = out
            for (i in lits.indices) {
                emitted.add(Clause(intArrayOf(negOut, lits[i])))
                allNeg[i + 1] = Lit.negate(lits[i])
            }
            emitted.add(Clause(allNeg))
            return out
        }

        fun emitTseitinOr(lits: IntArray): Int {
            if (lits.size == 1) return lits[0]
            val out = Lit.make(freshBool(), true)
            val negOut = Lit.negate(out)
            val allPos = IntArray(lits.size + 1)
            allPos[0] = negOut
            for (i in lits.indices) {
                emitted.add(Clause(intArrayOf(out, Lit.negate(lits[i]))))
                allPos[i + 1] = lits[i]
            }
            emitted.add(Clause(allPos))
            return out
        }

        fun emitEquivAnd(auxBoolVar: Int, conjuncts: IntArray) {
            val aux = Lit.make(auxBoolVar, true)
            val negAux = Lit.negate(aux)
            val allNeg = IntArray(conjuncts.size + 1)
            allNeg[0] = aux
            for (i in conjuncts.indices) {
                emitted.add(Clause(intArrayOf(negAux, conjuncts[i])))
                allNeg[i + 1] = Lit.negate(conjuncts[i])
            }
            emitted.add(Clause(allNeg))
        }

        val body = factor.body
        val completed = when {
            body is NValue -> buildReifiedNValue(
                matrix, factor.auxBoolVar, body, emitted, ::visit, ::freshBool, ::emitTseitinAnd,
            )
            body is Cumulative && body.durationVars.isEmpty() && body.resourceVars.isEmpty() && body.capacityVar < 0 ->
                buildReifiedCumulative(
                    matrix, factor.auxBoolVar, body, emitted, ::visit, ::freshBool, ::emitTseitinAnd, ::emitTseitinOr,
                    ::emitEquivAnd, ::resetToUnit,
                )
            matrix.columns.boolValueOrNull(factor.auxBoolVar) == true -> {
                if (!visit()) return Outcome.INTERRUPTED
                emitted.add(body)
                true
            }
            else -> return Outcome.SKIPPED
        }
        if (!completed || scan.isCancelled()) return Outcome.INTERRUPTED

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
                "reserved reified global expansion commit work unexpectedly exhausted during ingestion"
            }
        }
        if (addedBools > 0) matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
        return Outcome.EXPANDED
    }

    private fun estimateCommitWork(original: Factor, addedBools: Int, emitted: List<Factor>): Long {
        var work = addedBools.toLong()
        work = saturatedAdd(work, 2L + original.boolVars.size + original.intVars.size)
        for (rep in emitted) {
            val extraClause = if (rep is Clause) rep.literals.size.toLong() else 0L
            val perFactor = 4L + 2L * (rep.boolVars.size + rep.intVars.size) + extraClause
            work = saturatedAdd(work, perFactor)
        }
        return work
    }

    // Pairwise first-occurrence encoding: `first_i ↔ p_i ∧ (x_i ∉ except) ∧ ∀ j < i: (¬p_j ∨ x_j ≠ x_i)`.
    // Counts distinct present values over full 64-bit integer columns with zero domain enumeration.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun buildReifiedNValue(
        matrix: PresolveMatrix,
        auxBoolVar: Int,
        factor: NValue,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
        freshBool: () -> Int,
        emitTseitinAnd: (IntArray) -> Int,
    ): Boolean {
        if (matrix.columns.boolValueOrNull(auxBoolVar) == true) {
            if (!visit()) return false
            emitted.add(factor)
            return true
        }
        val exceptSorted = if (factor.exceptSet.isEmpty()) {
            LongArray(0)
        } else {
            factor.exceptSet.copyOf().also { it.sort() }
        }
        val k = factor.xs.size
        val hasPresents = factor.presents.isNotEmpty()
        val firstLits = IntArrayList(k)
        for (i in 0 until k) {
            if (!visit()) return false
            val xi = factor.xs[i]
            val conjuncts = IntArrayList()
            if (hasPresents) conjuncts.add(factor.presents[i])
            for (excluded in exceptSorted) {
                if (!visit()) return false
                val eqEx = freshBool()
                emitted.add(
                    Linear.reified(Lit.make(eqEx, true), longArrayOf(1L), intArrayOf(xi), LinearOp.EQ, excluded),
                )
                conjuncts.add(Lit.make(eqEx, false))
            }
            var duplicateUnconditional = false
            for (j in 0 until i) {
                if (!visit()) return false
                val xj = factor.xs[j]
                if (xj == xi) {
                    if (!hasPresents) {
                        duplicateUnconditional = true
                        break
                    }
                    conjuncts.add(Lit.negate(factor.presents[j]))
                } else {
                    val eq = freshBool()
                    val eqLit = Lit.make(eq, true)
                    emitted.add(Linear.reified(eqLit, longArrayOf(1L, -1L), intArrayOf(xj, xi), LinearOp.EQ, 0L))
                    if (hasPresents) {
                        val both = emitTseitinAnd(intArrayOf(factor.presents[j], eqLit))
                        conjuncts.add(Lit.negate(both))
                    } else {
                        conjuncts.add(Lit.negate(eqLit))
                    }
                }
            }
            if (duplicateUnconditional) continue
            if (conjuncts.isEmpty()) {
                val alwaysTrue = freshBool()
                emitted.add(Clause(intArrayOf(Lit.make(alwaysTrue, true))))
                firstLits.add(Lit.make(alwaysTrue, true))
            } else {
                firstLits.add(emitTseitinAnd(conjuncts.toIntArray()))
            }
        }
        if (!visit()) return false
        val op = when (factor.mode) {
            NValue.Mode.Eq -> LinearOp.EQ
            NValue.Mode.AtLeast -> LinearOp.GE // count - n >= 0  <=>  n <= count
            NValue.Mode.AtMost -> LinearOp.LE // count - n <= 0  <=>  n >= count
        }
        val auxLit = Lit.make(auxBoolVar, true)
        if (firstLits.isEmpty()) {
            emitted.add(Linear.reified(auxLit, longArrayOf(-1L), intArrayOf(factor.n), op, 0L))
            return true
        }
        val refs = IntArray(firstLits.size + 1)
        val coeffs = ArrayList<BigFraction>(firstLits.size + 1)
        for (idx in 0 until firstLits.size) {
            refs[idx] = Term.ofLit(firstLits[idx])
            coeffs.add(BigFraction.ONE)
        }
        refs[firstLits.size] = Term.ofIntVar(factor.n)
        coeffs.add(BigFraction.MINUS_ONE)
        emitted.add(
            Linear.exact(
                refs = refs,
                coefficients = coeffs,
                op = op,
                rhs = BigFraction.ZERO,
                reification = Linear.Reification.EQUIVALENT,
                activatorLit = auxLit,
            ),
        )
        return true
    }

    // Task-start-event overlap encoding: cumulative holds iff at every active present task i's start s_i,
    // `r_i + Σ_{j != i} r_j · [p_j ∧ s_j ≤ s_i ∧ s_i - s_j ≤ d_j - 1] ≤ capacity`. Zero horizon enumeration
    // and zero `s_j + d_j` wraparound even when starts reach `Long.MAX_VALUE`.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun buildReifiedCumulative(
        matrix: PresolveMatrix,
        auxBoolVar: Int,
        factor: Cumulative,
        emitted: MutableList<Factor>,
        visit: () -> Boolean,
        freshBool: () -> Int,
        emitTseitinAnd: (IntArray) -> Int,
        emitTseitinOr: (IntArray) -> Int,
        emitEquivAnd: (Int, IntArray) -> Unit,
        resetToUnit: (Int, Boolean) -> Unit,
    ): Boolean {
        if (matrix.columns.boolValueOrNull(auxBoolVar) == true && canDowngradeToCumulative(matrix, factor)) {
            if (!visit()) return false
            emitted.add(factor)
            return true
        }
        val active = IntArrayList()
        for (i in factor.starts.indices) {
            if (!visit()) return false
            if (factor.durations[i] > 0L && factor.resources[i] > 0L) active.add(i)
        }
        if (active.isEmpty()) {
            resetToUnit(auxBoolVar, true)
            return true
        }
        val hasPresents = factor.presents.isNotEmpty()
        val okLits = IntArrayList(active.size)
        for (ai in 0 until active.size) {
            val i = active[ai]
            if (!visit()) return false
            val ri = factor.resources[i]
            if (ri > factor.capacity) {
                if (!hasPresents) {
                    resetToUnit(auxBoolVar, false)
                    return true
                }
                okLits.add(Lit.negate(factor.presents[i]))
                continue
            }
            var fixedLoad = bigIntOf(ri)
            val otherLits = IntArrayList()
            val otherWeights = ArrayList<BigInt>()
            var otherWeightSum = BIG_ZERO
            for (aj in 0 until active.size) {
                if (aj == ai) continue
                if (!visit()) return false
                val j = active[aj]
                val rj = bigIntOf(factor.resources[j])
                if (factor.starts[j] == factor.starts[i]) {
                    if (!hasPresents) {
                        fixedLoad += rj
                    } else {
                        otherLits.add(factor.presents[j])
                        otherWeights.add(rj)
                        otherWeightSum += rj
                    }
                    continue
                }
                val leStart = Lit.make(freshBool(), true)
                emitted.add(
                    Linear.reified(
                        leStart, longArrayOf(1L, -1L), intArrayOf(factor.starts[j], factor.starts[i]), LinearOp.LE, 0L,
                    ),
                )
                val leEnd = Lit.make(freshBool(), true)
                emitted.add(
                    Linear.reified(
                        leEnd,
                        longArrayOf(1L, -1L),
                        intArrayOf(factor.starts[i], factor.starts[j]),
                        LinearOp.LE,
                        factor.durations[j] - 1L,
                    ),
                )
                val ov = if (hasPresents) {
                    emitTseitinAnd(intArrayOf(factor.presents[j], leStart, leEnd))
                } else {
                    emitTseitinAnd(intArrayOf(leStart, leEnd))
                }
                otherLits.add(ov)
                otherWeights.add(rj)
                otherWeightSum += rj
            }
            val remaining = bigIntOf(factor.capacity) - fixedLoad
            if (remaining < BIG_ZERO) {
                if (!hasPresents) {
                    resetToUnit(auxBoolVar, false)
                    return true
                }
                okLits.add(Lit.negate(factor.presents[i]))
            } else if (otherWeightSum > remaining) {
                val within = freshBool()
                emitted.add(
                    ReifiedPseudoBoolean(
                        within,
                        otherWeights.toTypedArray(),
                        otherLits.toIntArray(),
                        PbOp.LE,
                        remaining,
                    ),
                )
                val withinLit = Lit.make(within, true)
                val ok = if (hasPresents) {
                    emitTseitinOr(intArrayOf(Lit.negate(factor.presents[i]), withinLit))
                } else {
                    withinLit
                }
                okLits.add(ok)
            }
        }
        if (okLits.isEmpty()) {
            resetToUnit(auxBoolVar, true)
        } else {
            emitEquivAnd(auxBoolVar, okLits.toIntArray())
        }
        return true
    }

    // Only downgrade to native Cumulative when total task energy (bounding both instantaneous usage
    // and time-integrated overage) and end times stay inside signed Long.
    private fun canDowngradeToCumulative(matrix: PresolveMatrix, factor: Cumulative): Boolean {
        var totalEnergy = 0L
        for (i in factor.starts.indices) {
            val d = factor.durations[i]
            val r = factor.resources[i]
            if (d <= 0L || r <= 0L) continue
            if (r > Long.MAX_VALUE / d) return false
            val energy = d * r
            if (energy > Long.MAX_VALUE - totalEnergy) return false
            totalEnergy += energy
            val v = factor.starts[i]
            if (!matrix.columns.hasIntUpper(v) || matrix.columns.intUpper(v) > Long.MAX_VALUE - d) return false
        }
        return true
    }

    private const val EXPANSION_WORK_WEIGHT = 10L
}
