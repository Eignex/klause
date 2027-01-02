package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.intdomain.boundRestrictionWork
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

@InternalKlauseApi
class SymmetryBreakingResult(
    val pass: MatrixPassResult,
    val clippedValueSets: Map<Int, IntDomain> = emptyMap(),
    val postedClausalSymmetry: Boolean = false,
) {
    val changed get() = pass.changed
    val infeasible get() = pass.infeasible
    val interrupted get() = pass.interrupted

    internal companion object {
        val UNCHANGED = SymmetryBreakingResult(MatrixPassResult.UNCHANGED)
        val INTERRUPTED = SymmetryBreakingResult(MatrixPassResult.INTERRUPTED)
    }
}

@InternalKlauseApi
object SymmetryBreaking {

    // Each generator is its integer image and its Boolean image.
    private class DiscoveredSymmetries(
        val generators: List<Pair<IntArray, IntArray>>,
        val intSwaps: List<Pair<Int, Int>>,
        val boolSwaps: List<Pair<Int, Int>>,
    ) {
        companion object {
            val EMPTY = DiscoveredSymmetries(emptyList(), emptyList(), emptyList())
        }
    }

    fun sourceExaminesOnMatrix(matrix: PresolveMatrix): Boolean =
        (matrix.numBoolVars > 0 || matrix.numIntVars > 0) &&
            (matrix.numRealVars > 0 || (0 until matrix.numIntVars).any { !matrix.columns.isIntClosed(it) })

    private class SymmetryPlan(
        val factors: List<Factor>,
        val addedBools: Int = 0,
        val postedClausalSymmetry: Boolean = false,
    )

    // Runs symmetry breaking (ordinary or objective-preserving) directly over PresolveMatrix, reading
    // active columns from matrix.occurrences and column state from matrix.columns, and ingesting newly
    // posted symmetry-breaking factors directly into the matrix without invalidating the session.
    @Suppress("LongParameterList")
    fun breakOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        isFinite: Boolean,
        objectiveIntVars: Set<Int> = emptySet(),
        objectiveBoolVars: Set<Int> = emptySet(),
        objectiveRealVars: Set<Int> = emptySet(),
        objective: LinearObjective? = null,
        useObjectiveSymmetry: Boolean = false,
        solutionSetSensitive: Boolean = false,
        modelBreaksSymmetry: Boolean = false,
        alreadyBroken: Boolean = false,
        control: ExecutionControl = ExecutionControl.Never,
    ): SymmetryBreakingResult {
        val empty = solutionSetSensitive || (useObjectiveSymmetry && modelBreaksSymmetry) ||
            (matrix.numIntVars == 0 && matrix.numBoolVars == 0)
        matrix.resultWithoutPass(cursor, control, empty, bools = true, ints = true, reals = true)
            ?.let { return SymmetryBreakingResult(it) }

        if (!isFinite && !sourceExaminesOnMatrix(matrix)) {
            matrix.syncCursor(cursor)
            return SymmetryBreakingResult.UNCHANGED
        }

        // One-shot guard: if a SymmetryHandling factor is already live or clausal lex-leader clauses
        // were already posted in this presolve session, skip.
        if (alreadyBroken) {
            matrix.syncCursor(cursor)
            return SymmetryBreakingResult.UNCHANGED
        }
        for (slot in 0 until matrix.slotCount) {
            if (matrix.isNonLinear(slot) && matrix.factorOrNull(slot) is SymmetryHandling) {
                matrix.syncCursor(cursor)
                return SymmetryBreakingResult.UNCHANGED
            }
        }

        val scan = PresolveScan(control)
        return scan.use {
            breakOnMatrixWithScan(
                matrix = matrix,
                cursor = cursor,
                isFinite = isFinite,
                objectiveIntVars = objectiveIntVars,
                objectiveBoolVars = objectiveBoolVars,
                objectiveRealVars = objectiveRealVars,
                objective = objective,
                useObjectiveSymmetry = useObjectiveSymmetry,
                control = scan,
            )
        }
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun breakOnMatrixWithScan(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        isFinite: Boolean,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        objectiveRealVars: Set<Int>,
        objective: LinearObjective?,
        useObjectiveSymmetry: Boolean,
        control: PresolveScan,
    ): SymmetryBreakingResult {
        // Build lightweight live-factor snapshot reusing unmodified factors/origins directly.
        val liveFactors = ArrayList<Factor>(matrix.liveSlotCount)
        var roundWork = 0L
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            control.charge(1L)
            if ((slot and SYMMETRY_SCAN_POLL_MASK) == 0 && control()) {
                return SymmetryBreakingResult.INTERRUPTED
            }
            val f = matrix.factorOrNull(slot) ?: matrix.originOrNull(slot)
            val emitted = if (f != null) listOf(f)
            else PresolveMatrixCodec.materializeRow(matrix.rowOrNull(slot) ?: continue)
            liveFactors.addAll(emitted)
            roundWork = saturatedAdd(roundWork, portHashRoundWork(emitted))
            if (!control.fitsPresolveWork(roundWork)) {
                return SymmetryBreakingResult.INTERRUPTED
            }
        }

        val view = matrix.source.copy(
            numBoolVars = matrix.numBoolVars,
            factors = liveFactors.toTypedArray(),
            impliedFactorMask = null,
            realLower = matrix.currentRealLower(),
            realUpper = matrix.currentRealUpper(),
        )

        if (control.stoppedAfter(matrix.numIntVars.toLong() + matrix.numBoolVars + matrix.numRealVars)) {
            return SymmetryBreakingResult.INTERRUPTED
        }
        val active = SymmetryColumns(matrix)

        val plan: SymmetryPlan
        var clips: Map<Int, IntDomain> = emptyMap()
        if (!isFinite) {
            val clipped = captureSourceMatrixClips(matrix, active, control)
                ?: return SymmetryBreakingResult(
                    MatrixPassResult(changed = false, infeasible = matrix.infeasible, interrupted = true),
                )
            if (matrix.infeasible) {
                matrix.syncCursor(cursor)
                return SymmetryBreakingResult(MatrixPassResult.REFUTED)
            }
            val held = active.held(objectiveIntVars, objectiveBoolVars, objectiveRealVars)
            val added = ArrayList<Factor>()
            if (view.numRealVars == 0) {
                added.addAll(transpositionOrders(view, active, matrix.columns, held, control))
            } else {
                // Coupled discrete-real symmetries move reals alongside discrete columns; emit only scalar
                // orders so open and polynomial routes never receive propagator-only SymmetryHandling factors.
                val discovered = findGenerators(view, active, matrix.columns, held, control, objective = null)
                added.addAll(scalarTotalOrders(view, discovered, held, objective = null, control))
            }
            added.addAll(breakValueSymmetry(view, active, held.ints, control, chainPrecedence = false))
            plan = SymmetryPlan(added)
            if (plan.factors.isNotEmpty() && clipped.isNotEmpty()) {
                val work = matrix.numIntVars.toLong()
                val remaining = control.admission?.quotaAvailable
                if (remaining != null && work > remaining) {
                    control.presolveBudget()?.activeInvocation?.interrupted = true
                    return SymmetryBreakingResult.INTERRUPTED
                }
                if (control.stoppedAfter(work)) {
                    return SymmetryBreakingResult.INTERRUPTED
                }
                clips = clipped
            }
        } else {
            val obj = objective?.takeIf { useObjectiveSymmetry && it.realCoefficientValues.all(Double::isFinite) }
            if (obj != null) {
                val ints = obj.intCoefficientValues
                val bools = obj.boolWeightValues
                val reals = obj.realCoefficientValues
                if (control.stoppedAfter(ints.size.toLong() + bools.size + reals.size)) {
                    return SymmetryBreakingResult.INTERRUPTED
                }
                val objInts = ints.indices.filter { ints[it] != 0L }.toSet()
                val objBools = bools.indices.filter { bools[it] != 0L }.toSet()
                val objReals = reals.indices.filter { reals[it] != 0.0 }.toSet()
                plan = breakingsWithActive(view, active, matrix.columns, objInts, objBools, objReals, control, obj)
            } else {
                plan = breakingsWithActive(
                    view, active, matrix.columns, objectiveIntVars, objectiveBoolVars, objectiveRealVars, control, null,
                )
            }
        }

        val extra = plan.factors
        if (extra.isEmpty()) {
            val wasInterrupted = control.stopped || control()
            if (!wasInterrupted) matrix.syncCursor(cursor)
            return if (wasInterrupted) SymmetryBreakingResult.INTERRUPTED else SymmetryBreakingResult.UNCHANGED
        }

        val sourceBoolVars = matrix.numBoolVars
        val columnWork = if (plan.addedBools > 0) {
            saturatedAdd(sourceBoolVars.toLong(), plan.addedBools.toLong())
        } else {
            0L
        }
        val ingestWork = PresolveMatrixCodec.replacementWork(extra, columnWork)
        if (!control.fitsOrStop(ingestWork)) {
            return SymmetryBreakingResult.INTERRUPTED
        }
        if (plan.addedBools > 0) {
            if (!matrix.tryAppendBoolColumns(plan.addedBools, control)) {
                return SymmetryBreakingResult.INTERRUPTED
            }
            matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
        }
        PresolveMatrixCodec.ingestReservedFactors(matrix, extra, isImplied = false, scan = control)
        matrix.syncCursor(cursor)
        return SymmetryBreakingResult(
            MatrixPassResult(changed = true, infeasible = matrix.infeasible),
            clips,
            postedClausalSymmetry = plan.postedClausalSymmetry,
        )
    }

    private fun portHashRoundWork(factors: List<Factor>): Long {
        var total = 0L
        for (f in factors) {
            val degree = f.symmetryDegree()
            val factorWork = saturatedMul(
                saturatedMul(degree, f.symmetryKeyWeight(degree)),
                f.symmetryPortHashWeight(),
            )
            total = saturatedAdd(total, factorWork)
        }
        return total
    }

    @Suppress("LongParameterList")
    private fun breakingsWithActive(
        problem: Problem,
        active: SymmetryColumns,
        matrixColumns: MatrixColumns,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        objectiveRealVars: Set<Int>,
        cancellation: PresolveScan,
        objective: LinearObjective?,
    ): SymmetryPlan {
        val held = active.held(objectiveIntVars, objectiveBoolVars, objectiveRealVars)
        val variableHeld = if (objective == null) held else active.held(emptySet(), emptySet(), emptySet())
        val discovered = findGenerators(problem, active, matrixColumns, variableHeld, cancellation, objective)
        val scalarLex = scalarTotalOrders(problem, discovered, variableHeld, objective, cancellation)
        val valuePins = breakValueSymmetry(problem, active, held.ints, cancellation, chainPrecedence = true)
        val extra = ArrayList<Factor>()
        val order = objective?.let { lexOrderForObjective(problem, it) }
        if (problem.isClausal()) {
            // Keep pure-clausal models on the native SAT and clausal local-search lane by encoding composite
            // Boolean lex-leader constraints as clauses instead of posting a propagator-only SymmetryHandling factor.
            extra.addAll(scalarLex)
            var reservedWork = 0L
            for (f in scalarLex) reservedWork = saturatedAdd(reservedWork, 1L + f.symmetryDegree())
            val addedBools = emitClausalLexLeaderClauses(
                problem.numBoolVars,
                discovered.generators,
                order,
                reservedWork,
                cancellation,
                extra,
            )
            return SymmetryPlan(
                factors = extra,
                addedBools = addedBools,
                postedClausalSymmetry = extra.size > scalarLex.size,
            )
        }
        val handlingInput = extractChannelSwapOrders(
            problem, matrixColumns, discovered.generators, order, cancellation, extra,
        )
        val handlingGenerators = symmetryHandlingGenerators(problem, discovered, handlingInput)
        if (handlingGenerators.isNotEmpty()) {
            extra.add(SymmetryHandling(handlingGenerators, order))
        }
        extra.addAll(scalarLex)
        extra.addAll(valuePins)
        return SymmetryPlan(extra)
    }

    private fun lexOrderForObjective(problem: Problem, objective: LinearObjective): IntArray {
        val nInt = problem.numIntVars
        return (0 until nInt + problem.numBoolVars).sortedBy { v ->
            val coefficient = if (v < nInt) objective.intCoefficientValues.getOrElse(v) { 0L }
            else objective.boolWeightValues.getOrElse(v - nInt) { 0L }
            coefficient == 0L
        }.toIntArray()
    }

    // Encodes `V ≤lex σ(V)` for each composite Boolean generator in CNF using functional prefix-equality
    // auxiliaries (`y_i ↔ ∧_{j<i} (a_j = b_j)`), preserving a bijection with lex-leader assignments.
    // The highest-rank element of each cycle is implied equal whenever all earlier positions tie and is omitted.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun emitClausalLexLeaderClauses(
        nBool: Int,
        generators: List<Pair<IntArray, IntArray>>,
        order: IntArray?,
        initialReservedWork: Long,
        cancellation: PresolveScan,
        out: MutableList<Factor>,
    ): Int {
        if (generators.isEmpty() || nBool == 0 || cancellation()) return 0
        val rank = order?.let { ord ->
            IntArray(nBool).also { r -> for (pos in ord.indices) r[ord[pos]] = pos }
        }
        val visited = GenerationMarks(nBool)
        val skipLast = GenerationMarks(nBool)
        val left = IntArrayList()
        val right = IntArrayList()
        var addedBools = 0
        var reservedWork = initialReservedWork
        for ((_, perm) in generators) {
            if (cancellation()) break
            // Sole Boolean transpositions are already broken completely by `scalarTotalOrders`.
            if (soleTransposition(perm) != null) continue
            if (!cancellation.fitsOrStop(saturatedAdd(reservedWork, nBool.toLong()))) break
            cancellation.charge(nBool.toLong())
            visited.clear()
            skipLast.clear()
            for (v in 0 until nBool) {
                if (!visited.add(v)) continue
                var cur = perm[v]
                if (cur == v) continue
                var maxVar = v
                var maxRank = if (rank == null) v else rank[v]
                while (visited.add(cur)) {
                    val r = if (rank == null) cur else rank[cur]
                    if (r > maxRank) {
                        maxRank = r
                        maxVar = cur
                    }
                    cur = perm[cur]
                }
                skipLast.add(maxVar)
            }
            left.clear()
            right.clear()
            for (pos in 0 until nBool) {
                val v = if (order == null) pos else order[pos]
                val img = perm[v]
                if (img != v && !skipLast.contains(v)) {
                    left.add(v)
                    right.add(img)
                }
            }
            val m = left.size
            if (m == 0) continue
            val stepAux = if (m >= 3) m - 2 else 0
            val appendDelta = if (addedBools == 0 && stepAux > 0) {
                saturatedAdd(nBool.toLong(), stepAux.toLong())
            } else {
                stepAux.toLong()
            }
            val stepWork = saturatedAdd(appendDelta, clausalLexIngestWork(left, right))
            val totalWork = saturatedAdd(reservedWork, stepWork)
            if (!cancellation.fitsOrStop(totalWork)) break
            emitClausalLexChain(left, right, nBool + addedBools, out)
            addedBools += stepAux
            reservedWork = totalWork
        }
        return addedBools
    }

    private fun clausalLexIngestWork(left: IntArrayList, right: IntArrayList): Long {
        val m = left.size
        if (m == 1) return 3L
        if (m == 2) {
            var work = 3L
            if (right[0] != left[1]) work += 4L
            if (left[0] != right[1]) work += 4L
            return work
        }
        // i = 0 emits three 2-clauses (3 work each) and one 3-clause (4 work) = 13.
        // Each interior step emits four 3-clauses (4 work each) and one 2-clause (3 work) = 19.
        // Final pair emits one 3-clause (4 work) and up to two 4-clauses (5 work each).
        var work = saturatedAdd(13L, saturatedMul(19L, (m - 3).toLong()))
        work = saturatedAdd(work, 4L)
        if (right[m - 2] != left[m - 1]) work = saturatedAdd(work, 5L)
        if (left[m - 2] != right[m - 1]) work = saturatedAdd(work, 5L)
        return work
    }

    @Suppress("LongMethod")
    private fun emitClausalLexChain(
        left: IntArrayList,
        right: IntArrayList,
        firstAux: Int,
        out: MutableList<Factor>,
    ) {
        val m = left.size
        val a0 = left[0]
        val b0 = right[0]
        if (m == 1) {
            out.add(Clause(intArrayOf(Lit.make(a0, false), Lit.make(b0, true))))
            return
        }
        if (m == 2) {
            val a1 = left[1]
            val b1 = right[1]
            out.add(Clause(intArrayOf(Lit.make(a0, false), Lit.make(b0, true))))
            if (b0 != a1) {
                out.add(Clause(intArrayOf(Lit.make(b0, true), Lit.make(a1, false), Lit.make(b1, true))))
            }
            if (a0 != b1) {
                out.add(Clause(intArrayOf(Lit.make(a0, false), Lit.make(a1, false), Lit.make(b1, true))))
            }
            return
        }
        val y1 = firstAux
        out.add(Clause(intArrayOf(Lit.make(a0, false), Lit.make(b0, true))))
        out.add(Clause(intArrayOf(Lit.make(b0, true), Lit.make(y1, true))))
        out.add(Clause(intArrayOf(Lit.make(a0, false), Lit.make(y1, true))))
        out.add(Clause(intArrayOf(Lit.make(y1, false), Lit.make(a0, true), Lit.make(b0, false))))
        for (i in 1 until m - 2) {
            val yi = firstAux + i - 1
            val yNext = yi + 1
            val ai = left[i]
            val bi = right[i]
            out.add(Clause(intArrayOf(Lit.make(yi, false), Lit.make(ai, false), Lit.make(bi, true))))
            out.add(Clause(intArrayOf(Lit.make(yi, false), Lit.make(bi, true), Lit.make(yNext, true))))
            out.add(Clause(intArrayOf(Lit.make(yi, false), Lit.make(ai, false), Lit.make(yNext, true))))
            out.add(Clause(intArrayOf(Lit.make(yNext, false), Lit.make(yi, true))))
            out.add(Clause(intArrayOf(Lit.make(yNext, false), Lit.make(ai, true), Lit.make(bi, false))))
        }
        val yLast = firstAux + m - 3
        val aPrev = left[m - 2]
        val bPrev = right[m - 2]
        val aLast = left[m - 1]
        val bLast = right[m - 1]
        out.add(Clause(intArrayOf(Lit.make(yLast, false), Lit.make(aPrev, false), Lit.make(bPrev, true))))
        if (bPrev != aLast) {
            out.add(
                Clause(
                    intArrayOf(
                        Lit.make(yLast, false),
                        Lit.make(bPrev, true),
                        Lit.make(aLast, false),
                        Lit.make(bLast, true),
                    ),
                ),
            )
        }
        if (aPrev != bLast) {
            out.add(
                Clause(
                    intArrayOf(
                        Lit.make(yLast, false),
                        Lit.make(aPrev, false),
                        Lit.make(aLast, false),
                        Lit.make(bLast, true),
                    ),
                ),
            )
        }
    }

    // Mirrors direct scalar swaps into SymmetryHandling while the resulting dense permutation arrays stay compact;
    // when wide models would allocate megabytes for swaps already broken completely by `scalarTotalOrders`, only the
    // composite/coupled generators enter SymmetryHandling.
    private fun symmetryHandlingGenerators(
        problem: Problem,
        discovered: DiscoveredSymmetries,
        generators: List<Pair<IntArray, IntArray>> = discovered.generators,
    ): List<Pair<IntArray, IntArray>> {
        val swapCount = discovered.intSwaps.size.toLong() + discovered.boolSwaps.size.toLong()
        val discreteVars = problem.numIntVars.toLong() + problem.numBoolVars.toLong()
        val includeRedundantSwaps = swapCount > 0L &&
            saturatedMul(swapCount, discreteVars) <= SYMMETRY_REDUNDANT_HANDLING_ENTRY_LIMIT
        if (!includeRedundantSwaps) return generators
        val out = ArrayList<Pair<IntArray, IntArray>>(generators.size + swapCount.toInt())
        out.addAll(generators)
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        for (swap in discovered.intSwaps) out.add(transposition(nInt, swap) to IntArray(nBool) { it })
        for (swap in discovered.boolSwaps) out.add(IntArray(nInt) { it } to transposition(nBool, swap))
        return out
    }

    // Lowers channel-coupled binary transpositions `(x_a x_b)(b_a b_b)` (where `x_a, x_b ∈ {0, 1}` share
    // same-polarity reified channels to `b_a, b_b`) and their conjugates into scalar 2-clauses matching [order],
    // dropping generators already contained in those symmetric subgroups from SymmetryHandling.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun extractChannelSwapOrders(
        problem: Problem,
        matrixColumns: MatrixColumns,
        generators: List<Pair<IntArray, IntArray>>,
        order: IntArray?,
        cancellation: PresolveScan,
        out: MutableList<Factor>,
    ): List<Pair<IntArray, IntArray>> {
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        if (generators.isEmpty() || nInt == 0 || nBool == 0 || cancellation()) return generators
        if (cancellation.stoppedAfter(problem.factors.size.toLong())) return generators
        val channelLit = IntArray(nInt) { Lit.NONE }
        val boolClaimed = BooleanArray(nBool)
        for (f in problem.factors) {
            val lit = f.binaryChannelLiteral()
            if (lit == Lit.NONE) continue
            val iv = (f as Linear).vars[0]
            val bv = Lit.variable(lit)
            if (matrixColumns.isIntBinary(iv) && channelLit[iv] == Lit.NONE && !boolClaimed[bv]) {
                channelLit[iv] = lit
                boolClaimed[bv] = true
            }
        }
        val seedSwaps = generators.mapNotNull { g ->
            val intSwap = soleTransposition(g.first) ?: return@mapNotNull null
            if (soleTransposition(g.second) == null) return@mapNotNull null
            val litA = channelLit[intSwap.first]
            val litB = channelLit[intSwap.second]
            val ok = litA != Lit.NONE && litB != Lit.NONE && Lit.isPositive(litA) == Lit.isPositive(litB) &&
                g.second[Lit.variable(litA)] == Lit.variable(litB)
            if (ok) intSwap else null
        }
        if (seedSwaps.isEmpty()) return generators
        val groups = IntDisjointSet(nInt)
        closeTranspositionsByConjugation(groups, seedSwaps, generators, { it.first }) { a, b, ga, gb, g ->
            val litA = channelLit[a]
            val gLitA = channelLit[ga]
            val gLitB = channelLit[gb]
            gLitA != Lit.NONE && gLitB != Lit.NONE &&
                Lit.isPositive(gLitA) == Lit.isPositive(litA) && Lit.isPositive(gLitB) == Lit.isPositive(litA) &&
                Lit.variable(gLitA) == g.second[Lit.variable(litA)] &&
                Lit.variable(gLitB) == g.second[Lit.variable(channelLit[b])]
        }
        val rank = order?.let { ord -> IntArray(nInt + nBool).also { for (p in ord.indices) it[ord[p]] = p } }
        fun rankOf(u: Int): Int = if (rank == null) u else rank[u]
        for (group in groups.groups()) {
            if (group.size < 2) continue
            val sorted = group.sortedBy { x -> minOf(rankOf(x), rankOf(nInt + Lit.variable(channelLit[x]))) }
            val boolLeads = rankOf(nInt + Lit.variable(channelLit[sorted[0]])) < rankOf(sorted[0])
            for (j in 0 until sorted.size - 1) {
                val litU = channelLit[sorted[j]]
                val litV = channelLit[sorted[j + 1]]
                val first = if (boolLeads) Lit.make(Lit.variable(litU), false) else Lit.negate(litU)
                val second = if (boolLeads) Lit.make(Lit.variable(litV), true) else litV
                out.add(Clause(intArrayOf(first, second)))
            }
        }
        return generators.filterNot { (ints, bools) ->
            var matched = 0
            for (x in ints.indices) {
                val img = ints[x]
                if (img == x) continue
                val litX = channelLit[x]
                val litImg = channelLit[img]
                if (!groups.connected(x, img) || litX == Lit.NONE || litImg == Lit.NONE ||
                    Lit.isPositive(litX) != Lit.isPositive(litImg) || bools[Lit.variable(litX)] != Lit.variable(litImg)
                ) return@filterNot false
                matched++
            }
            matched == bools.indices.count { bools[it] != it }
        }
    }

    private fun transposition(size: Int, swap: Pair<Int, Int>): IntArray {
        val image = IntArray(size) { it }
        image[swap.first] = swap.second
        image[swap.second] = swap.first
        return image
    }

    private fun captureSourceMatrixClips(
        matrix: PresolveMatrix,
        active: SymmetryColumns,
        control: ExecutionControl,
    ): Map<Int, IntDomain>? {
        val clipped = LinkedHashMap<Int, IntDomain>()
        val source = matrix.source
        val bounds = source.intBounds
        val cols = matrix.columns
        return PresolveScan(control).use { scan ->
            for (v in 0 until matrix.numIntVars) {
                if (scan.poll()) return@use null
                if (!active.active(v) || !cols.isIntClosed(v)) continue
                scan.charge(1L)
                val declared = source.intDomainOrNull(v)
                val work = if (declared != null && bounds.hasLower(v) && bounds.hasUpper(v) &&
                    (declared.min < bounds.lower(v) || declared.max > bounds.upper(v))
                ) {
                    declared.boundRestrictionWork()
                } else {
                    0L
                }
                val remaining = scan.admission?.quotaAvailable
                if (remaining != null && work > remaining) {
                    scan.presolveBudget()?.activeInvocation?.interrupted = true
                    return@use null
                }
                scan.charge(work)
                if (scan.poll()) return@use null
                val dom = cols.closedIntDomainOrNull(v)
                if (dom == null) {
                    matrix.markInfeasible()
                    return@use clipped
                }
                if (work > 0L) clipped[v] = dom
            }
            if (scan()) null else clipped
        }
    }

    // A source model whose every column is finite leaves the whole analysis to the finite lane, which sees the
    // same columns with root-propagated domains. Models with real columns stay eligible here so open and
    // polynomial routes (which never enter the finite lane) still receive scalar symmetry orders.
    fun sourceExamines(problem: Problem): Boolean {
        if (problem.numBoolVars == 0 && problem.numIntVars == 0) return false
        val bounds = problem.intBounds
        return problem.numRealVars > 0 ||
            (0 until problem.numIntVars).any { !bounds.hasLower(it) || !bounds.hasUpper(it) }
    }

    private fun isFixedDiscrete(columns: MatrixColumns, nInt: Int, vertex: Int): Boolean =
        if (vertex < nInt) columns.isIntFixed(vertex) else columns.boolValueOrNull(vertex - nInt) != null

    // Transpositions connecting a set generate its whole symmetric group, so ordering each union of verified
    // same-colour pairs keeps one representative per orbit. An exhausted budget only finds fewer.
    private fun transpositionOrders(
        problem: Problem,
        columns: SymmetryColumns,
        matrixColumns: MatrixColumns,
        held: HeldColumns,
        cancellation: PresolveScan,
    ): List<Factor> {
        val nInt = problem.numIntVars
        val seeds = columns.seeds(held, cancellation) ?: return emptyList()
        val freeBools = (0 until problem.numBoolVars).count { it !in held.bools }
        val seen = HashSet<RefineKey>()
        val sharedSeed = (0 until nInt).any { v -> v !in held.ints && !seen.add(seeds[v]) }
        if (!sharedSeed && freeBools < 2) return emptyList()
        val incidence = SymmetryIncidence.build(problem, cancellation) ?: return emptyList()
        val partition = RefinementPartition.equitable(incidence, seeds, cancellation) ?: return emptyList()
        if (cancellation()) return emptyList()
        val verifier = SwapVerifier(incidence)
        val extra = ArrayList<Factor>()
        for (cell in partition.discreteCells(held).sortedBy { it[0] }) {
            if (cancellation()) break
            if (isFixedDiscrete(matrixColumns, nInt, cell[0])) continue
            val pairs = IntDisjointSet(cell.size)
            val pairCost = cell.sumOf { incidence.incident[it].size.toLong() }
            unionVerifiedPairs(pairs, IntArray(cell.size) { it }, pairCost, cancellation) { i, j ->
                verifier.verifySwap(cell[i], cell[j]) { true }
            }
            for (group in pairs.groups()) {
                if (group.size < 2) continue
                val vertices = IntArray(group.size) { cell[group[it]] }
                if (vertices[0] < nInt) {
                    orderInts(vertices, extra)
                } else {
                    orderBools(IntArray(vertices.size) { vertices[it] - nInt }, extra)
                }
            }
        }
        return extra
    }

    private fun orderInts(group: IntArray, out: MutableList<Factor>) {
        for (j in 0 until group.size - 1) {
            out.add(Linear(intArrayOf(1, -1), intArrayOf(group[j], group[j + 1]), LinearOp.LE, 0))
        }
    }

    private fun orderBools(group: IntArray, out: MutableList<Factor>) {
        for (j in 0 until group.size - 1) {
            out.add(Clause(intArrayOf(Lit.make(group[j], false), Lit.make(group[j + 1], true))))
        }
    }

    private fun remapsOntoItself(factors: List<Factor>, mapping: VarRemap): Boolean =
        PresolveShared.matchesMultiset(factors, PresolveShared.structuralKeyMultiset(factors)) { it.remap(mapping) }

    // A value permutation mapping every domain and the factor set to itself is a symmetry. Candidate orbits
    // share domain incidence, so a swap within one maps every domain to itself; each swap is verified via
    // `Factor.remapValues`. One variable whose domain lies within a verified orbit is pinned to the orbit
    // minimum, since any solution can be relabeled so. If every factor is value-anonymous, verification is
    // skipped; an unkeyed or non-relabelable factor blocks it.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun breakValueSymmetry(
        problem: Problem,
        columns: SymmetryColumns,
        objectiveIntVars: Set<Int>,
        cancellation: PresolveScan,
        chainPrecedence: Boolean,
    ): List<Factor> {
        val orbits = verifiedValueOrbits(problem, columns, cancellation) ?: return emptyList()
        val extra = ArrayList<Factor>()
        var reservedWork = 0L
        for (orbit in orbits) {
            if (cancellation()) break
            val sample = orbit.first()
            if (objectiveIntVars.any { columns.contains(it, sample) }) continue
            val orbitSize = orbit.size.toLong()
            val containing = (0 until problem.numIntVars).filter { v ->
                v !in objectiveIntVars && columns.contains(v, sample)
            }
            val firstInternal = containing.isNotEmpty() && columns.finite(containing[0])?.valueCount == orbitSize
            val allInternal = containing.isNotEmpty() &&
                containing.all { columns.finite(it)?.valueCount == orbitSize }
            when {
                // Single containing variable whose domain equals the orbit: direct pin matches the global lex-min.
                containing.size == 1 && firstInternal -> {
                    val totalWork = saturatedAdd(reservedWork, 2L)
                    if (!cancellation.fitsOrStop(totalWork)) break
                    extra.add(Linear(longArrayOf(1), intArrayOf(containing[0]), LinearOp.EQ, orbit.min()))
                    reservedWork = totalWork
                }

                // Value precedence (Law and Lee, CP 2004) over every variable that admits the orbit in canonical
                // variable order, matching variable-symmetry lex-leader ordering so the global lex-min of the
                // combined variable-and-value symmetry group satisfies both restrictions simultaneously.
                // Capping the chain and bounding variables at `sortedValues[seq.size - 1]` is sound only when no
                // variable in `seq` admits values outside the orbit.
                chainPrecedence && containing.isNotEmpty() -> {
                    val seq = containing.toIntArray()
                    val capped = allInternal && orbit.size > seq.size + 1
                    val chainLength = if (capped) seq.size else orbit.size
                    val boundCount = if (capped) seq.size else 0
                    val emitWork = saturatedAdd(
                        1L + seq.size.toLong() + chainLength.toLong(),
                        saturatedMul(boundCount.toLong(), 2L),
                    )
                    val totalWork = saturatedAdd(reservedWork, emitWork)
                    if (!cancellation.fitsOrStop(totalWork)) break
                    val sortedValues = if (isAscending(orbit)) orbit else orbit.sorted()
                    extra.add(ValuePrecedeChain(LongArray(chainLength) { sortedValues[it] }, seq))
                    if (capped) {
                        val upper = sortedValues[seq.size - 1]
                        for (v in seq) {
                            extra.add(Linear(longArrayOf(1), intArrayOf(v), LinearOp.LE, upper))
                        }
                    }
                    reservedWork = totalWork
                }

                firstInternal -> {
                    val totalWork = saturatedAdd(reservedWork, 2L)
                    if (!cancellation.fitsOrStop(totalWork)) break
                    extra.add(Linear(longArrayOf(1), intArrayOf(containing[0]), LinearOp.EQ, orbit.min()))
                    reservedWork = totalWork
                }
            }
        }
        return extra
    }

    private fun isAscending(values: List<Long>): Boolean {
        for (i in 1 until values.size) if (values[i] <= values[i - 1]) return false
        return true
    }

    // Values grouped by domain incidence, then verified unless every factor is value-anonymous. Orbits of
    // size ≥ 2, or null when nothing is eligible; callers handle objective-variable exclusion.
    @Suppress("ReturnCount")
    private fun verifiedValueOrbits(
        problem: Problem,
        columns: SymmetryColumns,
        cancellation: PresolveScan,
    ): List<List<Long>>? {
        if (problem.numIntVars == 0 || cancellation()) return null
        val active = (0 until problem.numIntVars).filter { columns.active(it) }
        if (active.isEmpty()) return null
        val allAnonymous = problem.factors.all { it.isValueAnonymous() }
        val keyWork: Long = if (!allAnonymous) {
            var keyCost = 0L
            for (f in problem.factors) {
                if (f is Linear && !f.isValueAnonymous()) return null
                // Affine operands cannot be value-remapped, so no swap can pass verification.
                if (f is AllDifferent && f.isAffine) return null
                keyCost += f.symmetryKeyWeight()
            }
            val cost = saturatedMul(keyCost, SYMMETRY_KEY_WORK_WEIGHT)
            if (!cancellation.fitsOrStop(cost)) return null
            cost
        } else {
            0L
        }
        // Keyed lazily, so a candidate-free model or a fired budget never pays for it.
        val base: Map<StructuralKey, Int> by lazy {
            cancellation.charge(keyWork)
            PresolveShared.structuralKeyMultiset(problem.factors.asList())
        }
        var lo = Long.MAX_VALUE
        var hi = Long.MIN_VALUE
        for (v in active) {
            val d = columns.finite(v) ?: continue
            if (d.min < lo) lo = d.min
            if (d.max > hi) hi = d.max
        }
        if (lo > hi) return null
        // Same set of containing variables ⇒ a candidate orbit; the ascending variable ids are the signature.
        // Returning what is grouped so far only forgoes value pins.
        val segmented = segmentIncidence(active, columns, lo, hi, cancellation)
        val incidence = when (segmented) {
            is SegmentResult.Ready -> segmented.incidence
            SegmentResult.Fallback -> scanIncidence(active, columns, lo, hi, cancellation)
            SegmentResult.Stopped -> return null
        }
        if (incidence == null || cancellation()) return null
        val orbits = ArrayList<List<Long>>()
        for (candidate in incidence.values) {
            if (cancellation()) break
            if (candidate.size < 2) continue
            // Anonymous: the whole group is one orbit. Otherwise refine into verified-equal orbits.
            val refined = if (allAnonymous) {
                listOf(candidate)
            } else {
                verifyValueOrbits(problem, base, candidate, cancellation)
            }
            for (orbit in refined) if (orbit.size >= 2) orbits.add(orbit)
        }
        return orbits
    }

    private sealed interface SegmentResult {
        class Ready(val incidence: HashMap<RefineKey, MutableList<Long>>) : SegmentResult
        data object Fallback : SegmentResult
        data object Stopped : SegmentResult
    }

    private fun scanIncidence(
        active: List<Int>,
        columns: SymmetryColumns,
        lo: Long,
        hi: Long,
        cancellation: ExecutionControl,
    ): HashMap<RefineKey, MutableList<Long>>? {
        val incidence = HashMap<RefineKey, MutableList<Long>>()
        for (value in lo..hi) {
            if (cancellation()) return null
            cancellation.charge(active.size.toLong())
            val sig = containingColumns(active, columns, value) ?: continue
            incidence.getOrPut(sig) { ArrayList() }.add(value)
        }
        return incidence
    }

    // The ids of the columns that admit `value`, null when none does.
    private fun containingColumns(active: List<Int>, columns: SymmetryColumns, value: Long): RefineKey? {
        val sig = LongArrayList()
        for (x in active) if (columns.contains(x, value)) sig.add(x.toLong())
        return if (sig.isEmpty()) null else RefineKey(sig.toLongArray())
    }

    // Charges visits in batches of 256 and polls after each batch.
    private class BatchedVisits(private val cancellation: ExecutionControl) {
        private var count = 0L

        // False once stopped.
        fun visit(): Boolean {
            count++
            if ((count and 255L) != 0L) return true
            return !cancellation.stoppedAfter(256L)
        }

        fun finish() {
            val rest = count and 255L
            if (rest > 0L) cancellation.charge(rest)
        }
    }

    // A column's membership changes only where its range starts or ends or a hole opens or closes, so every
    // value between two consecutive such boundaries has the same containing columns. Testing each column once
    // per segment builds the same incidence as testing it once per value. Falls back to the per-value scan when
    // a column has an open side; stops cleanly when materializing boundaries or values exceeds remaining work.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun segmentIncidence(
        active: List<Int>,
        columns: SymmetryColumns,
        lo: Long,
        hi: Long,
        cancellation: PresolveScan,
    ): SegmentResult {
        val starts = LongArrayList()
        starts.add(lo)
        for (x in active) {
            val d = columns.finite(x) ?: return SegmentResult.Fallback
            // The boundaries inside the range are found from the smaller of survivors and holes.
            val entries = minOf(d.valueCount, d.holeCount)
            val needed = saturatedAdd(2L, saturatedMul(2L, entries))
            if (entries > Int.MAX_VALUE.toLong() || !cancellation.fitsOrStop(needed) || cancellation()) {
                return SegmentResult.Stopped
            }
            if (d.min > lo) starts.add(d.min)
            if (d.max < hi) starts.add(d.max + 1)
            if (d.holeCount == 0L) {
                cancellation.charge(2L)
                continue
            }
            val visits = BatchedVisits(cancellation)
            if (d.valueCount < d.holeCount) {
                val span = d.spanOrNull() ?: return SegmentResult.Stopped
                var previous = d.min
                span.forEachValue { v ->
                    if (v > previous + 1L) {
                        starts.add(previous + 1L)
                        starts.add(v)
                    }
                    previous = v
                    if (!visits.visit()) return SegmentResult.Stopped
                }
            } else {
                var cancelled = false
                d.forEachHole { hole ->
                    if (cancelled) return@forEachHole
                    if (hole > lo) starts.add(hole)
                    if (hole < hi) starts.add(hole + 1)
                    cancelled = !visits.visit()
                }
                if (cancelled) return SegmentResult.Stopped
            }
            visits.finish()
        }
        if (!cancellation.fitsOrStop(starts.size.toLong()) || cancellation()) return SegmentResult.Stopped
        cancellation.charge(starts.size.toLong())
        val sorted = starts.toLongArray()
        sorted.sort()
        val incidence = HashMap<RefineKey, MutableList<Long>>()
        var k = 0
        while (k < sorted.size) {
            val start = sorted[k]
            while (k < sorted.size && sorted[k] == start) k++
            val end = if (k < sorted.size) sorted[k] - 1 else hi
            if (cancellation()) return SegmentResult.Ready(incidence)
            cancellation.charge(active.size.toLong())
            val sig = containingColumns(active, columns, start) ?: continue
            val segLen = if (end - start < 0L || end - start == Long.MAX_VALUE) {
                Long.MAX_VALUE
            } else {
                end - start + 1L
            }
            if (segLen > Int.MAX_VALUE.toLong() || !cancellation.fitsOrStop(segLen)) return SegmentResult.Stopped
            val values = incidence.getOrPut(sig) { ArrayList() }
            val visits = BatchedVisits(cancellation)
            for (value in start..end) {
                values.add(value)
                if (!visits.visit()) return SegmentResult.Ready(incidence)
            }
            visits.finish()
        }
        return SegmentResult.Ready(incidence)
    }

    // Unions the value pairs whose transposition verifies.
    private fun verifyValueOrbits(
        problem: Problem,
        base: Map<StructuralKey, Int>,
        values: List<Long>,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): List<List<Long>> {
        val n = values.size
        val ds = IntDisjointSet(n)
        unionVerifiedPairs(ds, IntArray(n) { it }, problem.factors.size.toLong(), cancellation) { i, j ->
            verifyValueSwap(problem, base, values[i], values[j])
        }
        return ds.groups().map { group -> group.map { values[it] } }
    }

    // False if any factor is not value-relabelable.
    private fun verifyValueSwap(problem: Problem, base: Map<StructuralKey, Int>, v: Long, w: Long): Boolean {
        val swap = { x: Long ->
            if (x == v) {
                w
            } else if (x == w) {
                v
            } else {
                x
            }
        }
        return PresolveShared.matchesMultiset(problem.factors.asList(), base) { it.remapValues(swap) }
    }

    // Individualization–refinement over the unified bool+int+real+factor colouring. Pure single-variable discrete
    // swaps are verified directly without full permutation allocation and emitted as scalar orders; remaining
    // composite or coupled generators are discovered over non-singleton blocks with step-0 profile filtering.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun findGenerators(
        problem: Problem,
        columns: SymmetryColumns,
        matrixColumns: MatrixColumns,
        held: HeldColumns,
        cancellation: PresolveScan,
        objective: LinearObjective?,
    ): DiscoveredSymmetries {
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        if (nInt + nBool == 0 || cancellation()) return DiscoveredSymmetries.EMPTY

        val roundWork = portHashRoundWork(problem.factors.asList())
        if (!cancellation.fitsOrStop(roundWork)) {
            return DiscoveredSymmetries.EMPTY
        }

        // Singleton discrete seeds cannot share a discrete orbit; avoid keying and refining asymmetric costs.
        val seeds = columns.seeds(held, cancellation, objective) ?: return DiscoveredSymmetries.EMPTY
        if ((0 until nInt + nBool).mapTo(HashSet()) { seeds[it] }.size == nInt + nBool) {
            return DiscoveredSymmetries.EMPTY
        }

        // Base equitable partition: only same-colour variables can be interchangeable.
        val incidence = SymmetryIncidence.build(problem, cancellation) ?: return DiscoveredSymmetries.EMPTY
        val partition = RefinementPartition.equitable(incidence, seeds, cancellation)
            ?: return DiscoveredSymmetries.EMPTY
        if (cancellation()) return DiscoveredSymmetries.EMPTY

        // Without a candidate discrete cell no discrete generator exists, so no factor is ever keyed.
        val cells = partition.discreteCells(held)
        if (cells.isEmpty()) return DiscoveredSymmetries.EMPTY

        if (cancellation.stoppedAfter(incidence.totalVars.toLong() + incidence.arcs)) return DiscoveredSymmetries.EMPTY
        val blocks = incidence.nonSingletonBlocks(partition)
        val baseNumCells = partition.numCells
        val verifier = SwapVerifier(incidence)

        val gens = ArrayList<Pair<IntArray, IntArray>>()
        val intSwaps = ArrayList<Pair<Int, Int>>()
        val boolSwaps = ArrayList<Pair<Int, Int>>()
        val discreteCount = nInt + nBool
        for (sorted in cells) {
            if (cancellation()) break
            val r = sorted[0]
            if (isFixedDiscrete(matrixColumns, nInt, r)) continue
            val index = MutableIntIntMap()
            sorted.forEachIndexed { i, g -> index.put(g, i) }
            val orbit = IntDisjointSet(sorted.size)
            val rIdx = index.getOrDefault(r, 0)

            // Stage 1: verify direct single-variable swaps cheaply without full permutation arrays or refinement.
            val remaining = IntArrayList()
            for (v in sorted) {
                if (cancellation()) break
                if (v == r) continue
                val vIdx = index.getOrDefault(v, 0)
                if (orbit.connected(rIdx, vIdx)) continue
                if (seeds[r] == seeds[v] && verifier.verifySwap(r, v) { !cancellation.stoppedAfter(it + 2L) }) {
                    if (r < nInt) intSwaps.add(r to v) else boolSwaps.add((r - nInt) to (v - nInt))
                    orbit.union(rIdx, vIdx)
                } else {
                    if (cancellation()) break
                    remaining.add(v)
                }
            }
            if (cancellation() || remaining.isEmpty()) continue

            // Stage 2: run step-0 refinement on `r` and filter candidates before deeper discretization.
            val rBlock = blocks.compOf[r]
            val step0Profile = SplitProfile.recorder()
            val step0Ref = refineStep0(partition, blocks, r, cancellation, step0Profile) ?: continue

            val candidates = IntArrayList()
            if (step0Ref.discreteLeaf == null) {
                // Without a discrete step-0 leaf no Stage 2 pair can verify a permutation or union an orbit;
                // forward block-compatible candidates straight to Stage 3 so generators collapse orbits early.
                cancellation.charge(remaining.size.toLong())
                for (i in 0 until remaining.size) {
                    val v = remaining[i]
                    val vBlock = blocks.compOf[v]
                    if (vBlock == rBlock || (
                            blocks.compVars[vBlock].size == blocks.compVars[rBlock].size &&
                                blocks.compFactorCounts[vBlock] == blocks.compFactorCounts[rBlock]
                            )
                    ) {
                        candidates.add(v)
                    }
                }
            } else {
                for (i in 0 until remaining.size) {
                    if (cancellation()) break
                    val v = remaining[i]
                    val vIdx = index.getOrDefault(v, 0)
                    if (orbit.connected(rIdx, vIdx)) continue
                    val vBlock = blocks.compOf[v]
                    val sameBlock = vBlock == rBlock
                    if (!sameBlock && (
                            blocks.compVars[vBlock].size != blocks.compVars[rBlock].size ||
                                blocks.compFactorCounts[vBlock] != blocks.compFactorCounts[rBlock]
                            )
                    ) {
                        continue
                    }
                    val vStep0 = refineStep0(partition, blocks, v, cancellation, step0Profile.matcher())
                        ?: if (cancellation()) break else continue
                    if (vStep0.discreteLeaf != null) {
                        val perm = verifier.verifyLeaves(
                            seeds, step0Ref.discreteLeaf, vStep0.discreteLeaf, sameBlock, cancellation,
                        )
                        if (perm != null) {
                            gens.add(perm)
                            unionMovedOrbit(verifier.movedVerts, discreteCount, nInt, perm, index, orbit)
                        } else if (cancellation()) {
                            break
                        }
                    } else {
                        candidates.add(v)
                    }
                }
            }
            if (cancellation() || candidates.isEmpty()) continue

            // Stage 3: complete discretization only when candidates survive step 0 without becoming discrete.
            val refProfile = SplitProfile.recorder()
            val refLeaf = refineBlockToDiscrete(partition, blocks, baseNumCells, r, cancellation, refProfile)
                ?: continue
            for (i in 0 until candidates.size) {
                if (cancellation()) break
                // Keep enough remaining slice budget to ingest generators already verified so partial symmetry
                // discovery posts its subgroup rather than discarding every generator on an interruption.
                if (gens.isNotEmpty()) {
                    val ingestReserve = saturatedAdd(
                        saturatedMul(gens.size.toLong() + 1L, discreteCount.toLong()),
                        discreteCount.toLong(),
                    )
                    if (cancellation.admission?.quotaAvailable?.let { it <= ingestReserve } == true) break
                }
                val v = candidates[i]
                if (orbit.connected(rIdx, index.getOrDefault(v, 0))) continue
                val sameBlock = blocks.compOf[v] == rBlock
                val leaf = refineBlockToDiscrete(
                    partition, blocks, baseNumCells, v, cancellation, refProfile.matcher(),
                ) ?: if (cancellation()) break else continue
                val perm = verifier.verifyLeaves(seeds, refLeaf, leaf, sameBlock, cancellation)
                if (perm == null) {
                    if (cancellation()) break
                    continue
                }
                gens.add(perm)
                unionMovedOrbit(verifier.movedVerts, discreteCount, nInt, perm, index, orbit)
            }
        }
        return DiscoveredSymmetries(gens, intSwaps, boolSwaps)
    }

    @Suppress("LongParameterList")
    private fun unionMovedOrbit(
        moved: IntArrayList,
        discreteCount: Int,
        nInt: Int,
        perm: Pair<IntArray, IntArray>,
        index: MutableIntIntMap,
        orbit: IntDisjointSet,
    ) {
        for (i in 0 until moved.size) {
            val g = moved[i]
            if (g >= discreteCount) continue
            val gi = index.getOrDefault(g, -1)
            if (gi < 0) continue
            val img = if (g < nInt) perm.first[g] else nInt + perm.second[g - nInt]
            val imgi = index.getOrDefault(img, -1)
            if (imgi >= 0) orbit.union(gi, imgi)
        }
    }

    private class Step0Outcome(val discreteLeaf: IntArray?)

    // Individualizes `v` and refines its block before running `body`, then restores the base equitable state from the
    // partition's undo trail in O(moved) time. Unrelated blocks never refine.
    @Suppress("LongParameterList", "ReturnCount")
    private inline fun <T : Any> withIndividualized(
        partition: RefinementPartition,
        blocks: SymmetryComponents,
        v: Int,
        cancellation: ExecutionControl,
        profile: SplitProfile,
        body: () -> T?,
    ): T? {
        val mark = partition.checkpoint()
        try {
            if (cancellation()) return null
            if (partition.cellLen[partition.cellOf[v]] <= 1) return null
            partition.individualize(v)
            if (partition.refine(cancellation, profile, blocks.compOf[v], blocks.compOf) != RefineStatus.EQUITABLE) {
                return null
            }
            return body()
        } finally {
            partition.restoreTo(mark)
        }
    }

    private fun canonicalLeaf(partition: RefinementPartition, blockVars: IntArray): IntArray {
        val sortedLeaf = IntArrayList(blockVars.size)
        sortedLeaf.addAll(blockVars)
        sortedLeaf.sortByIntKey { partition.cellStart[partition.cellOf[it]] }
        return sortedLeaf.toIntArray()
    }

    private fun refineStep0(
        partition: RefinementPartition,
        blocks: SymmetryComponents,
        firstIndiv: Int,
        cancellation: ExecutionControl,
        profile: SplitProfile,
    ): Step0Outcome? = withIndividualized(partition, blocks, firstIndiv, cancellation, profile) {
        val blockVars = blocks.compVars[blocks.compOf[firstIndiv]]
        when {
            !profile.matchesEnd() -> null
            blockVars.any { partition.cellLen[partition.cellOf[it]] > 1 } -> Step0Outcome(null)
            else -> Step0Outcome(canonicalLeaf(partition, blockVars))
        }
    }

    // Individualizes `firstIndiv`, then prioritizes newly-split and smallest non-singleton cells within its
    // non-singleton block until every vertex of the block is singleton.
    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun refineBlockToDiscrete(
        partition: RefinementPartition,
        blocks: SymmetryComponents,
        baseNumCells: Int,
        firstIndiv: Int,
        cancellation: ExecutionControl,
        profile: SplitProfile,
    ): IntArray? {
        val blockId = blocks.compOf[firstIndiv]
        val blockVars = blocks.compVars[blockId]
        return withIndividualized(partition, blocks, firstIndiv, cancellation, profile) {
            val pending = IntArrayList()
            for (g in blockVars) {
                if (partition.cellLen[partition.cellOf[g]] > 1) pending.add(g)
            }
            while (pending.size > 0) {
                if (cancellation()) return null
                cancellation.charge(pending.size.toLong())
                var bestIsNew = false
                var bestLen = Int.MAX_VALUE
                var bestStart = Int.MAX_VALUE
                var chosen = -1
                var nextPending = 0
                for (i in 0 until pending.size) {
                    val g = pending[i]
                    val cid = partition.cellOf[g]
                    val len = partition.cellLen[cid]
                    if (len > 1) {
                        pending[nextPending++] = g
                        val isNew = cid >= baseNumCells
                        val start = partition.cellStart[cid]
                        val better = chosen < 0 ||
                            (isNew && !bestIsNew) ||
                            (isNew == bestIsNew && (
                                len < bestLen ||
                                    (len == bestLen && (start < bestStart || (start == bestStart && g < chosen)))
                                ))
                        if (better) {
                            bestIsNew = isNew
                            bestLen = len
                            bestStart = start
                            chosen = g
                        }
                    }
                }
                pending.truncateTo(nextPending)
                if (chosen < 0) break
                val targetCid = partition.cellOf[chosen]
                if (!profile.accept(targetCid)) return null
                partition.individualize(chosen)
                if (partition.refine(cancellation, profile, blockId, blocks.compOf) != RefineStatus.EQUITABLE) {
                    return null
                }
            }
            if (profile.matchesEnd()) canonicalLeaf(partition, blockVars) else null
        }
    }

    // Verifies candidate block permutations and single-variable swaps using only the factors incident to moved
    // columns, avoiding full-model structural keying and array allocation for rejected candidates.
    private class SwapVerifier(private val incidence: SymmetryIncidence) {
        private val factors = incidence.problem.factors
        private val images = VertexImages(incidence)
        private val factorMarks = GenerationMarks(factors.size)
        private val affectedFactors = ArrayList<Factor>()
        val movedVerts = IntArrayList()

        // Whether exchanging `a` and `b` maps the factors onto themselves, once `admit` accepts the cost of the test.
        inline fun verifySwap(a: Int, b: Int, admit: (cost: Long) -> Boolean): Boolean {
            movedVerts.clear()
            movedVerts.add(a)
            movedVerts.add(b)
            if (!admit(collectAffectedFactors())) return false
            images.send(a, b)
            images.send(b, a)
            val swapped = remapsOntoItself(affectedFactors, images.remap)
            restoreMoved()
            return swapped
        }

        // The integer and Boolean images of the permutation taking `refLeaf` to `leaf`, when it is an automorphism.
        @Suppress("ReturnCount")
        fun verifyLeaves(
            seeds: Array<RefineKey>,
            refLeaf: IntArray,
            leaf: IntArray,
            sameComp: Boolean,
            cancellation: ExecutionControl,
        ): Pair<IntArray, IntArray>? {
            if (refLeaf.size != leaf.size) return null
            movedVerts.clear()
            for (i in refLeaf.indices) {
                val a = refLeaf[i]
                val b = leaf[i]
                if (seeds[a] != seeds[b]) return null
                if (sameComp) {
                    if (a != b) movedVerts.add(a)
                } else {
                    movedVerts.add(a)
                    movedVerts.add(b)
                }
            }
            if (movedVerts.isEmpty()) return null

            val checkCost = collectAffectedFactors()
            if (cancellation.stoppedAfter(checkCost + movedVerts.size.toLong())) return null

            for (i in refLeaf.indices) {
                images.send(refLeaf[i], leaf[i])
                if (!sameComp) images.send(leaf[i], refLeaf[i])
            }
            val ok = remapsOntoItself(affectedFactors, images.remap)
            val perm = if (ok && !cancellation.stoppedAfter(incidence.totalVars.toLong())) {
                images.ints.copyOf() to images.bools.copyOf()
            } else {
                null
            }
            restoreMoved()
            return perm
        }

        private fun collectAffectedFactors(): Long {
            factorMarks.clear()
            affectedFactors.clear()
            var weightSum = 0L
            for (i in 0 until movedVerts.size) {
                incidence.incident[movedVerts[i]].forEach { fi ->
                    if (factorMarks.add(fi)) {
                        affectedFactors.add(factors[fi])
                        weightSum += factors[fi].symmetryKeyWeight()
                    }
                }
            }
            return affectedFactors.size.toLong() + saturatedMul(SYMMETRY_KEY_WORK_WEIGHT, weightSum)
        }

        private fun restoreMoved() {
            for (i in 0 until movedVerts.size) images.send(movedVerts[i], movedVerts[i])
        }
    }

    // When every adjacent single discrete transposition of an orbit is realised by a verified full automorphism
    // (fixing all other discrete variables, while possibly permuting coupled real variables), `o₀ ≤ o₁ ≤ …` is
    // sound and strictly stronger than the generator lex. Lockstep discrete orbits keep any direct transposition
    // subgroups and leave remaining composite actions to generator lex.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun scalarTotalOrders(
        problem: Problem,
        discovered: DiscoveredSymmetries,
        held: HeldColumns,
        objective: LinearObjective?,
        cancellation: ExecutionControl,
    ): List<Factor> {
        val generators = discovered.generators
        if (generators.isEmpty() && discovered.intSwaps.isEmpty() && discovered.boolSwaps.isEmpty()) return emptyList()
        val intSwapEdges = ArrayList(discovered.intSwaps)
        val boolSwapEdges = ArrayList(discovered.boolSwaps)
        for (g in generators) recordDiscreteTransposition(g, intSwapEdges, boolSwapEdges)

        var verifier: SwapVerifier? = null
        fun swapAuto(isInt: Boolean, a: Int, b: Int): Boolean {
            if (objective != null) {
                val weights = if (isInt) objective.intCoefficientValues else objective.boolWeightValues
                if (weights.getOrElse(a) { 0L } != weights.getOrElse(b) { 0L }) return false
            }
            val swaps = verifier
                ?: SymmetryIncidence.build(problem, cancellation)?.let(::SwapVerifier)?.also { verifier = it }
                ?: return false
            val offset = if (isInt) 0 else problem.numIntVars
            return swaps.verifySwap(offset + a, offset + b) { !cancellation.stoppedAfter(it) }
        }
        val extra = ArrayList<Factor>()
        forEachTotalOrder(
            problem.numIntVars, discovered.intSwaps, intSwapEdges, generators, held.ints, { it.first },
            { a, b -> swapAuto(isInt = true, a, b) },
        ) { orderInts(it, extra) }
        forEachTotalOrder(
            problem.numBoolVars, discovered.boolSwaps, boolSwapEdges, generators, held.bools, { it.second },
            { a, b -> swapAuto(isInt = false, a, b) },
        ) { orderBools(it, extra) }
        return extra
    }

    // Visits the groups of one variable space that verified transpositions connect, whole orbits first.
    @Suppress("LongParameterList")
    private inline fun forEachTotalOrder(
        size: Int,
        swaps: List<Pair<Int, Int>>,
        swapEdges: List<Pair<Int, Int>>,
        generators: List<Pair<IntArray, IntArray>>,
        held: Set<Int>,
        imageOf: (Pair<IntArray, IntArray>) -> IntArray,
        verifySwap: (Int, Int) -> Boolean,
        visit: (IntArray) -> Unit,
    ) {
        val orbits = IntDisjointSet(size)
        for ((a, b) in swaps) orbits.union(a, b)
        for (g in generators) {
            val image = imageOf(g)
            for (v in image.indices) if (image[v] != v) orbits.union(v, image[v])
        }
        // Conjugating a single discrete transposition `(a b)` by any verified full automorphism `g` yields another
        // full automorphism whose discrete action is `(g(a) g(b))` while fixing every other discrete column.
        val transpositions = IntDisjointSet(size)
        closeTranspositionsByConjugation(transpositions, swapEdges, generators, imageOf)
        val covered = BooleanArray(size)
        for (orbit in orbits.groups()) {
            if (orbit.size < 2 || orbit.any { it in held }) continue
            val links = 0 until orbit.size - 1
            if (links.all { transpositions.connected(orbit[it], orbit[it + 1]) } ||
                links.all { verifySwap(orbit[it], orbit[it + 1]) }
            ) {
                for (v in orbit) covered[v] = true
                visit(orbit)
            }
        }
        for (group in transpositions.groups()) {
            if (group.size < 2 || group.any { it in held || covered[it] }) continue
            visit(group)
        }
    }

    private fun recordDiscreteTransposition(
        g: Pair<IntArray, IntArray>,
        intEdges: MutableList<Pair<Int, Int>>,
        boolEdges: MutableList<Pair<Int, Int>>,
    ) {
        val (ints, bools) = g
        if (bools.indices.all { bools[it] == it }) soleTransposition(ints)?.let(intEdges::add)
        if (ints.indices.all { ints[it] == it }) soleTransposition(bools)?.let(boolEdges::add)
    }

    private fun soleTransposition(image: IntArray): Pair<Int, Int>? {
        val a = image.indices.firstOrNull { image[it] != it } ?: return null
        val b = image[a]
        val sole = image[b] == a && (a + 1 until image.size).all { it == b || image[it] == it }
        return if (sole) a to b else null
    }

    private inline fun closeTranspositionsByConjugation(
        ds: IntDisjointSet,
        seedEdges: List<Pair<Int, Int>>,
        generators: List<Pair<IntArray, IntArray>>,
        mapOf: (Pair<IntArray, IntArray>) -> IntArray,
        admit: (Int, Int, Int, Int, Pair<IntArray, IntArray>) -> Boolean = { _, _, _, _, _ -> true },
    ) {
        if (seedEdges.isEmpty()) return
        val queue = ArrayDeque<Pair<Int, Int>>(seedEdges.size)
        for (edge in seedEdges) {
            if (!ds.connected(edge.first, edge.second)) {
                ds.union(edge.first, edge.second)
                queue.addLast(edge)
            }
        }
        while (queue.isNotEmpty()) {
            val (a, b) = queue.removeFirst()
            for (g in generators) {
                val map = mapOf(g)
                val ga = map[a]
                val gb = map[b]
                if (!ds.connected(ga, gb) && admit(a, b, ga, gb, g)) {
                    ds.union(ga, gb)
                    queue.addLast(ga to gb)
                }
            }
        }
    }

    // Charges `pairCost` per pair tested. Transposition symmetry is an equivalence relation, so each sweep
    // removes every member merged into the current representative's class instead of revisiting connected pairs.
    private inline fun unionVerifiedPairs(
        ds: IntDisjointSet,
        scope: IntArray,
        pairCost: Long,
        cancellation: ExecutionControl = ExecutionControl.Never,
        verify: (Int, Int) -> Boolean,
    ) {
        if (scope.size < 2) return
        val remaining = scope.copyOf()
        var size = remaining.size
        val charge = maxOf(1L, pairCost)
        while (size >= 2) {
            val u = remaining[0]
            var nextSize = 0
            for (k in 1 until size) {
                // Each pair may re-key the whole factor set, so the budget is polled per pair; bailing keeps
                // the unions found so far.
                if (cancellation()) return
                val v = remaining[k]
                if (ds.connected(u, v)) {
                    cancellation.charge(1L)
                    continue
                }
                cancellation.charge(charge)
                if (verify(u, v)) {
                    ds.union(u, v)
                } else {
                    remaining[nextSize++] = v
                }
            }
            size = nextSize
        }
    }
}
