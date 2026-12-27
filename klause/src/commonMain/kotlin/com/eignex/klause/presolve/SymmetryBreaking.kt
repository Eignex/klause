package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.ValuePrecede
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
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

internal class SymmetryBreakingResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
    val clippedValueSets: Map<Int, IntDomain> = emptyMap(),
)

internal object SymmetryBreaking {

    private class FullPerm(
        val ints: IntArray,
        val bools: IntArray,
        val reals: IntArray,
    )

    private class DiscoveredSymmetries(
        val generators: List<FullPerm>,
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

    fun supportsObjectiveSymmetriesOnMatrix(
        @Suppress("UNUSED_PARAMETER") matrix: PresolveMatrix,
        objective: LinearObjective?,
        solutionSetSensitive: Boolean,
        modelBreaksSymmetry: Boolean,
    ): Boolean =
        objective != null && !solutionSetSensitive && !modelBreaksSymmetry &&
            objective.realCoefficientValues.all { it.isFinite() }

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
        control: ExecutionControl = ExecutionControl.Never,
    ): SymmetryBreakingResult {
        if (matrix.infeasible) {
            return SymmetryBreakingResult(changed = false, infeasible = true, interrupted = false)
        }
        if (solutionSetSensitive || (useObjectiveSymmetry && modelBreaksSymmetry)) {
            matrix.syncCursor(cursor)
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = false)
        }
        if (matrix.numIntVars == 0 && matrix.numBoolVars == 0) {
            matrix.syncCursor(cursor)
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = false)
        }
        if (matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)) {
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)

        if (!isFinite && !sourceExaminesOnMatrix(matrix)) {
            matrix.syncCursor(cursor)
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = false)
        }

        // One-shot guard: if a SymmetryHandling factor is already live, skip.
        for (slot in 0 until matrix.slotCount) {
            if (matrix.isNonLinear(slot) && matrix.factorOrNull(slot) is SymmetryHandling) {
                matrix.syncCursor(cursor)
                return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = false)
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
                solutionSetSensitive = solutionSetSensitive,
                modelBreaksSymmetry = modelBreaksSymmetry,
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
        solutionSetSensitive: Boolean,
        modelBreaksSymmetry: Boolean,
        control: PresolveScan,
    ): SymmetryBreakingResult {
        // Build lightweight live-factor snapshot reusing unmodified factors/origins directly.
        val liveFactors = ArrayList<Factor>(matrix.liveSlotCount)
        var roundCost = 0L
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            control.charge(1L)
            if ((slot and SYMMETRY_SCAN_POLL_MASK) == 0 && control()) {
                return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
            }
            val f = matrix.factorOrNull(slot) ?: matrix.originOrNull(slot)
            if (f != null) {
                liveFactors.add(f)
                roundCost += factorDegree(f) * f.symmetryKeyWeight()
            } else {
                val row = matrix.rowOrNull(slot) ?: continue
                for (emitted in PresolveMatrixCodec.materializeRow(row)) {
                    liveFactors.add(emitted)
                    roundCost += factorDegree(emitted) * emitted.symmetryKeyWeight()
                }
            }
            if (!control.fitsPresolveWork(saturatedMul(roundCost, SYMMETRY_KEY_WORK_WEIGHT))) {
                return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
            }
        }

        val realLower = if (matrix.columns.realColumnsModified) {
            matrix.columns.copyRealLower()
        } else {
            matrix.source.realLower
        }
        val realUpper = if (matrix.columns.realColumnsModified) {
            matrix.columns.copyRealUpper()
        } else {
            matrix.source.realUpper
        }
        val view = Problem(
            numBoolVars = matrix.numBoolVars,
            numIntVars = matrix.numIntVars,
            declaredIntDomains = matrix.source.declaredIntDomains,
            factors = liveFactors.toTypedArray(),
            hasSymmetryBreaking = matrix.source.hasSymmetryBreaking,
            numRealVars = matrix.numRealVars,
            realLower = realLower,
            realUpper = realUpper,
            settings = matrix.source.settings,
            semantics = matrix.source.semantics,
        )

        val symCols = MatrixSymmetryColumns(matrix)
        val occ = matrix.occurrences
        if (control.stoppedAfter(matrix.numIntVars.toLong() + matrix.numBoolVars + matrix.numRealVars)) {
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
        }
        val readInts = BooleanArray(matrix.numIntVars) { occ.intDegree(it) > 0 }
        val readBools = BooleanArray(matrix.numBoolVars) { occ.boolDegree(it) > 0 }
        val readReals = BooleanArray(matrix.numRealVars) { occ.realDegree(it) > 0 }
        val active = ActiveSymmetryColumns(symCols, readInts, readBools, readReals)

        val extra: List<Factor>
        var clips: Map<Int, IntDomain> = emptyMap()
        if (!isFinite) {
            val clipped = captureSourceMatrixClips(matrix, active, control)
                ?: return SymmetryBreakingResult(changed = false, infeasible = matrix.infeasible, interrupted = true)
            if (matrix.infeasible) {
                matrix.syncCursor(cursor)
                return SymmetryBreakingResult(changed = true, infeasible = true, interrupted = false)
            }
            val heldInts = active.heldInts(objectiveIntVars)
            val heldBools = active.heldBools(objectiveBoolVars)
            val heldReals = active.heldReals(objectiveRealVars)
            val added = ArrayList<Factor>()
            if (view.numRealVars == 0) {
                added.addAll(transpositionOrders(view, active, heldInts, heldBools, control))
            } else {
                // Coupled discrete-real symmetries move reals alongside discrete columns; emit only scalar
                // orders so open and polynomial routes never receive propagator-only SymmetryHandling factors.
                val discovered = findGenerators(view, active, heldInts, heldBools, heldReals, control, objective = null)
                added.addAll(scalarTotalOrders(view, discovered, heldInts, heldBools, objective = null, control))
            }
            added.addAll(breakValueSymmetry(view, active, heldInts, control, chainPrecedence = false))
            extra = added
            if (extra.isNotEmpty() && clipped.isNotEmpty()) {
                val work = matrix.numIntVars.toLong()
                val remaining = control.admission?.quotaAvailable
                if (remaining != null && work > remaining) {
                    control.presolveBudget()?.activeInvocation?.interrupted = true
                    return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
                }
                if (control.stoppedAfter(work)) {
                    return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
                }
                clips = clipped
            }
        } else {
            val useObj = useObjectiveSymmetry &&
                supportsObjectiveSymmetriesOnMatrix(matrix, objective, solutionSetSensitive, modelBreaksSymmetry)
            if (useObj) {
                val obj = requireNotNull(objective)
                val ints = obj.intCoefficientValues
                val bools = obj.boolWeightValues
                val reals = obj.realCoefficientValues
                if (control.stoppedAfter(ints.size.toLong() + bools.size + reals.size)) {
                    return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
                }
                val objInts = ints.indices.filter { ints[it] != 0L }.toSet()
                val objBools = bools.indices.filter { bools[it] != 0L }.toSet()
                val objReals = reals.indices.filter { reals[it] != 0.0 }.toSet()
                extra = breakingsWithActive(view, active, objInts, objBools, objReals, control, obj)
            } else {
                extra = breakingsWithActive(
                    view, active, objectiveIntVars, objectiveBoolVars, objectiveRealVars, control, null,
                )
            }
        }

        if (extra.isEmpty()) {
            val wasInterrupted = control.stopped || control()
            if (!wasInterrupted) matrix.syncCursor(cursor)
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = wasInterrupted)
        }

        var ingestWork = 0L
        for (f in extra) {
            ingestWork = saturatedAdd(ingestWork, 1L + factorDegree(f))
        }
        if (!control.fitsSymmetryWork(ingestWork)) {
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
        }
        for (f in extra) {
            PresolveMatrixCodec.ingestFactor(
                matrix = matrix,
                factor = f,
                isImplied = false,
                scan = control,
                foldSingleVar = false,
                markAsModified = true,
            )
        }
        matrix.syncCursor(cursor)
        return SymmetryBreakingResult(
            changed = true,
            infeasible = matrix.infeasible,
            interrupted = false,
            clippedValueSets = clips,
        )
    }

    private fun factorDegree(f: Factor): Long =
        f.intVars.size.toLong() + f.boolVars.size + f.variables.reals.size

    @Suppress("LongParameterList")
    private fun breakingsWithActive(
        problem: Problem,
        active: ActiveSymmetryColumns,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        objectiveRealVars: Set<Int>,
        cancellation: ExecutionControl,
        objective: LinearObjective?,
    ): List<Factor> {
        val heldInts = active.heldInts(objectiveIntVars)
        val heldBools = active.heldBools(objectiveBoolVars)
        val heldReals = active.heldReals(objectiveRealVars)
        val variableHeldInts = if (objective == null) heldInts else active.heldInts(emptySet())
        val variableHeldBools = if (objective == null) heldBools else active.heldBools(emptySet())
        val variableHeldReals = if (objective == null) heldReals else active.heldReals(emptySet())
        val discovered = findGenerators(
            problem, active, variableHeldInts, variableHeldBools, variableHeldReals, cancellation, objective,
        )
        val scalarLex = scalarTotalOrders(
            problem,
            discovered,
            variableHeldInts,
            variableHeldBools,
            objective,
            cancellation,
        )
        val valuePins = breakValueSymmetry(
            problem, active, heldInts, cancellation, chainPrecedence = true,
        )
        val extra = ArrayList<Factor>()
        val handlingGenerators = symmetryHandlingGenerators(problem, discovered)
        if (handlingGenerators.isNotEmpty()) {
            val order = objective?.let { cost ->
                val nInt = problem.numIntVars
                (0 until nInt + problem.numBoolVars).sortedBy { v ->
                    val coefficient = if (v < nInt) cost.intCoefficientValues.getOrElse(v) { 0L }
                    else cost.boolWeightValues.getOrElse(v - nInt) { 0L }
                    coefficient == 0L
                }.toIntArray()
            }
            extra.add(SymmetryHandling(handlingGenerators, order))
        }
        extra.addAll(scalarLex)
        extra.addAll(valuePins)
        return extra
    }

    // Mirrors direct scalar swaps into SymmetryHandling while the resulting dense permutation arrays stay compact;
    // when wide models would allocate megabytes for swaps already broken completely by `scalarTotalOrders`, only the
    // composite/coupled generators enter SymmetryHandling.
    private fun symmetryHandlingGenerators(
        problem: Problem,
        discovered: DiscoveredSymmetries,
    ): List<Pair<IntArray, IntArray>> {
        val swapCount = discovered.intSwaps.size.toLong() + discovered.boolSwaps.size.toLong()
        val discreteVars = problem.numIntVars.toLong() + problem.numBoolVars.toLong()
        val includeRedundantSwaps = swapCount > 0L &&
            saturatedMul(swapCount, discreteVars) <= SYMMETRY_REDUNDANT_HANDLING_ENTRY_LIMIT
        if (!includeRedundantSwaps) return discovered.generators.map { it.ints to it.bools }
        val out = ArrayList<Pair<IntArray, IntArray>>(discovered.generators.size + swapCount.toInt())
        for (g in discovered.generators) out.add(g.ints to g.bools)
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        for ((a, b) in discovered.intSwaps) {
            val ints = IntArray(nInt) { it }
            ints[a] = b
            ints[b] = a
            out.add(ints to IntArray(nBool) { it })
        }
        for ((a, b) in discovered.boolSwaps) {
            val bools = IntArray(nBool) { it }
            bools[a] = b
            bools[b] = a
            out.add(IntArray(nInt) { it } to bools)
        }
        return out
    }

    private fun captureSourceMatrixClips(
        matrix: PresolveMatrix,
        active: ActiveSymmetryColumns,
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

    private class MatrixSymmetryColumns(
        private val matrix: PresolveMatrix,
    ) : SymmetryColumns {
        private val cols = matrix.columns

        override fun finite(v: Int): IntDomain? = cols.closedIntDomainOrNull(v)

        override fun contains(v: Int, value: Long): Boolean = !cols.isIntValueExcluded(v, value)

        override fun seed(v: Int): RefineKey = finite(v)?.let(::domainSeed) ?: RefineKey(
            longArrayOf(
                SPACE_INT,
                SEED_OPEN_RANGE,
                if (cols.hasIntLower(v)) 1L else 0L,
                if (cols.hasIntLower(v)) cols.intLower(v) else 0L,
                if (cols.hasIntUpper(v)) 1L else 0L,
                if (cols.hasIntUpper(v)) cols.intUpper(v) else 0L,
            ),
        )

        override fun boolSeed(v: Int): RefineKey = fixedBoolSeed(cols.boolValueOrNull(v))

        override fun realSeed(r: Int): RefineKey {
            val lo = cols.realLower(r)
            val hi = cols.realUpper(r)
            return if (lo.isNaN() || hi.isNaN()) objectiveSeed(SPACE_REAL, r) else realRangeSeed(lo, hi)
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

    // Transpositions connecting a set generate its whole symmetric group, so ordering each union of verified
    // same-colour pairs keeps one representative per orbit. An exhausted budget only finds fewer.
    private fun transpositionOrders(
        problem: Problem,
        columns: SymmetryColumns,
        heldInts: Set<Int>,
        heldBools: Set<Int>,
        cancellation: ExecutionControl,
    ): List<Factor> {
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        val seedInt = Array(nInt) { v -> if (v in heldInts) objectiveSeed(SPACE_INT, v) else columns.seed(v) }
        val freeBools = (0 until nBool).count { it !in heldBools }
        val seeds = HashSet<RefineKey>()
        val sharedSeed = (0 until nInt).any { v -> v !in heldInts && !seeds.add(seedInt[v]) }
        if (!sharedSeed && freeBools < 2) return emptyList()
        val seedBool = Array(nBool) { v -> if (v in heldBools) objectiveSeed(SPACE_BOOL, v) else columns.boolSeed(v) }
        val incidence = SymmetryIncidence.build(problem, cancellation) ?: return emptyList()
        val colours = equitablePartition(
            problem, seedInt, seedBool, cancellation = cancellation, incidence = incidence,
        )
        if (cancellation()) return emptyList()
        val intMap = IntArray(nInt) { it }
        val boolMap = IntArray(nBool) { it }
        val mapping = VarRemap.borrowed(boolMap, intMap)
        val intInc = incidence.ints
        val boolInc = incidence.bools
        val extra = ArrayList<Factor>()
        for (cell in colourCells(colours.ints, heldInts)) {
            if (cancellation()) break
            for (group in verifiedGroups(problem, cell, intInc, intMap, mapping, cancellation)) {
                for (j in 0 until group.size - 1) {
                    extra.add(Linear(intArrayOf(1, -1), intArrayOf(group[j], group[j + 1]), LinearOp.LE, 0))
                }
            }
        }
        for (cell in colourCells(colours.bools, heldBools)) {
            if (cancellation()) break
            for (group in verifiedGroups(problem, cell, boolInc, boolMap, mapping, cancellation)) {
                for (j in 0 until group.size - 1) {
                    extra.add(Clause(intArrayOf(Lit.make(group[j], false), Lit.make(group[j + 1], true))))
                }
            }
        }
        return extra
    }

    private fun colourCells(colour: IntArray, held: Set<Int>): List<IntArray> {
        val cells = MutableIntObjectMap<IntArrayList>()
        for (v in colour.indices) if (v !in held) cells.getOrPut(colour[v]) { IntArrayList() }.add(v)
        val out = ArrayList<IntArray>()
        cells.forEach { _, members ->
            if (members.size >= 2) out.add(members.toIntArray())
        }
        out.sortBy { it[0] }
        return out
    }

    private fun verifiedGroups(
        problem: Problem,
        cell: IntArray,
        incident: Array<IntArrayList>,
        identity: IntArray,
        mapping: VarRemap,
        cancellation: ExecutionControl,
    ): List<IntArray> {
        val ds = IntDisjointSet(cell.size)
        var pairCost = 0L
        for (v in cell) pairCost += incident[v].size
        unionVerifiedPairs(ds, IntArray(cell.size) { it }, pairCost, cancellation) { i, j ->
            swapsOntoItself(problem, incident, cell[i], cell[j], identity, mapping)
        }
        return ds.groups().filter { it.size >= 2 }.map { group ->
            IntArray(group.size) { cell[group[it]] }.apply { sort() }
        }
    }

    // Only factors reading `a` or `b` can change under the swap. `identity` is restored before returning.
    private fun swapsOntoItself(
        problem: Problem,
        incident: Array<IntArrayList>,
        a: Int,
        b: Int,
        identity: IntArray,
        mapping: VarRemap,
    ): Boolean {
        val reading = (incident[a].toIntArray() + incident[b].toIntArray()).distinct()
        val factors = reading.map { problem.factors[it] }
        identity[a] = b
        identity[b] = a
        val swapped = PresolveShared.matchesMultiset(factors, PresolveShared.structuralKeyMultiset(factors)) {
            it.remap(mapping)
        }
        identity[a] = a
        identity[b] = b
        return swapped
    }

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
        cancellation: ExecutionControl,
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
            val internal = (0 until problem.numIntVars).filter { v ->
                if (v in objectiveIntVars) return@filter false
                val d = columns.finite(v) ?: return@filter false
                // Every value in `orbit` shares the same containing columns, so `sample in d` implies
                // `orbit ⊆ d`, and equality with `orbit` reduces to matching cardinalities.
                sample in d && d.valueCount == orbitSize
            }
            when {
                // Value precedence (Law and Lee, CP 2004): one representative per value-symmetry class
                // survives, strictly stronger than pinning a single variable. With one variable it degrades
                // to the single-variable pin. At most `seq.size` distinct values can appear in `seq`, so
                // orbits wider than `seq.size + 1` cap `seq` at the `seq.size`-th smallest value and chain
                // only the reachable prefix.
                chainPrecedence && internal.size >= 2 -> {
                    val seq = internal.toIntArray()
                    val capped = orbit.size > seq.size + 1
                    val chainCount = if (capped) seq.size - 1 else orbit.size - 1
                    val boundCount = if (capped) seq.size else 0
                    val emitWork = saturatedAdd(
                        saturatedMul(chainCount.toLong(), 1L + seq.size.toLong()),
                        saturatedMul(boundCount.toLong(), 2L),
                    )
                    val totalWork = saturatedAdd(reservedWork, emitWork)
                    if (!cancellation.fitsSymmetryWork(totalWork)) break
                    val sortedValues = if (isAscending(orbit)) orbit else orbit.sorted()
                    for (i in 0 until chainCount) {
                        extra.add(ValuePrecede(sortedValues[i], sortedValues[i + 1], seq))
                    }
                    if (capped) {
                        val upper = sortedValues[seq.size - 1]
                        for (v in seq) {
                            extra.add(Linear(longArrayOf(1), intArrayOf(v), LinearOp.LE, upper))
                        }
                    }
                    reservedWork = totalWork
                }

                internal.isNotEmpty() -> {
                    val totalWork = saturatedAdd(reservedWork, 2L)
                    if (!cancellation.fitsSymmetryWork(totalWork)) break
                    extra.add(Linear(longArrayOf(1), intArrayOf(internal[0]), LinearOp.EQ, orbit.min()))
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
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): List<List<Long>>? {
        if (problem.numIntVars == 0 || cancellation()) return null
        val active = (0 until problem.numIntVars).filter { columns.active(it) }
        if (active.isEmpty()) return null
        val allAnonymous = problem.factors.all { it.isValueAnonymous() }
        val keyWork: Long = if (!allAnonymous) {
            var keyCost = 0L
            for (f in problem.factors) {
                if (f is Linear && !f.isValueAnonymous()) return null
                keyCost += f.symmetryKeyWeight()
            }
            val cost = saturatedMul(keyCost, SYMMETRY_KEY_WORK_WEIGHT)
            if (!cancellation.fitsSymmetryWork(cost)) return null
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
            val sig = LongArrayList()
            for (x in active) if (columns.contains(x, value)) sig.add(x.toLong())
            if (!sig.isEmpty()) incidence.getOrPut(RefineKey(sig.toLongArray())) { ArrayList() }.add(value)
        }
        return incidence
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
        cancellation: ExecutionControl,
    ): SegmentResult {
        val starts = LongArrayList()
        starts.add(lo)
        for (x in active) {
            val d = columns.finite(x) ?: return SegmentResult.Fallback
            if (d.holeCount == 0L) {
                if (!cancellation.fitsSymmetryWork(2L) || cancellation()) return SegmentResult.Stopped
                if (d.min > lo) starts.add(d.min)
                if (d.max < hi) starts.add(d.max + 1)
                cancellation.charge(2L)
            } else if (d.valueCount < d.holeCount) {
                val needed = saturatedAdd(2L, saturatedMul(2L, d.valueCount))
                if (d.valueCount > Int.MAX_VALUE.toLong() ||
                    !cancellation.fitsSymmetryWork(needed) ||
                    cancellation()
                ) {
                    return SegmentResult.Stopped
                }
                val span = d.spanOrNull() ?: return SegmentResult.Stopped
                var hasRun = false
                var runStart = 0L
                var runEnd = 0L
                var count = 0L
                span.forEachValue { v ->
                    if (!hasRun) {
                        hasRun = true
                        runStart = v
                        runEnd = v
                    } else if (v == runEnd + 1L) {
                        runEnd = v
                    } else {
                        if (runStart > lo) starts.add(runStart)
                        if (runEnd < hi) starts.add(runEnd + 1L)
                        runStart = v
                        runEnd = v
                    }
                    count++
                    if ((count and 255L) == 0L) {
                        cancellation.charge(256L)
                        if (cancellation()) return SegmentResult.Stopped
                    }
                }
                if (hasRun) {
                    if (runStart > lo) starts.add(runStart)
                    if (runEnd < hi) starts.add(runEnd + 1L)
                }
                val rem = count and 255L
                if (rem > 0L) cancellation.charge(rem)
            } else {
                val needed = saturatedAdd(2L, saturatedMul(2L, d.holeCount))
                if (d.holeCount > Int.MAX_VALUE.toLong() ||
                    !cancellation.fitsSymmetryWork(needed) ||
                    cancellation()
                ) {
                    return SegmentResult.Stopped
                }
                if (d.min > lo) starts.add(d.min)
                if (d.max < hi) starts.add(d.max + 1)
                var count = 0L
                var cancelled = false
                d.forEachHole { hole ->
                    if (cancelled) return@forEachHole
                    if (hole > lo) starts.add(hole)
                    if (hole < hi) starts.add(hole + 1)
                    count++
                    if ((count and 255L) == 0L) {
                        cancellation.charge(256L)
                        if (cancellation()) cancelled = true
                    }
                }
                if (cancelled) return SegmentResult.Stopped
                val rem = count and 255L
                if (rem > 0L) cancellation.charge(rem)
            }
        }
        if (!cancellation.fitsSymmetryWork(starts.size.toLong()) || cancellation()) return SegmentResult.Stopped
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
            val sig = LongArrayList()
            for (x in active) if (columns.contains(x, start)) sig.add(x.toLong())
            if (sig.isEmpty()) continue
            val segLen = if (end - start < 0L || end - start == Long.MAX_VALUE) {
                Long.MAX_VALUE
            } else {
                end - start + 1L
            }
            if (segLen > Int.MAX_VALUE.toLong() || !cancellation.fitsSymmetryWork(segLen)) return SegmentResult.Stopped
            val values = incidence.getOrPut(RefineKey(sig.toLongArray())) { ArrayList() }
            var count = 0L
            for (value in start..end) {
                values.add(value)
                count++
                if ((count and 255L) == 0L) {
                    cancellation.charge(256L)
                    if (cancellation()) return SegmentResult.Ready(incidence)
                }
            }
            val rem = count and 255L
            if (rem > 0L) cancellation.charge(rem)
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

    private fun ExecutionControl.fitsSymmetryWork(work: Long): Boolean {
        if (fitsPresolveWork(work)) return true
        (this as? PresolveScan)?.stopped = true
        return false
    }

    private fun generatorRoundCost(problem: Problem): Long {
        var roundCost = 0L
        for (f in problem.factors) {
            roundCost += factorDegree(f) * f.symmetryKeyWeight()
        }
        return roundCost
    }

    // Individualization–refinement over the unified bool+int+real+factor colouring. Pure single-variable discrete
    // swaps are verified directly without full permutation allocation and emitted as scalar orders; remaining
    // composite or coupled generators are discovered over non-singleton blocks with step-0 profile filtering.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun findGenerators(
        problem: Problem,
        columns: SymmetryColumns,
        heldIntVars: Set<Int>,
        heldBoolVars: Set<Int>,
        heldRealVars: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        objective: LinearObjective? = null,
    ): DiscoveredSymmetries {
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        val nReal = problem.numRealVars
        if (nInt + nBool == 0 || cancellation()) return DiscoveredSymmetries.EMPTY

        if (!cancellation.fitsSymmetryWork(saturatedMul(generatorRoundCost(problem), SYMMETRY_KEY_WORK_WEIGHT))) {
            return DiscoveredSymmetries.EMPTY
        }

        val seedIntBase = Array(nInt) { v ->
            if (v in heldIntVars) objectiveSeed(SPACE_INT, v) else columns.seed(v)
                .withCoefficient(objective?.intCoefficientValues?.getOrElse(v) { 0L })
        }
        val seedBoolBase = Array(nBool) { v ->
            if (v in heldBoolVars) objectiveSeed(SPACE_BOOL, v) else columns.boolSeed(v)
                .withCoefficient(objective?.boolWeightValues?.getOrElse(v) { 0L })
        }
        val seedRealBase = Array(nReal) { r ->
            if (r in heldRealVars) {
                objectiveSeed(SPACE_REAL, r)
            } else {
                val coeff = objective?.realCoefficientValues?.getOrElse(r) { 0.0 }
                if (coeff != null && !coeff.isFinite()) {
                    objectiveSeed(SPACE_REAL, r)
                } else {
                    columns.realSeed(r).withRealCoefficient(coeff)
                }
            }
        }

        // Singleton discrete seeds cannot share a discrete orbit; avoid keying and refining asymmetric costs.
        if (seedIntBase.toSet().size == nInt && seedBoolBase.toSet().size == nBool) return DiscoveredSymmetries.EMPTY

        // Base equitable partition: only same-colour variables can be interchangeable.
        val incidence = SymmetryIncidence.build(problem, cancellation) ?: return DiscoveredSymmetries.EMPTY
        val partition = RefinementPartition.equitable(
            problem, seedIntBase, seedBoolBase, seedRealBase, cancellation, incidence,
        ) ?: return DiscoveredSymmetries.EMPTY
        if (cancellation()) return DiscoveredSymmetries.EMPTY

        val cells = MutableIntObjectMap<MutableList<Int>>()
        for (v in 0 until nInt) if (v !in heldIntVars) cells.getOrPut(partition.cellOf[v]) { ArrayList() }.add(v)
        for (v in 0 until nBool) {
            if (v !in heldBoolVars) cells.getOrPut(partition.cellOf[nInt + v]) { ArrayList() }.add(nInt + v)
        }
        val cellMembers = ArrayList<MutableList<Int>>(cells.size)
        cells.forEach { _, members -> if (members.size >= 2) cellMembers.add(members) }
        // Without a candidate discrete cell no discrete generator exists, so no factor is ever keyed.
        if (cellMembers.isEmpty()) return DiscoveredSymmetries.EMPTY

        if (cancellation.stoppedAfter(incidence.totalVars.toLong() + incidence.arcs)) return DiscoveredSymmetries.EMPTY
        val blocks = incidence.nonSingletonBlocks(partition)
        val baseNumCells = partition.numCells
        val verifier = SparseAutomorphismVerifier(
            problem = problem,
            incidence = incidence,
            seedIntBase = seedIntBase,
            seedBoolBase = seedBoolBase,
            seedRealBase = seedRealBase,
            objective = objective,
        )

        val gens = ArrayList<FullPerm>()
        val intSwaps = ArrayList<Pair<Int, Int>>()
        val boolSwaps = ArrayList<Pair<Int, Int>>()
        val discreteCount = nInt + nBool
        for (members in cellMembers) {
            if (cancellation()) break
            val sorted = members.sorted()
            val r = sorted[0]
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
                if (verifier.verifySingleDiscreteSwap(r, v, cancellation)) {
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
            val rBlockVars = blocks.compVars[rBlock]
            val step0Profile = SplitProfile.recorder()
            val step0Ref = refineStep0(partition, rBlockVars, rBlock, blocks.compOf, r, cancellation, step0Profile)
                ?: continue

            val candidates = IntArrayList()
            for (i in 0 until remaining.size) {
                if (cancellation()) break
                val v = remaining[i]
                val vIdx = index.getOrDefault(v, 0)
                if (orbit.connected(rIdx, vIdx)) continue
                val vBlock = blocks.compOf[v]
                val sameBlock = vBlock == rBlock
                if (!sameBlock && (
                        blocks.compVars[vBlock].size != rBlockVars.size ||
                            blocks.compFactorCounts[vBlock] != blocks.compFactorCounts[rBlock]
                        )
                ) {
                    continue
                }
                val vStep0 = refineStep0(
                    partition, blocks.compVars[vBlock], vBlock, blocks.compOf, v, cancellation, step0Profile.matcher(),
                ) ?: if (cancellation()) break else continue
                if (step0Ref.discreteLeaf != null && vStep0.discreteLeaf != null) {
                    val perm = verifier.verify(step0Ref.discreteLeaf, vStep0.discreteLeaf, sameBlock, cancellation)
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
            if (cancellation() || candidates.isEmpty()) continue

            // Stage 3: complete discretization only when candidates survive step 0 without becoming discrete.
            val refProfile = SplitProfile.recorder()
            val refLeaf = refineBlockToDiscrete(
                partition, rBlockVars, rBlock, blocks.compOf, baseNumCells, r, cancellation, refProfile,
            ) ?: continue
            for (i in 0 until candidates.size) {
                if (cancellation()) break
                val v = candidates[i]
                if (orbit.connected(rIdx, index.getOrDefault(v, 0))) continue
                val vBlock = blocks.compOf[v]
                val sameBlock = vBlock == rBlock
                val leaf = refineBlockToDiscrete(
                    partition, blocks.compVars[vBlock], vBlock, blocks.compOf, baseNumCells, v, cancellation,
                    refProfile.matcher(),
                ) ?: if (cancellation()) break else continue
                val perm = verifier.verify(refLeaf, leaf, sameBlock, cancellation)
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
        perm: FullPerm,
        index: MutableIntIntMap,
        orbit: IntDisjointSet,
    ) {
        for (i in 0 until moved.size) {
            val g = moved[i]
            if (g >= discreteCount) continue
            val gi = index.getOrDefault(g, -1)
            if (gi < 0) continue
            val img = if (g < nInt) perm.ints[g] else nInt + perm.bools[g - nInt]
            val imgi = index.getOrDefault(img, -1)
            if (imgi >= 0) orbit.union(gi, imgi)
        }
    }

    private class Step0Outcome(val discreteLeaf: IntArray?)

    @Suppress("LongParameterList", "ReturnCount")
    private fun refineStep0(
        partition: RefinementPartition,
        blockVars: IntArray,
        blockId: Int,
        blockOf: IntArray,
        firstIndiv: Int,
        cancellation: ExecutionControl,
        profile: SplitProfile,
    ): Step0Outcome? {
        val mark = partition.checkpoint()
        try {
            if (cancellation()) return null
            if (partition.cellLen[partition.cellOf[firstIndiv]] <= 1) return null
            partition.individualize(firstIndiv)
            if (partition.refine(cancellation, profile, blockId, blockOf) != RefineStatus.EQUITABLE) return null
            if (!profile.matchesEnd()) return null
            var allSingleton = true
            for (g in blockVars) {
                if (partition.cellLen[partition.cellOf[g]] > 1) {
                    allSingleton = false
                    break
                }
            }
            if (!allSingleton) return Step0Outcome(null)
            val sortedLeaf = IntArrayList(blockVars.size)
            sortedLeaf.addAll(blockVars)
            sortedLeaf.sortByIntKey { partition.cellStart[partition.cellOf[it]] }
            return Step0Outcome(sortedLeaf.toIntArray())
        } finally {
            partition.restoreTo(mark)
        }
    }

    // Individualizes `firstIndiv`, then prioritizes newly-split and smallest non-singleton cells within this
    // non-singleton block until every vertex of `blockVars` is singleton. Unrelated blocks never refine, and
    // the partition's undo trail restores the base equitable state in O(moved) time before returning.
    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun refineBlockToDiscrete(
        partition: RefinementPartition,
        blockVars: IntArray,
        blockId: Int,
        blockOf: IntArray,
        baseNumCells: Int,
        firstIndiv: Int,
        cancellation: ExecutionControl,
        profile: SplitProfile,
    ): IntArray? {
        val mark = partition.checkpoint()
        try {
            if (cancellation()) return null
            if (partition.cellLen[partition.cellOf[firstIndiv]] <= 1) return null
            partition.individualize(firstIndiv)
            if (partition.refine(cancellation, profile, blockId, blockOf) != RefineStatus.EQUITABLE) return null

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
                if (partition.refine(cancellation, profile, blockId, blockOf) != RefineStatus.EQUITABLE) return null
            }
            if (!profile.matchesEnd()) return null
            val sortedLeaf = IntArrayList(blockVars.size)
            sortedLeaf.addAll(blockVars)
            sortedLeaf.sortByIntKey { partition.cellStart[partition.cellOf[it]] }
            return sortedLeaf.toIntArray()
        } finally {
            partition.restoreTo(mark)
        }
    }

    // Verifies candidate block permutations and direct single-variable swaps using only the factors incident
    // to moved columns, avoiding full-model structural keying and array allocation for rejected candidates.
    private class SparseAutomorphismVerifier(
        private val problem: Problem,
        private val incidence: SymmetryIncidence,
        private val seedIntBase: Array<RefineKey>,
        private val seedBoolBase: Array<RefineKey>,
        private val seedRealBase: Array<RefineKey>,
        private val objective: LinearObjective?,
    ) {
        private val nInt = incidence.nInt
        private val nBool = incidence.nBool
        private val nReal = incidence.nReal
        private val discreteCount = incidence.discreteCount
        private val intMap = IntArray(nInt) { it }
        private val boolMap = IntArray(nBool) { it }
        private val realMap = IntArray(nReal) { it }
        private val mapping = VarRemap.borrowed(boolMap, intMap, realMap)
        private val factorStamp = IntArray(problem.factors.size)
        private var stamp = 0
        val movedVerts = IntArrayList()
        private val affectedFactors = ArrayList<Factor>()

        fun verifySingleDiscreteSwap(a: Int, b: Int, cancellation: ExecutionControl): Boolean {
            if (!matchesPair(a, b)) return false
            movedVerts.clear()
            movedVerts.add(a)
            movedVerts.add(b)
            val checkCost = collectAffectedFactors()
            if (cancellation.stoppedAfter(checkCost + 2L)) return false
            setImage(a, b)
            setImage(b, a)
            val ok = PresolveShared.matchesMultiset(
                affectedFactors,
                PresolveShared.structuralKeyMultiset(affectedFactors),
            ) { it.remap(mapping) }
            setImage(a, a)
            setImage(b, b)
            return ok
        }

        @Suppress("ReturnCount")
        fun verify(
            refLeaf: IntArray,
            leaf: IntArray,
            sameComp: Boolean,
            cancellation: ExecutionControl,
        ): FullPerm? {
            if (refLeaf.size != leaf.size) return null
            movedVerts.clear()
            for (i in refLeaf.indices) {
                val a = refLeaf[i]
                val b = leaf[i]
                if (!matchesPair(a, b)) return null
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

            applyMoved(refLeaf, leaf, sameComp)
            val ok = PresolveShared.matchesMultiset(
                affectedFactors,
                PresolveShared.structuralKeyMultiset(affectedFactors),
            ) { it.remap(mapping) }
            val perm = if (ok && !cancellation.stoppedAfter(nInt.toLong() + nBool + nReal)) {
                FullPerm(intMap.copyOf(), boolMap.copyOf(), realMap.copyOf())
            } else {
                null
            }
            restoreMoved()
            return perm
        }

        private fun matchesPair(a: Int, b: Int): Boolean = when {
            a < nInt && b < nInt ->
                seedIntBase[a] == seedIntBase[b] && preservesIntObjective(a, b)
            a in nInt until discreteCount && b in nInt until discreteCount ->
                seedBoolBase[a - nInt] == seedBoolBase[b - nInt] && preservesBoolObjective(a - nInt, b - nInt)
            a >= discreteCount && b >= discreteCount ->
                seedRealBase[a - discreteCount] == seedRealBase[b - discreteCount] &&
                    preservesRealObjective(a - discreteCount, b - discreteCount)
            else -> false
        }

        private fun preservesIntObjective(a: Int, b: Int): Boolean {
            val obj = objective ?: return true
            val ints = obj.intCoefficientValues
            return ints.getOrElse(a) { 0L } == ints.getOrElse(b) { 0L }
        }

        private fun preservesBoolObjective(a: Int, b: Int): Boolean {
            val obj = objective ?: return true
            val bools = obj.boolWeightValues
            return bools.getOrElse(a) { 0L } == bools.getOrElse(b) { 0L }
        }

        private fun preservesRealObjective(a: Int, b: Int): Boolean {
            val obj = objective ?: return true
            val reals = obj.realCoefficientValues
            val left = reals.getOrElse(a) { 0.0 }
            val right = reals.getOrElse(b) { 0.0 }
            return left.isFinite() && right.isFinite() && normalizeZeroBits(left) == normalizeZeroBits(right)
        }

        private fun collectAffectedFactors(): Long {
            if (stamp == Int.MAX_VALUE) {
                factorStamp.fill(0)
                stamp = 0
            }
            val currentStamp = ++stamp
            affectedFactors.clear()
            var weightSum = 0L
            for (i in 0 until movedVerts.size) {
                incidence.incident(movedVerts[i]).forEach { fi ->
                    if (factorStamp[fi] != currentStamp) {
                        factorStamp[fi] = currentStamp
                        val f = problem.factors[fi]
                        affectedFactors.add(f)
                        weightSum += f.symmetryKeyWeight()
                    }
                }
            }
            return affectedFactors.size.toLong() + saturatedMul(SYMMETRY_KEY_WORK_WEIGHT, weightSum)
        }

        private fun applyMoved(refLeaf: IntArray, leaf: IntArray, sameComp: Boolean) {
            for (i in refLeaf.indices) {
                val a = refLeaf[i]
                val b = leaf[i]
                if (sameComp && a == b) continue
                setImage(a, b)
                if (!sameComp) setImage(b, a)
            }
        }

        private fun restoreMoved() {
            for (i in 0 until movedVerts.size) {
                val g = movedVerts[i]
                setImage(g, g)
            }
        }

        private fun setImage(from: Int, to: Int) {
            when {
                from < nInt -> intMap[from] = to
                from < discreteCount -> boolMap[from - nInt] = to - nInt
                else -> realMap[from - discreteCount] = to - discreteCount
            }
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
        heldIntVars: Set<Int>,
        heldBoolVars: Set<Int>,
        objective: LinearObjective? = null,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): List<Factor> {
        val generators = discovered.generators
        if (generators.isEmpty() && discovered.intSwaps.isEmpty() && discovered.boolSwaps.isEmpty()) return emptyList()
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        val dsInt = IntDisjointSet(nInt)
        val dsBool = IntDisjointSet(nBool)
        val intTranspositions = IntDisjointSet(nInt)
        val boolTranspositions = IntDisjointSet(nBool)
        val intSwapEdges = ArrayList<Pair<Int, Int>>(discovered.intSwaps.size)
        val boolSwapEdges = ArrayList<Pair<Int, Int>>(discovered.boolSwaps.size)
        for ((a, b) in discovered.intSwaps) {
            dsInt.union(a, b)
            intSwapEdges.add(a to b)
        }
        for ((a, b) in discovered.boolSwaps) {
            dsBool.union(a, b)
            boolSwapEdges.add(a to b)
        }
        for (g in generators) {
            for (v in g.ints.indices) if (g.ints[v] != v) dsInt.union(v, g.ints[v])
            for (v in g.bools.indices) if (g.bools[v] != v) dsBool.union(v, g.bools[v])
            recordDiscreteTransposition(g, intSwapEdges, boolSwapEdges)
        }
        // Conjugating a single discrete transposition `(a b)` by any verified full automorphism `g` yields another
        // full automorphism whose discrete action is `(g(a) g(b))` while fixing every other discrete column.
        closeTranspositionsByConjugation(intTranspositions, intSwapEdges, generators) { it.ints }
        closeTranspositionsByConjugation(boolTranspositions, boolSwapEdges, generators) { it.bools }

        var lazyIncidence: SymmetryIncidence? = null
        val intMapId = IntArray(nInt) { it }
        val boolMapId = IntArray(nBool) { it }
        val realMapId = IntArray(problem.numRealVars) { it }
        val mapping = VarRemap.borrowed(boolMapId, intMapId, realMapId)
        fun swapAuto(isInt: Boolean, a: Int, b: Int): Boolean {
            if (objective != null) {
                val weights = if (isInt) objective.intCoefficientValues else objective.boolWeightValues
                if (weights.getOrElse(a) { 0L } != weights.getOrElse(b) { 0L }) return false
            }
            val inc = lazyIncidence ?: SymmetryIncidence.build(problem, cancellation)?.also { lazyIncidence = it }
                ?: return false
            val incident = if (isInt) inc.ints else inc.bools
            val reading = (incident[a].toIntArray() + incident[b].toIntArray()).distinct()
            val factors = reading.map { problem.factors[it] }
            val cost = factors.size.toLong() +
                saturatedMul(SYMMETRY_KEY_WORK_WEIGHT, factors.sumOf { it.symmetryKeyWeight() })
            if (cancellation.stoppedAfter(cost)) return false
            val map = if (isInt) intMapId else boolMapId
            map[a] = b
            map[b] = a
            val ok = PresolveShared.matchesMultiset(factors, PresolveShared.structuralKeyMultiset(factors)) {
                it.remap(mapping)
            }
            map[a] = a
            map[b] = b
            return ok
        }
        val extra = ArrayList<Factor>()
        val coveredInts = BooleanArray(nInt)
        for (orbit in dsInt.groups()) {
            if (orbit.size < 2 || orbit.any { it in heldIntVars }) continue
            val o = orbit.sorted()
            val allConnected = (0 until o.size - 1).all { intTranspositions.connected(o[it], o[it + 1]) }
            if (allConnected || (0 until o.size - 1).all { swapAuto(isInt = true, o[it], o[it + 1]) }) {
                for (v in o) coveredInts[v] = true
                for (j in 0 until o.size - 1) {
                    extra.add(Linear(intArrayOf(1, -1), intArrayOf(o[j], o[j + 1]), LinearOp.LE, 0))
                }
            }
        }
        for (group in intTranspositions.groups()) {
            if (group.size < 2 || group.any { it in heldIntVars || coveredInts[it] }) continue
            val o = group.sorted()
            for (j in 0 until o.size - 1) {
                extra.add(Linear(intArrayOf(1, -1), intArrayOf(o[j], o[j + 1]), LinearOp.LE, 0))
            }
        }
        val coveredBools = BooleanArray(nBool)
        for (orbit in dsBool.groups()) {
            if (orbit.size < 2 || orbit.any { it in heldBoolVars }) continue
            val o = orbit.sorted()
            val allConnected = (0 until o.size - 1).all { boolTranspositions.connected(o[it], o[it + 1]) }
            if (allConnected || (0 until o.size - 1).all { swapAuto(isInt = false, o[it], o[it + 1]) }) {
                for (v in o) coveredBools[v] = true
                for (j in 0 until o.size - 1) {
                    extra.add(Clause(intArrayOf(Lit.make(o[j], false), Lit.make(o[j + 1], true))))
                }
            }
        }
        for (group in boolTranspositions.groups()) {
            if (group.size < 2 || group.any { it in heldBoolVars || coveredBools[it] }) continue
            val o = group.sorted()
            for (j in 0 until o.size - 1) {
                extra.add(Clause(intArrayOf(Lit.make(o[j], false), Lit.make(o[j + 1], true))))
            }
        }
        return extra
    }

    private fun recordDiscreteTransposition(
        g: FullPerm,
        intEdges: MutableList<Pair<Int, Int>>,
        boolEdges: MutableList<Pair<Int, Int>>,
    ) {
        var intA = -1
        var intB = -1
        var intMoved = 0
        for (v in g.ints.indices) {
            if (g.ints[v] != v) {
                intMoved++
                if (intMoved == 1) intA = v else if (intMoved == 2) intB = v else return
            }
        }
        var boolA = -1
        var boolB = -1
        var boolMoved = 0
        for (v in g.bools.indices) {
            if (g.bools[v] != v) {
                boolMoved++
                if (boolMoved == 1) boolA = v else if (boolMoved == 2) boolB = v else return
            }
        }
        if (intMoved == 2 && boolMoved == 0 && g.ints[intA] == intB && g.ints[intB] == intA) {
            intEdges.add(intA to intB)
        } else if (boolMoved == 2 && intMoved == 0 && g.bools[boolA] == boolB && g.bools[boolB] == boolA) {
            boolEdges.add(boolA to boolB)
        }
    }

    private inline fun closeTranspositionsByConjugation(
        ds: IntDisjointSet,
        seedEdges: List<Pair<Int, Int>>,
        generators: List<FullPerm>,
        mapOf: (FullPerm) -> IntArray,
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
                if (!ds.connected(ga, gb)) {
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
