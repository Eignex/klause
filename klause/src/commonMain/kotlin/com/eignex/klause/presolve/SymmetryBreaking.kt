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
import com.eignex.klause.ir.intdomain.boundRestrictionWork
import com.eignex.klause.ir.values
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.saturatedMul

internal class SymmetryBreakingResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
    val clippedValueSets: Map<Int, IntDomain> = emptyMap(),
)

internal object SymmetryBreaking {

    fun sourceExaminesOnMatrix(matrix: PresolveMatrix): Boolean =
        matrix.numRealVars > 0 || (0 until matrix.numIntVars).any { !matrix.columns.isIntClosed(it) }

    fun supportsObjectiveSymmetriesOnMatrix(
        matrix: PresolveMatrix,
        objective: LinearObjective?,
        solutionSetSensitive: Boolean,
        modelBreaksSymmetry: Boolean,
    ): Boolean =
        objective != null && !solutionSetSensitive && !modelBreaksSymmetry &&
            matrix.numRealVars == 0 &&
            objective.realCoefficientValues.all { it == 0.0 }

    // Runs symmetry breaking (ordinary or objective-preserving) directly over PresolveMatrix, reading
    // active columns from matrix.occurrences and column state from matrix.columns, and ingesting newly
    // posted symmetry-breaking factors directly into the matrix without invalidating the session.
    fun breakOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        isFinite: Boolean,
        objectiveIntVars: Set<Int> = emptySet(),
        objectiveBoolVars: Set<Int> = emptySet(),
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
                objective = objective,
                useObjectiveSymmetry = useObjectiveSymmetry,
                solutionSetSensitive = solutionSetSensitive,
                modelBreaksSymmetry = modelBreaksSymmetry,
                control = scan,
            )
        }
    }

    @Suppress("LongParameterList")
    private fun breakOnMatrixWithScan(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        isFinite: Boolean,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        objective: LinearObjective?,
        useObjectiveSymmetry: Boolean,
        solutionSetSensitive: Boolean,
        modelBreaksSymmetry: Boolean,
        control: PresolveScan,
    ): SymmetryBreakingResult {
        val tuning = matrix.tuning
        val keyWorkWeight = tuning.symmetryKeyWorkWeight
        // Build lightweight live-factor snapshot reusing unmodified factors/origins directly.
        val liveFactors = ArrayList<Factor>(matrix.liveSlotCount)
        var roundCost = 0L
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            control.charge(1L)
            if ((slot and 63) == 0 && control()) {
                return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
            }
            val f = matrix.factorOrNull(slot) ?: matrix.originOrNull(slot)
            if (f != null) {
                liveFactors.add(f)
                roundCost += (f.intVars.size + f.boolVars.size).toLong() * f.structuralKeyWeight
            } else {
                val row = matrix.rowOrNull(slot) ?: continue
                for (emitted in PresolveMatrixCodec.materializeRow(row)) {
                    liveFactors.add(emitted)
                    roundCost += (emitted.intVars.size + emitted.boolVars.size).toLong() * emitted.structuralKeyWeight
                }
            }
            if (!control.fitsPresolveWork(saturatedMul(roundCost, keyWorkWeight))) {
                return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
            }
        }

        val view = Problem(
            numBoolVars = matrix.numBoolVars,
            numIntVars = matrix.numIntVars,
            declaredIntDomains = matrix.source.declaredIntDomains,
            factors = liveFactors.toTypedArray(),
            hasSymmetryBreaking = matrix.source.hasSymmetryBreaking,
            numRealVars = matrix.numRealVars,
            realLower = matrix.source.realLower,
            realUpper = matrix.source.realUpper,
            settings = matrix.source.settings,
            semantics = matrix.source.semantics,
        )

        val symCols = MatrixSymmetryColumns(matrix)
        val occ = matrix.occurrences
        if (control.stoppedAfter(matrix.numIntVars.toLong() + matrix.numBoolVars)) {
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
        }
        val readInts = BooleanArray(matrix.numIntVars) { occ.intDegree(it) > 0 }
        val readBools = BooleanArray(matrix.numBoolVars) { occ.boolDegree(it) > 0 }
        val active = ActiveSymmetryColumns(symCols, readInts, readBools)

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
            val added = ArrayList<Factor>()
            added.addAll(transpositionOrders(view, active, heldInts, heldBools, control, tuning))
            added.addAll(breakValueSymmetry(view, active, heldInts, control, chainPrecedence = false, tuning = tuning))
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
                if (control.stoppedAfter(ints.size.toLong() + bools.size)) {
                    return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = true)
                }
                val objInts = ints.indices.filter { ints[it] != 0L }.toSet()
                val objBools = bools.indices.filter { bools[it] != 0L }.toSet()
                extra = breakingsWithActive(view, active, objInts, objBools, control, obj, tuning)
            } else {
                extra = breakingsWithActive(view, active, objectiveIntVars, objectiveBoolVars, control, null, tuning)
            }
        }

        if (extra.isEmpty()) {
            val wasInterrupted = control.stopped || control()
            if (!wasInterrupted) matrix.syncCursor(cursor)
            return SymmetryBreakingResult(changed = false, infeasible = false, interrupted = wasInterrupted)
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

    private fun breakingsWithActive(
        problem: Problem,
        active: ActiveSymmetryColumns,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        cancellation: ExecutionControl,
        objective: LinearObjective?,
        tuning: PresolveTuning,
    ): List<Factor> {
        val heldInts = active.heldInts(objectiveIntVars)
        val heldBools = active.heldBools(objectiveBoolVars)
        val variableHeldInts = if (objective == null) heldInts else active.heldInts(emptySet())
        val variableHeldBools = if (objective == null) heldBools else active.heldBools(emptySet())
        val generators = findGenerators(
            problem, active, variableHeldInts, variableHeldBools, cancellation, objective, tuning,
        )
        val scalarLex = scalarTotalOrders(
            problem,
            generators,
            variableHeldInts,
            variableHeldBools,
            objective,
            cancellation,
            tuning.symmetryKeyWorkWeight,
        )
        val valuePins = breakValueSymmetry(
            problem, active, heldInts, cancellation, chainPrecedence = true, tuning = tuning,
        )
        val extra = ArrayList<Factor>()
        if (generators.isNotEmpty()) {
            val order = objective?.let { cost ->
                val nInt = problem.numIntVars
                (0 until nInt + problem.numBoolVars).sortedBy { v ->
                    val coefficient = if (v < nInt) cost.intCoefficientValues.getOrElse(v) { 0L }
                    else cost.boolWeightValues.getOrElse(v - nInt) { 0L }
                    coefficient == 0L
                }.toIntArray()
            }
            extra.add(SymmetryHandling(generators, order))
        }
        extra.addAll(scalarLex)
        extra.addAll(valuePins)
        return extra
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
    }

    // A source model whose every column is finite leaves the whole analysis to the finite lane, which sees the
    // same columns with root-propagated domains.
    fun sourceExamines(problem: Problem): Boolean {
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
        tuning: PresolveTuning,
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
        val (intColour, boolColour) = equitablePartition(
            problem, seedInt, seedBool, cancellation, incidence, tuning.symmetryKeyWorkWeight,
        )
        if (cancellation()) return emptyList()
        val intMap = IntArray(nInt) { it }
        val boolMap = IntArray(nBool) { it }
        val mapping = VarRemap.borrowed(boolMap, intMap)
        val extra = ArrayList<Factor>()
        for (cell in colourCells(intColour, heldInts)) {
            if (cancellation()) break
            for (group in verifiedGroups(problem, cell, incidence.ints, intMap, mapping, cancellation)) {
                for (j in 0 until group.size - 1) {
                    extra.add(Linear(intArrayOf(1, -1), intArrayOf(group[j], group[j + 1]), LinearOp.LE, 0))
                }
            }
        }
        for (cell in colourCells(boolColour, heldBools)) {
            if (cancellation()) break
            for (group in verifiedGroups(problem, cell, incidence.bools, boolMap, mapping, cancellation)) {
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
    private fun breakValueSymmetry(
        problem: Problem,
        columns: SymmetryColumns,
        objectiveIntVars: Set<Int>,
        cancellation: ExecutionControl,
        chainPrecedence: Boolean,
        tuning: PresolveTuning,
    ): List<Factor> {
        val orbits = verifiedValueOrbits(problem, columns, cancellation, tuning) ?: return emptyList()
        val extra = ArrayList<Factor>()
        for (orbit in orbits) {
            if (objectiveIntVars.any { columns.contains(it, orbit.first()) }) continue
            val orbitSet = LongHashSet()
            orbit.forEach { orbitSet.add(it) }
            val internal = (0 until problem.numIntVars)
                .filter { it !in objectiveIntVars && domainWithin(columns.finite(it), orbitSet) }
            when {
                // Value precedence (Law and Lee, CP 2004): one representative per value-symmetry class
                // survives, strictly stronger than pinning a single variable. With one variable it degrades
                // to the single-variable pin.
                chainPrecedence && internal.size >= 2 -> {
                    val sortedValues = orbit.sorted()
                    val seq = internal.toIntArray()
                    for (i in 0 until sortedValues.size - 1) {
                        extra.add(ValuePrecede(sortedValues[i], sortedValues[i + 1], seq))
                    }
                }

                internal.isNotEmpty() -> extra.add(
                    Linear(longArrayOf(1), intArrayOf(internal[0]), LinearOp.EQ, orbit.min()),
                )
            }
        }
        return extra
    }

    // Values grouped by domain incidence, then verified unless every factor is value-anonymous. Orbits of
    // size ≥ 2, or null when nothing is eligible; callers handle objective-variable exclusion.
    private fun verifiedValueOrbits(
        problem: Problem,
        columns: SymmetryColumns,
        cancellation: ExecutionControl = ExecutionControl.Never,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): List<List<Long>>? {
        if (problem.numIntVars == 0 || cancellation()) return null
        val active = (0 until problem.numIntVars).filter { columns.active(it) }
        if (active.isEmpty()) return null
        val allAnonymous = problem.factors.all { it.isValueAnonymous() }
        val keyWork: Long = if (!allAnonymous) {
            var keyCost = 0L
            for (f in problem.factors) {
                if (f is Linear && !f.isValueAnonymous()) return null
                keyCost += f.structuralKeyWeight.toLong()
            }
            val cost = saturatedMul(keyCost, tuning.symmetryKeyWorkWeight)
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
            val needed = 2L + 2L * d.holeCount
            if (!cancellation.fitsSymmetryWork(needed)) return SegmentResult.Stopped
            if (cancellation()) return SegmentResult.Stopped
            if (d.min > lo) starts.add(d.min)
            if (d.max < hi) starts.add(d.max + 1)
            d.forEachHole { hole ->
                if (hole > lo) starts.add(hole)
                if (hole < hi) starts.add(hole + 1)
            }
        }
        cancellation.charge(starts.size.toLong())
        if (cancellation()) return SegmentResult.Stopped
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
            if (!cancellation.fitsSymmetryWork(segLen)) return SegmentResult.Stopped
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

    private fun domainWithin(d: IntDomain?, values: LongHashSet): Boolean {
        if (d == null) return false
        for (v in d.min..d.max) {
            if (v !in d) continue
            if (v !in values) return false
        }
        return true
    }

    private fun ExecutionControl.fitsSymmetryWork(work: Long): Boolean {
        if (fitsPresolveWork(work)) return true
        (this as? PresolveScan)?.stopped = true
        return false
    }

    private fun generatorRoundCost(problem: Problem): Long {
        var roundCost = 0L
        for (f in problem.factors) {
            val deg = (f.intVars.size + f.boolVars.size).toLong()
            roundCost += deg * f.structuralKeyWeight
        }
        return roundCost
    }

    // Individualization–refinement over the unified variable+factor colouring. Unlike single transpositions
    // this finds composite symmetries and ones mixing bool and int variables; every returned
    // `(intMap, boolMap)` is a verified automorphism.
    @Suppress("LongParameterList")
    private fun findGenerators(
        problem: Problem,
        columns: SymmetryColumns,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        objective: LinearObjective? = null,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): List<Pair<IntArray, IntArray>> {
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        if (nInt + nBool == 0 || cancellation()) return emptyList()

        val keyWorkWeight = tuning.symmetryKeyWorkWeight
        if (!cancellation.fitsSymmetryWork(saturatedMul(generatorRoundCost(problem), keyWorkWeight))) {
            return emptyList()
        }

        val seedIntBase = Array(nInt) { v ->
            if (v in objectiveIntVars) objectiveSeed(SPACE_INT, v) else columns.seed(v)
                .withCoefficient(objective?.intCoefficientValues?.getOrElse(v) { 0L })
        }
        val seedBoolBase = Array(nBool) { v ->
            if (v in objectiveBoolVars) objectiveSeed(SPACE_BOOL, v) else columns.boolSeed(v)
                .withCoefficient(objective?.boolWeightValues?.getOrElse(v) { 0L })
        }

        // Singleton seeds cannot share an orbit; avoid keying and refining an asymmetric cost vector.
        if (seedIntBase.toSet().size == nInt && seedBoolBase.toSet().size == nBool) return emptyList()

        // Cells of the base equitable partition: only same-colour variables can be interchangeable.
        val incidence = SymmetryIncidence.build(problem, cancellation) ?: return emptyList()
        val (intColour, boolColour) = equitablePartition(
            problem, seedIntBase, seedBoolBase, cancellation, incidence, keyWorkWeight,
        )
        if (cancellation()) return emptyList()
        val cells = MutableIntObjectMap<MutableList<Int>>()
        for (v in 0 until nInt) if (v !in objectiveIntVars) cells.getOrPut(intColour[v]) { ArrayList() }.add(v)
        for (v in 0 until nBool) {
            if (v !in objectiveBoolVars) cells.getOrPut(boolColour[v]) { ArrayList() }.add(nInt + v)
        }
        val cellMembers = ArrayList<MutableList<Int>>(cells.size)
        cells.forEach { _, members -> if (members.size >= 2) cellMembers.add(members) }
        // Without a candidate cell no generator exists, so the model is never keyed.
        if (cellMembers.isEmpty()) return emptyList()
        val checkCost = automorphismCheckCost(problem, keyWorkWeight)
        if (!cancellation.fitsSymmetryWork(checkCost)) return emptyList()
        val base = PresolveShared.structuralKeyMultiset(problem.factors.asList())
        cancellation.charge(checkCost)
        if (cancellation()) return emptyList()

        val gens = ArrayList<Pair<IntArray, IntArray>>()
        for (members in cellMembers) {
            if (cancellation()) break
            val sorted = members.sorted()
            val r = sorted[0]
            val refLeaf = refineToDiscrete(
                problem, incidence, intColour, boolColour, r, cancellation, keyWorkWeight,
            ) ?: continue
            // Disjoint set over this cell's members tracks r's orbit under generators found so far, so
            // a member already in the orbit is skipped (it would only re-derive an existing element).
            val index = MutableIntIntMap()
            sorted.forEachIndexed { i, g -> index.put(g, i) }
            val orbit = IntDisjointSet(sorted.size)
            for (v in sorted) {
                if (v == r || cancellation()) continue
                if (orbit.connected(index.getOrDefault(r, 0), index.getOrDefault(v, 0))) continue
                val leaf = refineToDiscrete(
                    problem, incidence, intColour, boolColour, v, cancellation, keyWorkWeight,
                ) ?: continue
                val perm = buildPerm(refLeaf, leaf, nInt, nBool) ?: continue
                // A permutation maps solutions to solutions only if it also maps every column's values onto
                // its image's, which the factor check below does not see; the seeds are those values.
                if ((0 until nInt).any { seedIntBase[it] != seedIntBase[perm.first[it]] }) continue
                if ((0 until nBool).any { seedBoolBase[it] != seedBoolBase[perm.second[it]] }) continue
                if (cancellation.stoppedAfter(checkCost + if (objective == null) 0 else nInt + nBool)) break
                if (!preservesObjective(objective, perm.first, perm.second)) continue
                if (!isAutomorphism(problem, base, perm.second, perm.first)) continue
                gens.add(perm)
                index.forEach { g, gi ->
                    val img = if (g < nInt) perm.first[g] else nInt + perm.second[g - nInt]
                    if (index.containsKey(img)) orbit.union(gi, index.getOrDefault(img, 0))
                }
            }
        }
        return gens
    }

    // Individualizes `firstIndiv` (int `v` is id `v`, bool `v` is `nInt + v`), then the lowest vertex of the
    // lowest non-singleton cell until discrete. Both rules are canonical, so leaves are comparable labelings.
    // Returns `leaf(rank) = globalVertex`, or null when the budget runs out.
    @Suppress("ReturnCount", "LongParameterList")
    private fun refineToDiscrete(
        problem: Problem,
        incidence: SymmetryIncidence,
        intBaseColour: IntArray,
        boolBaseColour: IntArray,
        firstIndiv: Int,
        cancellation: ExecutionControl = ExecutionControl.Never,
        keyWorkWeight: Long = PresolveTuning.DEFAULT.symmetryKeyWorkWeight,
    ): IntArray? {
        val nInt = problem.numIntVars
        val nBool = problem.numBoolVars
        val n = nInt + nBool
        val seedInt = Array(nInt) { partitionSeed(SPACE_INT, intBaseColour[it]) }
        val seedBool = Array(nBool) { partitionSeed(SPACE_BOOL, boolBaseColour[it]) }
        fun individualize(globalV: Int, step: Int) {
            if (globalV < nInt) {
                seedInt[globalV] = RefineKey(longArrayOf(SPACE_INT, SEED_INDIVIDUALIZED, step.toLong()))
            } else {
                seedBool[globalV - nInt] = RefineKey(longArrayOf(SPACE_BOOL, SEED_INDIVIDUALIZED, step.toLong()))
            }
        }
        individualize(firstIndiv, 0)
        var step = 1
        while (true) {
            // A fired presolve cancellation means the partition below may be partial, so abandon this leaf.
            // A partial partition that is already discrete is the equitable one, since refinement cannot split a singleton.
            if (cancellation()) return null
            val (ic, bc) = equitablePartition(
                problem, seedInt, seedBool, cancellation, incidence, keyWorkWeight,
            )
            if (cancellation()) return null
            val leaf = IntArray(n) { -1 }
            val cellSize = IntArray(n)
            for (v in 0 until nInt) {
                leaf[ic[v]] = v
                cellSize[ic[v]]++
            }
            for (v in 0 until nBool) {
                leaf[bc[v]] = nInt + v
                cellSize[bc[v]]++
            }
            var target = -1
            for (c in 0 until n) {
                if (cellSize[c] > 1) {
                    target = c
                    break
                }
            }
            if (target == -1) return leaf
            var chosen = Int.MAX_VALUE
            for (v in 0 until nInt) if (ic[v] == target && v < chosen) chosen = v
            for (v in 0 until nBool) if (bc[v] == target && nInt + v < chosen) chosen = nInt + v
            // Refinement only splits cells; retain those splits instead of reconstructing them from the root seeds.
            for (v in 0 until nInt) seedInt[v] = partitionSeed(SPACE_INT, ic[v])
            for (v in 0 until nBool) seedBool[v] = partitionSeed(SPACE_BOOL, bc[v])
            individualize(chosen, step)
            step++
        }
    }

    // Null if a rank pairs an int with a bool vertex.
    private fun buildPerm(refLeaf: IntArray, leaf: IntArray, nInt: Int, nBool: Int): Pair<IntArray, IntArray>? {
        val intMap = IntArray(nInt) { it }
        val boolMap = IntArray(nBool) { it }
        for (i in refLeaf.indices) {
            val a = refLeaf[i]
            val b = leaf[i]
            when {
                a < nInt && b < nInt -> intMap[a] = b
                a >= nInt && b >= nInt -> boolMap[a - nInt] = b - nInt
                else -> return null
            }
        }
        return intMap to boolMap
    }

    // When every adjacent single transposition of an orbit is an automorphism, `o₀ ≤ o₁ ≤ …` is sound and
    // strictly stronger than the generator lex. A lockstep matrix orbit fails that check and is left to the
    // row-wise generator lex.
    @Suppress("LongParameterList")
    private fun scalarTotalOrders(
        problem: Problem,
        generators: List<Pair<IntArray, IntArray>>,
        objectiveIntVars: Set<Int>,
        objectiveBoolVars: Set<Int>,
        objective: LinearObjective? = null,
        cancellation: ExecutionControl = ExecutionControl.Never,
        keyWorkWeight: Long = PresolveTuning.DEFAULT.symmetryKeyWorkWeight,
    ): List<Factor> {
        // Skips building the (potentially expensive) structural-key multiset when there is nothing to order.
        if (generators.isEmpty()) return emptyList()
        val base = PresolveShared.structuralKeyMultiset(problem.factors.asList())
        val checkCost = automorphismCheckCost(problem, keyWorkWeight)
        val dsInt = IntDisjointSet(problem.numIntVars)
        val dsBool = IntDisjointSet(problem.numBoolVars)
        for ((intMap, boolMap) in generators) {
            for (v in intMap.indices) if (intMap[v] != v) dsInt.union(v, intMap[v])
            for (v in boolMap.indices) if (boolMap[v] != v) dsBool.union(v, boolMap[v])
        }
        val intMapId = IntArray(problem.numIntVars) { it }
        val boolMapId = IntArray(problem.numBoolVars) { it }
        fun swapAuto(map: IntArray, a: Int, b: Int): Boolean {
            if (cancellation.stoppedAfter(checkCost + problem.numIntVars + problem.numBoolVars)) return false
            map[a] = b
            map[b] = a
            val ok = preservesObjective(objective, intMapId, boolMapId) &&
                isAutomorphism(problem, base, boolMapId, intMapId)
            map[a] = a
            map[b] = b
            return ok
        }
        val extra = ArrayList<Factor>()
        for (orbit in dsInt.groups()) {
            if (orbit.size < 2 || orbit.any { it in objectiveIntVars }) continue
            val o = orbit.sorted()
            if ((0 until o.size - 1).all { swapAuto(intMapId, o[it], o[it + 1]) }) {
                for (j in 0 until o.size - 1) {
                    extra.add(Linear(intArrayOf(1, -1), intArrayOf(o[j], o[j + 1]), LinearOp.LE, 0))
                }
            }
        }
        for (orbit in dsBool.groups()) {
            if (orbit.size < 2 || orbit.any { it in objectiveBoolVars }) continue
            val o = orbit.sorted()
            if ((0 until o.size - 1).all { swapAuto(boolMapId, o[it], o[it + 1]) }) {
                for (j in 0 until o.size - 1) {
                    extra.add(Clause(intArrayOf(Lit.make(o[j], false), Lit.make(o[j + 1], true))))
                }
            }
        }
        return extra
    }

    private fun preservesObjective(objective: LinearObjective?, intMap: IntArray, boolMap: IntArray): Boolean {
        if (objective == null) return true
        val ints = objective.intCoefficientValues
        val bools = objective.boolWeightValues
        return intMap.indices.all { ints.getOrElse(it) { 0L } == ints.getOrElse(intMap[it]) { 0L } } &&
            boolMap.indices.all { bools.getOrElse(it) { 0L } == bools.getOrElse(boolMap[it]) { 0L } }
    }

    // A check remaps and rekeys every factor.
    private fun automorphismCheckCost(problem: Problem, keyWorkWeight: Long): Long =
        problem.factors.size + keyWorkWeight * problem.factors.sumOf { it.structuralKeyWeight.toLong() }

    private fun isAutomorphism(
        problem: Problem,
        base: Map<StructuralKey, Int>,
        boolMap: IntArray,
        intMap: IntArray,
    ): Boolean {
        val mapping = VarRemap.borrowed(boolMap, intMap)
        return PresolveShared.matchesMultiset(problem.factors.asList(), base) { it.remap(mapping) }
    }

    // Charges `pairCost` per pair tested, skipping pairs already connected.
    private inline fun unionVerifiedPairs(
        ds: IntDisjointSet,
        scope: IntArray,
        pairCost: Long,
        cancellation: ExecutionControl = ExecutionControl.Never,
        verify: (Int, Int) -> Boolean,
    ) {
        for (i in scope.indices) {
            for (j in i + 1 until scope.size) {
                // Each pair may re-key the whole factor set, so the budget is polled per pair; bailing keeps
                // the unions found so far.
                if (cancellation()) return
                val u = scope[i]
                val v = scope[j]
                if (ds.connected(u, v)) continue
                cancellation.charge(pairCost)
                if (verify(u, v)) ds.union(u, v)
            }
        }
    }
}
