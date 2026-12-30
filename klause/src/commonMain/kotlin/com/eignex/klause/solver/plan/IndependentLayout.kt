package com.eignex.klause.solver.plan

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet

internal class IndependentSourceProjection(
    val source: Problem,
    val selection: PreparedFactorProjections,
    val factors: IntArray,
    val bools: IntArray,
    val ints: IntArray,
    val reals: IntArray,
    val softClauses: ProjectedSoftClauses? = null,
)

internal class ProjectedSoftClauses(val literals: Array<IntArray>, val weights: LongArray)

internal open class IndependentCoordinates(val bools: IntArray, val ints: IntArray, val reals: IntArray)

internal class GroupCoordinates(
    val factors: IntArray,
    bools: IntArray,
    ints: IntArray,
    reals: IntArray,
    val softClauses: IntArray = emptyIntArray(),
) : IndependentCoordinates(bools, ints, reals)

internal class GroupLayout(
    val groups: List<GroupCoordinates>,
    val unusedBools: IntArray,
    val unusedInts: IntArray,
    val unusedReals: IntArray,
)

// A group lists its factors, then the soft clauses of [weighted] numbered from the factor count on.
internal class IndependentLayout(
    val selection: PreparedFactorProjections,
    val groups: List<IntArray>,
    val stats: IndependentComponentStats,
    val weighted: WeightedClauseSource? = null,
)

internal fun PreparedFactorProjections.independentLayout(
    cancellation: ExecutionControl,
    budget: PresolveBudget? = null,
    lane: PresolveLane = PresolveLane.SOURCE,
    weighted: WeightedClauseSource? = null,
): IndependentLayout = budget.observePreparation(
    PresolvePreparationStage.COMPONENT_LAYOUT, lane, problem, cancellation,
) { stop, observation ->
    val count = DetectionCount()
    val groups = independentGroups(stop, count, weighted)
    if (groups == null) observation.preparationInterrupted()
    val blocks = if (count.connected) 1 else groups?.size
    IndependentLayout(this, groups.orEmpty(), IndependentComponentStats(blocks, count.work), weighted)
}

private class DetectionCount(var work: Long = 0L, var connected: Boolean = false)

internal fun PreparedFactorProjections.independentFactorGroups(stop: ExecutionControl): List<IntArray>? =
    independentGroups(stop, null, null)

private fun PreparedFactorProjections.independentGroups(
    stop: ExecutionControl,
    count: DetectionCount?,
    weighted: WeightedClauseSource?,
): List<IntArray>? {
    val source = problem
    if (stop()) return null
    if (weighted != null && (source.numIntVars != 0 || source.numRealVars != 0 ||
            source.numBoolVars != weighted.problem.numBoolVars)
    ) {
        return emptyList()
    }
    val totalItems = source.numFactors.toLong() + (weighted?.numSoftClauses ?: 0)
    if (totalItems > Int.MAX_VALUE) return emptyList()
    val items = totalItems.toInt()
    val width = totalItems + source.numBoolVars + source.numIntVars + source.numRealVars
    if (count != null) count.work = width
    if (stop.stoppedAfter(width)) return null
    if (items == 0) return emptyList()
    var groups = items
    val targets = if (hasEncoderRequirements) providers.encodingTargets.toTypedArray() else emptyArray()
    val hasInts = source.numIntVars > 0
    val hasReals = source.numRealVars > 0
    val sets = IntDisjointSet(items)
    val boolFactors = IntArray(source.numBoolVars) { -1 }
    val intFactors = IntArray(source.numIntVars) { -1 }
    val realFactors = IntArray(source.numRealVars) { -1 }
    fun connect(owners: IntArray, variable: Int, item: Int) {
        val previous = owners[variable]
        if (previous < 0) {
            owners[variable] = item
        } else {
            val rf = sets.find(item)
            val rp = sets.find(previous)
            if (rf != rp) {
                sets.union(rf, rp)
                groups--
            }
        }
    }
    ScanMeter(stop).use { scan ->
        fun visit(): Boolean {
            if (count != null) count.work++
            return scan.visit(1)
        }
        val factors = source.factors
        for (index in factors.indices) {
            if (!visit()) return null
            val factor = factors[index]
            if (factor is Clause && !factor.tautological) {
                val lits = factor.literals
                for (k in lits.indices) {
                    if (!visit()) return null
                    connect(boolFactors, Lit.variable(lits[k]), index)
                }
            } else {
                for (variable in factor.boolVars) {
                    if (!visit()) return null
                    connect(boolFactors, variable, index)
                }
                if (hasInts) {
                    for (variable in factor.intVars) {
                        if (!visit()) return null
                        connect(intFactors, variable, index)
                    }
                }
                if (hasReals) {
                    for (variable in factor.variables.reals) {
                        if (!visit()) return null
                        connect(realFactors, variable, index)
                    }
                }
            }
            for (target in targets) {
                val encoder = encoder(index, target)
                for (id in encoder.requiredBooleans.keys) {
                    if (!visit()) return null
                    if (id.index !in boolFactors.indices) return emptyList()
                    connect(boolFactors, id.index, index)
                }
                for (id in encoder.requiredIntegers) {
                    if (!visit()) return null
                    if (id.index !in intFactors.indices) return emptyList()
                    connect(intFactors, id.index, index)
                }
            }
        }
        if (weighted != null) {
            for (soft in 0 until weighted.numSoftClauses) {
                if (!visit()) return null
                if (weighted.softWeights[soft] < 0L) return emptyList()
                for (lit in weighted.softLiterals[soft]) {
                    if (!visit()) return null
                    val variable = Lit.variable(lit)
                    if (variable !in boolFactors.indices) return emptyList()
                    connect(boolFactors, variable, source.numFactors + soft)
                }
            }
        }
        if (!scan.check()) return null
        if (groups == 1) {
            // Only the unsupported-source checker needs the actual indices for a connected model.
            if (count == null) return listOf(IntArray(items) { it })
            count.connected = true
            return emptyList()
        }
        val sizes = IntArray(items)
        for (index in 0 until items) {
            if (!visit()) return null
            sizes[sets.find(index)]++
        }
        val result = ArrayList<IntArray>(groups)
        val offsets = IntArray(groups)
        for (index in 0 until items) {
            if (!visit()) return null
            val representative = sets.find(index)
            if (sizes[representative] > 0) {
                result.add(IntArray(sizes[representative]))
                sizes[representative] = -result.size
            }
            val group = -sizes[representative] - 1
            result[group][offsets[group]++] = index
        }
        return result.takeIf { scan.check() }
    }
}

// Collects the ids of one kind group by group, each id in the first group that reads it.
private class GroupIds(size: Int) {
    private val seen = BooleanArray(size)
    private val group = IntArrayList()

    fun add(id: Int) {
        if (seen[id]) return
        seen[id] = true
        group.add(id)
    }

    fun takeGroup(): IntArray = group.toIntArray().also { group.clear() }

    fun takeUnread(): IntArray {
        for (id in seen.indices) add(id)
        return takeGroup()
    }
}

internal fun PreparedFactorProjections.extractGroupLayout(
    groups: List<IntArray>,
    stop: ExecutionControl,
    weighted: WeightedClauseSource? = null,
): GroupLayout? {
    if (groups.isEmpty()) return GroupLayout(emptyList(), IntArray(0), IntArray(0), IntArray(0))
    val source = problem
    val bools = GroupIds(source.numBoolVars)
    val ints = GroupIds(source.numIntVars)
    val reals = GroupIds(source.numRealVars)
    ScanMeter(stop).use { scan ->
        val extracted = ArrayList<GroupCoordinates>(groups.size)
        for (items in groups) {
            val hard = items.countFactors(source.numFactors)
            val indices = if (hard == items.size) items else items.copyOf(hard)
            val soft = IntArray(items.size - hard) { items[hard + it] - source.numFactors }
            if (!readCoordinates(indices, scan, bools::add, ints::add, reals::add)) return null
            for (clause in soft) {
                val lits = requireNotNull(weighted).softLiterals[clause]
                if (!scan.visit(1L + lits.size)) return null
                for (lit in lits) bools.add(Lit.variable(lit))
            }
            extracted.add(GroupCoordinates(indices, bools.takeGroup(), ints.takeGroup(), reals.takeGroup(), soft))
        }
        if (!scan.visit(source.numBoolVars.toLong() + source.numIntVars + source.numRealVars)) return null
        val layout = GroupLayout(extracted, bools.takeUnread(), ints.takeUnread(), reals.takeUnread())
        return layout.takeIf { scan.check() }
    }
}

private fun IntArray.countFactors(numFactors: Int): Int {
    var count = size
    while (count > 0 && this[count - 1] >= numFactors) count--
    return count
}

internal fun PreparedFactorProjections.projectGroup(
    group: GroupCoordinates,
    stop: ExecutionControl,
): IndependentSourceProjection? = projectGroups(listOf(group), stop)?.single()

internal fun PreparedFactorProjections.projectGroups(
    groups: List<GroupCoordinates>,
    stop: ExecutionControl,
    weighted: WeightedClauseSource? = null,
): List<IndependentSourceProjection>? {
    if (groups.isEmpty()) return emptyList()
    val mapping = problem.componentMapping(groups, stop) ?: return null
    return groups.map { group ->
        val soft = if (weighted == null || group.softClauses.isEmpty()) null
        else weighted.projectSoftClauses(group.softClauses, mapping, stop) ?: return null
        componentSource(group.factors, group, mapping, stop, soft) ?: return null
    }
}

private fun WeightedClauseSource.projectSoftClauses(
    clauses: IntArray,
    mapping: VarRemap,
    stop: ExecutionControl,
): ProjectedSoftClauses? = ScanMeter(stop).use { scan ->
    val literals = Array(clauses.size) { index ->
        val original = softLiterals[clauses[index]]
        if (!scan.visit(1L + original.size)) return null
        IntArray(original.size) { Lit.make(mapping.bool(Lit.variable(original[it])), Lit.isPositive(original[it])) }
    }
    ProjectedSoftClauses(literals, LongArray(clauses.size) { softWeights[clauses[it]] }).takeIf { scan.check() }
}

internal fun PreparedFactorProjections.projectBlocks(
    groups: List<IntArray>,
    stop: ExecutionControl,
    includeUnused: Boolean = true,
): List<IndependentSourceProjection>? {
    if (groups.isEmpty()) return emptyList()
    val coordinates = groups.map { componentCoordinates(it, stop) ?: return null }.toMutableList()

    // A declaration can contribute to the objective even when no surviving factor reads it.
    fun withUnused(size: Int, select: (IndependentCoordinates) -> IntArray): IntArray {
        val first = select(coordinates.first())
        if (coordinates.sumOf { select(it).size } == size) return first
        val used = BooleanArray(size)
        for (block in coordinates) for (id in select(block)) used[id] = true
        return first + used.indices.filterNot { used[it] }.toIntArray()
    }
    if (stop.stoppedAfter(problem.numBoolVars.toLong() + problem.numIntVars + problem.numRealVars)) return null
    if (includeUnused) coordinates[0] = IndependentCoordinates(
        withUnused(problem.numBoolVars) { it.bools },
        withUnused(problem.numIntVars) { it.ints },
        withUnused(problem.numRealVars) { it.reals },
    )
    val mapping = problem.componentMapping(coordinates, stop) ?: return null
    return groups.mapIndexed { index, indices ->
        componentSource(indices, coordinates[index], mapping, stop) ?: return null
    }
}

internal fun IndependentSourceProjection.objective(source: LinearObjective): LinearObjective = LinearObjective(
    boolWeights = LongArray(bools.size) { source.boolWeightValues.getOrElse(bools[it]) { 0L } },
    intCoefficients = LongArray(ints.size) { source.intCoefficientValues.getOrElse(ints[it]) { 0L } },
    realCoefficients = DoubleArray(reals.size) { source.realCoefficientValues.getOrElse(reals[it]) { 0.0 } },
)

internal fun LinearObjective.weighs(bools: IntArray, ints: IntArray, reals: IntArray): Boolean =
    bools.any { boolWeightValues.getOrElse(it) { 0L } != 0L } ||
        ints.any { intCoefficientValues.getOrElse(it) { 0L } != 0L } ||
        reals.any { realCoefficientValues.getOrElse(it) { 0.0 } != 0.0 }

// Merges the groups without an objective into one, then the tiny ones once more than [minGroups] remain, so
// that hundreds of trivial blocks do not each pay preparation and startup. A null [hasObjective] states that
// no group has one and keeps the feasibility groups apart.
internal inline fun <G> compactGroups(
    groups: List<G>,
    minGroups: Int,
    noinline hasObjective: ((G) -> Boolean)?,
    isTiny: (G) -> Boolean,
    merge: (List<G>) -> G,
): ArrayList<G> {
    val compacted = ArrayList<G>()
    var remaining = groups
    if (hasObjective != null) {
        val (weighted, unweighted) = groups.partition(hasObjective)
        if (unweighted.size > 1) compacted.add(merge(unweighted)) else compacted.addAll(unweighted)
        remaining = weighted
    }
    if (remaining.size <= minGroups) return compacted.apply { addAll(remaining) }
    val (tiny, large) = remaining.partition(isTiny)
    compacted.addAll(large)
    if (tiny.size > 1) compacted.add(merge(tiny)) else compacted.addAll(tiny)
    return compacted
}

internal fun mergeGroups(groups: List<GroupCoordinates>): GroupCoordinates {
    val factors = IntArrayList()
    val bools = IntArrayList()
    val ints = IntArrayList()
    val reals = IntArrayList()
    val softClauses = IntArrayList()
    for (group in groups) {
        for (f in group.factors) factors.add(f)
        for (b in group.bools) bools.add(b)
        for (x in group.ints) ints.add(x)
        for (r in group.reals) reals.add(r)
        for (c in group.softClauses) softClauses.add(c)
    }
    return GroupCoordinates(
        factors.toIntArray(), bools.toIntArray(), ints.toIntArray(), reals.toIntArray(), softClauses.toIntArray(),
    )
}

// Visits every variable the factors or their encoders read; false once the scan is stopped.
private inline fun PreparedFactorProjections.readCoordinates(
    indices: IntArray,
    scan: ScanMeter,
    onBool: (Int) -> Unit,
    onInt: (Int) -> Unit,
    onReal: (Int) -> Unit,
): Boolean {
    val targets = if (hasEncoderRequirements) providers.encodingTargets.toTypedArray() else emptyArray()
    val hasInts = problem.numIntVars > 0
    val hasReals = problem.numRealVars > 0
    val factors = problem.factors
    for (index in indices) {
        val factor = factors[index]
        if (factor is Clause && !factor.tautological) {
            val lits = factor.literals
            if (!scan.visit(1L + lits.size)) return false
            for (lit in lits) onBool(Lit.variable(lit))
        } else {
            val bvs = factor.boolVars
            val ivs = if (hasInts) factor.intVars else emptyIntArray()
            val rvs = if (hasReals) factor.variables.reals else emptyIntArray()
            if (!scan.visit(1L + bvs.size + ivs.size + rvs.size)) return false
            for (id in bvs) onBool(id)
            for (id in ivs) onInt(id)
            for (id in rvs) onReal(id)
        }
        for (target in targets) {
            val encoder = encoder(index, target)
            for (id in encoder.requiredBooleans.keys) {
                if (!scan.visit(1)) return false
                onBool(id.index)
            }
            for (id in encoder.requiredIntegers) {
                if (!scan.visit(1)) return false
                onInt(id.index)
            }
        }
    }
    return true
}

private fun PreparedFactorProjections.componentCoordinates(
    indices: IntArray,
    stop: ExecutionControl,
): IndependentCoordinates? {
    val bools = LinkedHashSet<Int>()
    val ints = LinkedHashSet<Int>()
    val reals = LinkedHashSet<Int>()
    ScanMeter(stop).use { scan ->
        if (!readCoordinates(indices, scan, { bools.add(it) }, { ints.add(it) }, { reals.add(it) })) return null
        if (!scan.check()) return null
        return IndependentCoordinates(bools.toIntArray(), ints.toIntArray(), reals.toIntArray())
    }
}

private fun Problem.componentMapping(groups: List<IndependentCoordinates>, stop: ExecutionControl): VarRemap? {
    ScanMeter(stop).use { scan ->
        if (!scan.visit(numBoolVars.toLong() + numIntVars + numRealVars)) return null
        val bools = IntArray(numBoolVars) { -1 }
        val ints = IntArray(numIntVars) { -1 }
        val reals = IntArray(numRealVars) { -1 }
        // Disjoint components can share one immutable lookup into their separate local id ranges.
        for (group in groups) {
            if (!scan.visit(group.bools.size.toLong() + group.ints.size + group.reals.size)) return null
            group.bools.forEachIndexed { local, id -> bools[id] = local }
            group.ints.forEachIndexed { local, id -> ints[id] = local }
            group.reals.forEachIndexed { local, id -> reals[id] = local }
        }
        return if (scan.check()) VarRemap(bools, ints, reals) else null
    }
}

internal fun PreparedFactorProjections.componentSource(
    indices: IntArray,
    stop: ExecutionControl,
): IndependentSourceProjection? {
    val coordinates = componentCoordinates(indices, stop) ?: return null
    val mapping = problem.componentMapping(listOf(coordinates), stop) ?: return null
    return componentSource(indices, coordinates, mapping, stop)
}

private fun PreparedFactorProjections.componentSource(
    indices: IntArray,
    coordinates: IndependentCoordinates,
    mapping: VarRemap,
    stop: ExecutionControl,
    softClauses: ProjectedSoftClauses? = null,
): IndependentSourceProjection? {
    val source = problem
    val integerIds = coordinates.ints
    val realIds = coordinates.reals
    ScanMeter(stop).use { scan ->
        val lower = LongArray(integerIds.size)
        val upper = LongArray(integerIds.size)
        val openLower = Bits(integerIds.size)
        val openUpper = Bits(integerIds.size)
        for ((local, id) in integerIds.withIndex()) {
            if (!scan.visit(1)) return null
            if (source.intBounds.hasLower(id)) lower[local] = source.intBounds.lower(id) else openLower.set(local)
            if (source.intBounds.hasUpper(id)) upper[local] = source.intBounds.upper(id) else openUpper.set(local)
        }
        val domains = if (integerIds.isEmpty() || source.declaredIntDomains.statedOrNull(integerIds[0]) == null) null
        else Array(integerIds.size) { requireNotNull(source.declaredIntDomains.statedOrNull(integerIds[it])) }
        val symmetryMapping = if (indices.any { source.factors[it] is SymmetryHandling }) {
            if (!scan.visit(source.numBoolVars.toLong() + source.numIntVars)) return null
            val bools = IntArray(source.numBoolVars) { -1 }
            coordinates.bools.forEachIndexed { local, id -> bools[id] = local }
            val ints = IntArray(source.numIntVars) { -1 }
            integerIds.forEachIndexed { local, id -> ints[id] = local }
            VarRemap.takeCoordinates(bools, ints)
        } else {
            null
        }
        val factors = Array(indices.size) {
            val factor = source.factors[indices[it]]
            factor.remap(if (factor is SymmetryHandling) checkNotNull(symmetryMapping) else mapping)
        }
        if (!scan.check()) return null
        val model = Problem(
            numBoolVars = coordinates.bools.size,
            numIntVars = integerIds.size,
            declaredIntDomains = SourceIntDomains(
                IntBounds.fromModelBounds(lower, upper, openLower, openUpper), domains),
            factors = factors,
            impliedFactorMask = source.impliedFactorMask?.let { mask ->
                BooleanArray(indices.size) { mask[indices[it]] }
            },
            hasSymmetryBreaking = source.hasSymmetryBreaking,
            numRealVars = realIds.size,
            realLower = DoubleArray(realIds.size) { source.realLower[realIds[it]] },
            realUpper = DoubleArray(realIds.size) { source.realUpper[realIds[it]] },
            settings = source.settings,
            semantics = source.semantics,
        )
        return IndependentSourceProjection(source, projected(model, indices, mapping), indices,
            coordinates.bools, integerIds, realIds, softClauses)
    }
}
