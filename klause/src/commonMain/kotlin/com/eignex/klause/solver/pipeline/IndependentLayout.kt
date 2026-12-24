package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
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
)

private class IndependentCoordinates(val bools: IntArray, val ints: IntArray, val reals: IntArray)

internal class GroupCoordinates(
    val factors: IntArray,
    val bools: IntArray,
    val ints: IntArray,
    val reals: IntArray,
)

internal class GroupLayout(
    val groups: List<GroupCoordinates>,
    val unusedBools: IntArray,
    val unusedInts: IntArray,
    val unusedReals: IntArray,
)

internal class IndependentLayout(
    val selection: PreparedFactorProjections,
    val groups: List<IntArray>,
    val stats: IndependentComponentStats,
)

internal fun PreparedFactorProjections.independentLayout(
    cancellation: ExecutionControl,
    budget: PresolveBudget? = null,
    lane: PresolveLane = PresolveLane.SOURCE,
): IndependentLayout = budget.observePreparation(
    PresolvePreparationStage.COMPONENT_LAYOUT, lane, problem, cancellation,
) { stop, observation ->
    val count = DetectionCount()
    val groups = independentFactorGroups(stop, count)
    if (groups == null) observation.preparationInterrupted()
    val blocks = if (count.connected) 1 else groups?.size
    IndependentLayout(this, groups.orEmpty(), IndependentComponentStats(blocks, count.work))
}

private class DetectionCount(var work: Long = 0L, var connected: Boolean = false)

internal fun PreparedFactorProjections.independentFactorGroups(stop: ExecutionControl): List<IntArray>? =
    independentFactorGroups(stop, null)

private fun PreparedFactorProjections.independentFactorGroups(
    stop: ExecutionControl,
    count: DetectionCount?,
): List<IntArray>? {
    val source = problem
    if (stop()) return null
    val width = source.numFactors.toLong() + source.numBoolVars + source.numIntVars + source.numRealVars
    if (count != null) count.work = width
    stop.charge(width)
    if (stop()) return null
    if (source.numFactors == 0) return emptyList()
    var groups = source.numFactors
    val targets = providers.encodingTargets
    val sets = IntDisjointSet(source.numFactors)
    val boolFactors = IntArray(source.numBoolVars) { -1 }
    val intFactors = IntArray(source.numIntVars) { -1 }
    val realFactors = IntArray(source.numRealVars) { -1 }
    fun connect(owners: IntArray, variable: Int, factor: Int) {
        val previous = owners[variable]
        if (previous < 0) {
            owners[variable] = factor
        } else if (!sets.connected(factor, previous)) {
            sets.union(factor, previous)
            groups--
        }
    }
    ScanMeter(stop).use { scan ->
        fun visit(): Boolean {
            if (count != null) count.work++
            return scan.visit(1)
        }
        for ((index, factor) in source.factors.withIndex()) {
            if (!visit()) return null
            for (variable in factor.boolVars) {
                if (!visit()) return null
                connect(boolFactors, variable, index)
            }
            for (variable in factor.intVars) {
                if (!visit()) return null
                connect(intFactors, variable, index)
            }
            for (variable in factor.variables.reals) {
                if (!visit()) return null
                connect(realFactors, variable, index)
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
        if (!scan.check()) return null
        if (groups == 1) {
            // Only the unsupported-source checker needs the actual indices for a connected model.
            if (count == null) return listOf(IntArray(source.numFactors) { it })
            count.connected = true
            return emptyList()
        }
        val sizes = IntArray(source.numFactors)
        for (index in source.factors.indices) {
            if (!visit()) return null
            sizes[sets.find(index)]++
        }
        val result = ArrayList<IntArray>(groups)
        val offsets = IntArray(groups)
        for (index in source.factors.indices) {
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

internal fun PreparedFactorProjections.extractGroupLayout(
    groups: List<IntArray>,
    stop: ExecutionControl,
): GroupLayout? {
    if (groups.isEmpty()) return GroupLayout(emptyList(), IntArray(0), IntArray(0), IntArray(0))
    val source = problem
    val targets = providers.encodingTargets
    val seenBool = BooleanArray(source.numBoolVars)
    val seenInt = BooleanArray(source.numIntVars)
    val seenReal = BooleanArray(source.numRealVars)
    val groupBools = IntArrayList()
    val groupInts = IntArrayList()
    val groupReals = IntArrayList()
    ScanMeter(stop).use { scan ->
        val extracted = ArrayList<GroupCoordinates>(groups.size)
        for (indices in groups) {
            groupBools.clear()
            groupInts.clear()
            groupReals.clear()
            for (index in indices) {
                val factor = source.factors[index]
                if (!scan.visit(1L + factor.boolVars.size + factor.intVars.size + factor.variables.reals.size)) {
                    return null
                }
                for (id in factor.boolVars) {
                    if (!seenBool[id]) {
                        seenBool[id] = true
                        groupBools.add(id)
                    }
                }
                for (id in factor.intVars) {
                    if (!seenInt[id]) {
                        seenInt[id] = true
                        groupInts.add(id)
                    }
                }
                for (id in factor.variables.reals) {
                    if (!seenReal[id]) {
                        seenReal[id] = true
                        groupReals.add(id)
                    }
                }
                for (target in targets) {
                    val encoder = encoder(index, target)
                    for (id in encoder.requiredBooleans.keys) {
                        if (!scan.visit(1)) return null
                        if (!seenBool[id.index]) {
                            seenBool[id.index] = true
                            groupBools.add(id.index)
                        }
                    }
                    for (id in encoder.requiredIntegers) {
                        if (!scan.visit(1)) return null
                        if (!seenInt[id.index]) {
                            seenInt[id.index] = true
                            groupInts.add(id.index)
                        }
                    }
                }
            }
            extracted.add(GroupCoordinates(indices, groupBools.toIntArray(), groupInts.toIntArray(),
                groupReals.toIntArray()))
        }
        if (!scan.visit(source.numBoolVars.toLong() + source.numIntVars + source.numRealVars)) return null
        val unusedBools = IntArrayList()
        for (id in seenBool.indices) if (!seenBool[id]) unusedBools.add(id)
        val unusedInts = IntArrayList()
        for (id in seenInt.indices) if (!seenInt[id]) unusedInts.add(id)
        val unusedReals = IntArrayList()
        for (id in seenReal.indices) if (!seenReal[id]) unusedReals.add(id)
        return if (scan.check()) {
            GroupLayout(extracted, unusedBools.toIntArray(), unusedInts.toIntArray(), unusedReals.toIntArray())
        } else null
    }
}

internal fun PreparedFactorProjections.projectGroup(
    group: GroupCoordinates,
    stop: ExecutionControl,
): IndependentSourceProjection? {
    val coords = IndependentCoordinates(group.bools, group.ints, group.reals)
    val mapping = problem.componentMapping(listOf(coords), stop) ?: return null
    return componentSource(group.factors, coords, mapping, stop)
}

internal fun PreparedFactorProjections.projectGroups(
    groups: List<GroupCoordinates>,
    stop: ExecutionControl,
): List<IndependentSourceProjection>? {
    if (groups.isEmpty()) return emptyList()
    val coords = groups.map { IndependentCoordinates(it.bools, it.ints, it.reals) }
    val mapping = problem.componentMapping(coords, stop) ?: return null
    return groups.mapIndexed { index, group ->
        componentSource(group.factors, coords[index], mapping, stop) ?: return null
    }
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
    stop.charge(problem.numBoolVars.toLong() + problem.numIntVars + problem.numRealVars)
    if (stop()) return null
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

internal fun IndependentSourceProjection.varRemap(cancellation: ExecutionControl): VarRemap? {
    val boolMap = IntArray(source.numBoolVars) { -1 }
    val intMap = IntArray(source.numIntVars) { -1 }
    val realMap = IntArray(source.numRealVars) { -1 }
    ScanMeter(cancellation).use { scan ->
        if (!scan.visit(boolMap.size.toLong() + intMap.size + realMap.size)) return null
        for (local in bools.indices) boolMap[bools[local]] = local
        for (local in ints.indices) intMap[ints[local]] = local
        for (local in reals.indices) realMap[reals[local]] = local
        return if (scan.check()) VarRemap(boolMap, intMap, realMap) else null
    }
}

private fun PreparedFactorProjections.componentCoordinates(
    indices: IntArray,
    stop: ExecutionControl,
): IndependentCoordinates? {
    val source = problem
    val targets = providers.encodingTargets
    val bools = LinkedHashSet<Int>()
    val ints = LinkedHashSet<Int>()
    val reals = LinkedHashSet<Int>()
    ScanMeter(stop).use { scan ->
        for (index in indices) {
            val factor = source.factors[index]
            if (!scan.visit(1L + factor.boolVars.size + factor.intVars.size + factor.variables.reals.size)) return null
            factor.boolVars.forEach(bools::add)
            factor.intVars.forEach(ints::add)
            factor.variables.reals.forEach(reals::add)
            for (target in targets) {
                val encoder = encoder(index, target)
                for (id in encoder.requiredBooleans.keys) {
                    if (!scan.visit(1)) return null
                    bools.add(id.index)
                }
                for (id in encoder.requiredIntegers) {
                    if (!scan.visit(1)) return null
                    ints.add(id.index)
                }
            }
        }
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
        val factors = Array(indices.size) {
            source.factors[indices[it]].remap(mapping)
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
            coordinates.bools, integerIds, realIds)
    }
}
