package com.eignex.klause.solver.plan

import com.eignex.klause.factor.bool.Clause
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

internal class WeightedGroupSpec(
    val factors: IntArray,
    val softClauses: IntArray,
)

internal class WeightedIndependentLayout(
    val selection: PreparedFactorProjections,
    val weighted: WeightedClauseSource,
    val groups: List<WeightedGroupSpec>,
    val stats: IndependentComponentStats,
)

internal class WeightedGroupCoordinates(
    val factors: IntArray,
    val softClauses: IntArray,
    val bools: IntArray,
)

internal class WeightedGroupLayout(
    val groups: List<WeightedGroupCoordinates>,
    val unusedBools: IntArray,
)

internal class ProjectedWeightedClauses(
    val softLiterals: Array<IntArray>,
    val softWeights: LongArray,
)

internal class ProjectedWeightedBlock(
    val projection: IndependentSourceProjection,
    val weighted: ProjectedWeightedClauses?,
)

internal fun PreparedFactorProjections.weightedIndependentLayout(
    weighted: WeightedClauseSource,
    cancellation: ExecutionControl,
    budget: PresolveBudget? = null,
    lane: PresolveLane = PresolveLane.SOURCE,
): WeightedIndependentLayout = budget.observePreparation(
    PresolvePreparationStage.COMPONENT_LAYOUT, lane, problem, cancellation,
) { stop, observation ->
    val count = WeightedDetectionCount()
    val groups = independentWeightedGroups(weighted, stop, count)
    if (groups == null) observation.preparationInterrupted()
    val blocks = if (count.connected) 1 else groups?.size
    WeightedIndependentLayout(this, weighted, groups.orEmpty(), IndependentComponentStats(blocks, count.work))
}

private class WeightedDetectionCount(var work: Long = 0L, var connected: Boolean = false)

private fun PreparedFactorProjections.independentWeightedGroups(
    weighted: WeightedClauseSource,
    stop: ExecutionControl,
    count: WeightedDetectionCount,
): List<WeightedGroupSpec>? {
    val source = problem
    if (stop()) return null
    if (source.numIntVars != 0 || source.numRealVars != 0 ||
        source.numBoolVars != weighted.problem.numBoolVars
    ) {
        return emptyList()
    }
    val numHard = source.numFactors
    val numSoft = weighted.numSoftClauses
    val totalItemsLong = numHard.toLong() + numSoft.toLong()
    if (totalItemsLong > Int.MAX_VALUE) return emptyList()
    val totalItems = totalItemsLong.toInt()
    val width = totalItemsLong + source.numBoolVars
    count.work = width
    if (stop.stoppedAfter(width)) return null
    if (totalItems == 0) return emptyList()
    var groupCount = totalItems
    val targets = if (hasEncoderRequirements) providers.encodingTargets.toTypedArray() else emptyArray()
    val sets = IntDisjointSet(totalItems)
    val boolOwners = IntArray(source.numBoolVars) { -1 }
    fun connect(variable: Int, item: Int) {
        val previous = boolOwners[variable]
        if (previous < 0) {
            boolOwners[variable] = item
        } else {
            val ri = sets.find(item)
            val rp = sets.find(previous)
            if (ri != rp) {
                sets.union(ri, rp)
                groupCount--
            }
        }
    }
    ScanMeter(stop).use { scan ->
        fun visit(): Boolean {
            count.work++
            return scan.visit(1)
        }
        val factors = source.factors
        for (index in factors.indices) {
            if (!visit()) return null
            val factor = factors[index]
            if (factor is Clause && !factor.tautological) {
                for (lit in factor.literals) {
                    if (!visit()) return null
                    connect(Lit.variable(lit), index)
                }
            } else {
                for (variable in factor.boolVars) {
                    if (!visit()) return null
                    connect(variable, index)
                }
            }
            for (target in targets) {
                val encoder = encoder(index, target)
                for (id in encoder.requiredBooleans.keys) {
                    if (!visit()) return null
                    if (id.index !in boolOwners.indices) return emptyList()
                    connect(id.index, index)
                }
            }
        }
        val softLiterals = weighted.softLiterals
        val softWeights = weighted.softWeights
        for (softIndex in softWeights.indices) {
            if (!visit()) return null
            if (softWeights[softIndex] < 0L) return emptyList()
            val item = numHard + softIndex
            for (lit in softLiterals[softIndex]) {
                if (!visit()) return null
                val variable = Lit.variable(lit)
                if (variable !in boolOwners.indices) return emptyList()
                connect(variable, item)
            }
        }
        if (!scan.check()) return null
        if (groupCount == 1) {
            count.connected = true
            return emptyList()
        }
        val hardSizes = IntArray(totalItems)
        val softSizes = IntArray(totalItems)
        for (index in 0 until numHard) {
            if (!visit()) return null
            hardSizes[sets.find(index)]++
        }
        for (softIndex in 0 until numSoft) {
            if (!visit()) return null
            softSizes[sets.find(numHard + softIndex)]++
        }
        val groupOfRep = IntArray(totalItems) { -1 }
        val result = ArrayList<WeightedGroupSpec>(groupCount)
        val hardOffsets = IntArray(groupCount)
        val softOffsets = IntArray(groupCount)
        fun slot(representative: Int): Int {
            val existing = groupOfRep[representative]
            if (existing >= 0) return existing
            val created = result.size
            groupOfRep[representative] = created
            result.add(WeightedGroupSpec(IntArray(hardSizes[representative]), IntArray(softSizes[representative])))
            return created
        }
        for (index in 0 until numHard) {
            if (!visit()) return null
            val group = slot(sets.find(index))
            result[group].factors[hardOffsets[group]++] = index
        }
        for (softIndex in 0 until numSoft) {
            if (!visit()) return null
            val group = slot(sets.find(numHard + softIndex))
            result[group].softClauses[softOffsets[group]++] = softIndex
        }
        return result.takeIf { scan.check() }
    }
}

internal fun WeightedIndependentLayout.extractGroupLayout(stop: ExecutionControl): WeightedGroupLayout? {
    if (groups.isEmpty()) return WeightedGroupLayout(emptyList(), emptyIntArray())
    val source = selection.problem
    val seen = BooleanArray(source.numBoolVars)
    val current = IntArrayList()
    val targets = if (selection.hasEncoderRequirements) {
        selection.providers.encodingTargets.toTypedArray()
    } else {
        emptyArray()
    }
    fun record(id: Int) {
        if (seen[id]) return
        seen[id] = true
        current.add(id)
    }
    ScanMeter(stop).use { scan ->
        val extracted = ArrayList<WeightedGroupCoordinates>(groups.size)
        val factors = source.factors
        val softLiterals = weighted.softLiterals
        for (spec in groups) {
            for (index in spec.factors) {
                val factor = factors[index]
                if (factor is Clause && !factor.tautological) {
                    val lits = factor.literals
                    if (!scan.visit(1L + lits.size)) return null
                    for (lit in lits) record(Lit.variable(lit))
                } else {
                    val bvs = factor.boolVars
                    if (!scan.visit(1L + bvs.size)) return null
                    for (id in bvs) record(id)
                }
                for (target in targets) {
                    val encoder = selection.encoder(index, target)
                    for (id in encoder.requiredBooleans.keys) {
                        if (!scan.visit(1)) return null
                        record(id.index)
                    }
                }
            }
            for (softIndex in spec.softClauses) {
                val lits = softLiterals[softIndex]
                if (!scan.visit(1L + lits.size)) return null
                for (lit in lits) record(Lit.variable(lit))
            }
            extracted.add(WeightedGroupCoordinates(spec.factors, spec.softClauses, current.toIntArray()))
            current.clear()
        }
        if (!scan.visit(source.numBoolVars.toLong())) return null
        for (id in seen.indices) if (!seen[id]) current.add(id)
        val layout = WeightedGroupLayout(extracted, current.toIntArray())
        return layout.takeIf { scan.check() }
    }
}

internal fun WeightedIndependentLayout.projectGroups(
    groups: List<WeightedGroupCoordinates>,
    stop: ExecutionControl,
): List<ProjectedWeightedBlock>? {
    if (groups.isEmpty()) return emptyList()
    val source = selection.problem
    ScanMeter(stop).use { scan ->
        if (!scan.visit(source.numBoolVars.toLong())) return null
        val boolMap = IntArray(source.numBoolVars) { -1 }
        for (group in groups) {
            if (!scan.visit(group.bools.size.toLong())) return null
            group.bools.forEachIndexed { local, id -> boolMap[id] = local }
        }
        val mapping = VarRemap(boolMap, emptyIntArray(), emptyIntArray())
        val emptyBounds = SourceIntDomains(
            IntBounds.fromModelBounds(LongArray(0), LongArray(0), Bits(0), Bits(0)),
            null,
        )
        val blocks = ArrayList<ProjectedWeightedBlock>(groups.size)
        for (group in groups) {
            if (!scan.visit(group.factors.size.toLong() + group.softClauses.size)) return null
            val factors = Array(group.factors.size) { source.factors[group.factors[it]].remap(mapping) }
            val model = Problem(
                numBoolVars = group.bools.size,
                numIntVars = 0,
                declaredIntDomains = emptyBounds,
                factors = factors,
                impliedFactorMask = source.impliedFactorMask?.let { mask ->
                    BooleanArray(group.factors.size) { mask[group.factors[it]] }
                },
                hasSymmetryBreaking = source.hasSymmetryBreaking,
                numRealVars = 0,
                realLower = DoubleArray(0),
                realUpper = DoubleArray(0),
                settings = source.settings,
                semantics = source.semantics,
            )
            val projection = IndependentSourceProjection(
                source,
                selection.projected(model, group.factors, mapping),
                group.factors,
                group.bools,
                emptyIntArray(),
                emptyIntArray(),
            )
            val projectedWeighted = if (group.softClauses.isEmpty()) {
                null
            } else {
                val softLiterals = Array(group.softClauses.size) { index ->
                    val original = weighted.softLiterals[group.softClauses[index]]
                    if (!scan.visit(1L + original.size)) return null
                    IntArray(original.size) { k ->
                        val lit = original[k]
                        Lit.make(boolMap[Lit.variable(lit)], Lit.isPositive(lit))
                    }
                }
                val softWeights = LongArray(group.softClauses.size) { weighted.softWeights[group.softClauses[it]] }
                ProjectedWeightedClauses(softLiterals, softWeights)
            }
            blocks.add(ProjectedWeightedBlock(projection, projectedWeighted))
        }
        return blocks.takeIf { scan.check() }
    }
}

internal fun mergeWeightedGroups(groups: List<WeightedGroupCoordinates>): WeightedGroupCoordinates {
    val factors = IntArrayList()
    val softClauses = IntArrayList()
    val bools = IntArrayList()
    for (group in groups) {
        for (f in group.factors) factors.add(f)
        for (s in group.softClauses) softClauses.add(s)
        for (b in group.bools) bools.add(b)
    }
    return WeightedGroupCoordinates(factors.toIntArray(), softClauses.toIntArray(), bools.toIntArray())
}
