package com.eignex.klause.lp.bounding

import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.IntHashSet

internal class HarvestSourceView(
    val problem: Problem,
    val projections: PreparedFactorProjections?,
    val mapping: VarRemap,
)

internal fun LpEngine.harvestSourceComponents(token: ExecutionControl): HarvestSourceComponents? {
    if (retainedRootEnabled || problem.numRealVars != 0 || problem.intBounds.hasOpenSides ||
        projections?.builtInRelaxation == false || (!numericalDeductions && problem.semantics.relaxesFeasibility)
    ) return null
    val work = minOf((token.admission?.quotaAvailable ?: return null) / 32L, 1_000_000L)
    if (work <= 0L || token()) return null
    val plan = HarvestSourceComponents(problem, projections, token, work)
    return plan.takeIf { it.discover() }
}

internal class HarvestSourceComponents(
    private val source: Problem,
    private val projections: PreparedFactorProjections?,
    private val token: ExecutionControl,
    private var remaining: Long,
) {
    private class Group {
        val factors = IntArrayList()
        val ints = IntArrayList()
        var bools = 0
        var entries = 0L
        var problem: Problem? = null
        var projections: PreparedFactorProjections? = null
    }

    private lateinit var byFactor: Array<Group?>
    private lateinit var mapping: VarRemap

    fun discover(): Boolean {
        val dimension = source.numIntVars.toLong() + source.numBoolVars
        if (!pay(4L * dimension + 4L * source.numFactors)) return false
        val connected = IntDisjointSet(source.numFactors)
        val boolOwner = IntArray(source.numBoolVars) { -1 }
        val intOwner = IntArray(source.numIntVars) { -1 }
        val widths = LongArray(source.numFactors)
        for ((factorIndex, factor) in source.factors.withIndex()) {
            val bools = factor.boolVars
            val ints = factor.intVars
            widths[factorIndex] = ints.size.toLong() + bools.size
            if (!pay(2L * widths[factorIndex] + 1L)) return false
            for (variable in bools) connect(variable, factorIndex, boolOwner, connected)
            for (variable in ints) connect(variable, factorIndex, intOwner, connected)
        }
        val groups = LinkedHashMap<Int, Group>()
        var entries = 0L
        for (index in source.factors.indices) {
            val group = groups.getOrPut(connected.find(index), ::Group)
            group.factors.add(index)
            group.entries += widths[index]
            entries += widths[index]
        }
        if (groups.size < 2) return false
        val ints = IntArray(source.numIntVars) { -1 }
        val bools = IntArray(source.numBoolVars) { -1 }
        for (index in intOwner.indices) {
            val group = intOwner[index].takeIf { it >= 0 }?.let { groups[connected.find(it)] } ?: continue
            ints[index] = group.ints.size
            group.ints.add(index)
        }
        for (index in boolOwner.indices) {
            val group = boolOwner[index].takeIf { it >= 0 }?.let { groups[connected.find(it)] } ?: continue
            bools[index] = group.bools++
        }
        mapping = VarRemap.borrowed(bools, ints)
        byFactor = arrayOfNulls(source.numFactors)
        val work = entries + dimension + source.numFactors
        for (group in groups.values) {
            val local = group.entries + group.ints.size + group.bools + group.factors.size
            if (group.factors.size < 2 || local > work / 3L) continue
            group.factors.forEach { byFactor[it] = group }
        }
        return byFactor.any { it != null }
    }

    fun without(factor: Int, removed: IntHashSet): HarvestSourceView? {
        val group = byFactor[factor] ?: return null
        val base = group.problem ?: prepare(group) ?: return null
        if (!pay(group.entries + 6L * group.factors.size)) return null
        val retained = IntArrayList()
        for (index in 0 until group.factors.size) {
            val original = group.factors[index]
            if (original != factor && original !in removed) retained.add(index)
        }
        val indices = retained.toIntArray()
        val child = base.withFactors(Array(indices.size) { base.factors[indices[it]] })
        return HarvestSourceView(child, group.projections?.projected(child, indices), mapping)
    }

    private fun prepare(group: Group): Problem? {
        if (!pay(6L * group.entries + 12L * (group.ints.size + group.factors.size + group.bools))) return null
        val indices = group.factors.toIntArray()
        val child = Problem(
            numBoolVars = group.bools,
            numIntVars = group.ints.size,
            intDomains = Array(group.ints.size) { source.finiteIntDomain(group.ints[it]) },
            factors = Array(indices.size) { source.factors[indices[it]].remap(mapping) },
            modelBounds = IntBounds.fromModelBounds(
                LongArray(group.ints.size) { source.intBounds.lower(group.ints[it]) },
                LongArray(group.ints.size) { source.intBounds.upper(group.ints[it]) },
                openLo = null,
                openHi = null,
            ),
            settings = source.settings,
            semantics = source.semantics,
        )
        if (token()) return null
        group.problem = child
        group.projections = projections?.projected(child, indices, mapping)
        return child
    }

    private fun pay(work: Long): Boolean {
        if (work > minOf(remaining, token.admission?.quotaAvailable ?: 0L) || token()) return false
        token.charge(work)
        remaining -= work
        return true
    }

    private fun connect(variable: Int, factor: Int, owners: IntArray, connected: IntDisjointSet) {
        val previous = owners[variable]
        if (previous < 0) owners[variable] = factor else connected.union(previous, factor)
    }
}
