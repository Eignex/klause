package com.eignex.klause.lp.relaxation

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.util.ExecutionControl

internal enum class LpEmissionKind { OBJECTIVE, CIRCUIT, ENERGETIC, TIME_INDEXED, FACTOR, BOOLEAN_RLT }

internal data class LpEmissionRegion(val kind: LpEmissionKind, val index: Int = -1)

internal class LpEmissionDependencies(
    integers: Map<Int, IntDomain>,
    booleans: Map<Int, Boolean?>,
    private val honorsOpenSides: Boolean,
) {
    private val integers = integers.toMap()
    private val booleans = booleans.toMap()

    val usesLiveDomains: Boolean get() = integers.isNotEmpty() || booleans.isNotEmpty()

    fun matches(domains: RelaxationDomains): Boolean = domains.honorsOpenSides == honorsOpenSides &&
        integers.all { (variable, domain) -> domains.intDomain(variable) === domain } &&
        booleans.all { (variable, value) -> domains.boolValue(variable) == value }

    fun covers(domains: RelaxationDomains): Boolean = domains.honorsOpenSides == honorsOpenSides &&
        booleans.all { (variable, value) -> value == null || domains.boolValue(variable) == value } &&
        integers.all { (variable, previous) ->
            val current = domains.intDomain(variable)
            current === previous ||
                (current.min >= previous.min && current.max <= previous.max && previous.holeCount == 0L)
        }
}

internal class LpEmissionDomains(private val source: RelaxationDomains) : RelaxationDomains {
    private val integers = HashMap<Int, IntDomain>()
    private val booleans = HashMap<Int, Boolean?>()
    override val honorsOpenSides: Boolean get() = source.honorsOpenSides

    override fun intDomain(varId: Int): IntDomain = source.intDomain(varId).also { integers[varId] = it }
    override fun boolValue(varId: Int): Boolean? = source.boolValue(varId).also { booleans[varId] = it }

    fun dependencies(): LpEmissionDependencies = LpEmissionDependencies(integers, booleans, honorsOpenSides)
}

internal class LpEmission(
    val region: LpEmissionRegion,
    val relaxation: LpRelaxation,
    val dependencies: LpEmissionDependencies,
)

internal class LpEmissionUpdate(
    val emissions: List<LpEmission>,
    val changed: List<Int>,
    private val publish: () -> Unit,
) {
    fun commit() = publish()
}

internal class LpEmissionCache(private val relaxer: CpToLpRelaxation) {
    private class Change(val depth: Int, val index: Int, val previous: LpEmission?)

    private val current = arrayOfNulls<LpEmission>(relaxer.emissionRegions.size)
    private val trail = ArrayList<Change>()
    private var generation = 0L
    var depth: Int = 0
        private set
    var emittedRegions: Long = 0L
        private set
    var domainIndependent: Boolean = false
        private set

    fun retract(targetDepth: Int) {
        require(targetDepth in 0..depth)
        check(generation < Long.MAX_VALUE)
        while (trail.isNotEmpty() && trail.last().depth > targetDepth) {
            val change = trail.removeAt(trail.lastIndex)
            current[change.index] = change.previous
            domainIndependent = false
        }
        depth = targetDepth
        generation++
    }

    fun refresh(
        domains: RelaxationDomains,
        targetDepth: Int,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): LpEmissionUpdate = prepare(domains, targetDepth, cancellation).also { it.commit() }

    fun prepare(
        domains: RelaxationDomains,
        targetDepth: Int,
        cancellation: ExecutionControl = ExecutionControl.Never,
        retainWeakerRows: Boolean = false,
        onWork: ((Long) -> Unit)? = null,
    ): LpEmissionUpdate {
        require(targetDepth >= 0)
        check(generation < Long.MAX_VALUE)
        val expectedGeneration = generation
        val next = current.copyOf()
        var retained = trail.size
        while (retained > 0 && trail[retained - 1].depth > targetDepth) {
            val change = trail[--retained]
            next[change.index] = change.previous
        }
        val saved = HashSet<Int>()
        for (index in retained - 1 downTo 0) {
            val change = trail[index]
            if (change.depth < targetDepth) break
            saved.add(change.index)
        }
        val changes = ArrayList<Change>()
        val changed = ArrayList<Int>()
        for (index in next.indices) {
            if (cancellation()) throw LpAssemblyCancelled()
            val previous = next[index]
            if (previous == null || (!previous.dependencies.matches(domains) &&
                    !(retainWeakerRows && relaxer.canRetainNodeEmission(previous) && previous.dependencies.covers(domains)))
            ) {
                val emitted = relaxer.emitRegion(relaxer.emissionRegions[index], domains, cancellation, onWork)
                emittedRegions++
                if (targetDepth > 0 && saved.add(index)) changes.add(Change(targetDepth, index, previous))
                next[index] = emitted
            }
            if (next[index] !== current[index]) changed.add(index)
        }
        if (cancellation()) throw LpAssemblyCancelled()
        var fixed = true
        val emissions = next.map {
            requireNotNull(it).also { emission -> fixed = fixed && !emission.dependencies.usesLiveDomains }
        }
        return LpEmissionUpdate(emissions, changed) {
            check(generation == expectedGeneration) { "stale emission update" }
            while (trail.size > retained) trail.removeAt(trail.lastIndex)
            for (change in changes) {
                if (change.depth > 0) trail.add(change)
            }
            next.copyInto(current)
            domainIndependent = fixed
            depth = targetDepth
            generation++
        }
    }
}
