package com.eignex.klause.factor.scheduling

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.OptionalFactor
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.MutableIntObjectMap

/**
 * Cumulative scheduling constraint: at every integer time point the total resource use of
 * tasks running at that point stays within [capacity]. Task `i` has start time `starts(i)`,
 * duration `durations(i) ≥ 0` and resource demand `resources(i) ≥ 0`; durations, demands and
 * capacity may also be variables.
 *
 * The capacity-1 unit-demand case (no two tasks overlap) is the disjunctive constraint; build it with
 * [Cumulative.unary], which sets [unary] to dispatch the stronger disjunctive propagator and invariant.
 *
 * Semantics:
 *  - Task `i` occupies the half-open interval `[starts(i), starts(i) + durations(i))`.
 *  - For every integer time point `t`, `Σ_{i: starts(i) ≤ t < starts(i)+durations(i)} resources(i) ≤ capacity`.
 *  - A task whose duration is not positive consumes no resource and imposes no constraint.
 *  - Any task with `resources(i) > capacity` makes the problem infeasible.
 *
 * The local-search violation degree is the compressed overage
 * `Σ_t max(0, usage(t) − capacity)`, so broken assignments rank by total energy overflow.
 *
 * Propagation is time-tabling over compulsory parts `[lst_i, ect_i)`, paired with Θ-tree edge-finding
 * (P. Vilím, "Edge Finding Filtering Algorithm for Discrete Cumulative Resources in O(kn log n)",
 * CP 2009, https://doi.org/10.1007/978-3-642-04244-7_62),
 * which catches energy-overflow deductions on subsets that have no compulsory profile, and with
 * energetic reasoning that also fires while durations, demands or capacity are still ranges. Each
 * deduction carries an explanation in the style of A. Schutt, T. Feydy, P. J. Stuckey and M. G. Wallace,
 * "Explaining the cumulative propagator", Constraints 16(3), 2011, https://doi.org/10.1007/s10601-010-9103-2.
 *
 * Local search maintains a dense resource profile for short horizons and sweeps task
 * start and end events for wider horizons.
 */
class Cumulative(
    /** Task start-time variable ids. */
    val starts: IntArray,
    /** Per-task duration constant, or the duration variable's upper bound when [durationVars] is set. */
    val durations: LongArray,
    /** Per-task resource demand: same dual role as [durations]. */
    val resources: LongArray,
    /** Capacity constant, or the capacity variable's upper bound when [capacityVar] ≥ 0. */
    val capacity: Long,
    /** Per-task presence literals, empty when every task is present. Absent tasks contribute nothing;
     *  propagation filters with definitely present tasks only, since an unpinned task may yet go absent. */
    override val presents: IntArray = emptyIntArray(),
    /** Per-task duration variables; empty means [durations] are constants. */
    val durationVars: IntArray = emptyIntArray(),
    /** Per-task resource variables; empty means [resources] are constants. */
    val resourceVars: IntArray = emptyIntArray(),
    /** Capacity variable id; -1 = use [capacity] as a constant. */
    val capacityVar: Int = -1,
) : KeyedFactor(FactorKind.CUMULATIVE),
    OptionalFactor {

    init {
        require(starts.size == durations.size && starts.size == resources.size) {
            "Cumulative arrays must match: starts=${starts.size} " +
                "durations=${durations.size} resources=${resources.size}"
        }
        require(capacity >= 0) { "Cumulative capacity must be ≥ 0, got $capacity" }
        for (i in durations.indices) {
            require(durations[i] >= 0) { "Cumulative durations[$i] must be ≥ 0, got ${durations[i]}" }
            require(resources[i] >= 0) { "Cumulative resources[$i] must be ≥ 0, got ${resources[i]}" }
        }
        require(presents.isEmpty() || presents.size == starts.size) {
            "Cumulative: presents must be empty or match starts arity"
        }
        require(durationVars.isEmpty() || durationVars.size == starts.size) {
            "Cumulative: durationVars must be empty or match starts arity"
        }
        require(resourceVars.isEmpty() || resourceVars.size == starts.size) {
            "Cumulative: resourceVars must be empty or match starts arity"
        }
    }

    override fun remap(mapping: VarRemap): Factor = Cumulative(
        mapping.ints(starts),
        durations,
        resources,
        capacity,
        mapping.lits(presents),
        mapping.ints(durationVars),
        mapping.ints(resourceVars),
        if (capacityVar >= 0) mapping.int(capacityVar) else capacityVar,
    )

    // When the two smallest demands already exceed the capacity, the resource is never shared, so the
    // cumulative is exactly the `unary` case, whose propagator is stronger and cheaper. A single demand
    // above capacity is left to the propagator to report infeasible.
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
        if (unary || durationVars.isNotEmpty() || resourceVars.isNotEmpty() || capacityVar >= 0 || n < 2) {
            return Unchanged
        }
        var min1 = Long.MAX_VALUE
        var min2 = Long.MAX_VALUE
        for (r in resources) {
            if (r > capacity) return Unchanged
            if (r < min1) {
                min2 = min1
                min1 = r
            } else if (r < min2) {
                min2 = r
            }
        }
        if (min1 <= capacity - min2) return Unchanged
        return Rewrite(listOf(unary(starts, durations, presents)))
    }

    // Position-faithful: task i is identified by index, so every array keeps its order.
    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.long(capacity)
        sink.intVarOrSelf(capacityVar)
        sink.constLongs(durations)
        sink.constLongs(resources)
        sink.intVars(starts)
        sink.boolLits(presents)
        sink.intVars(durationVars)
        sink.intVars(resourceVars)
    }

    private val scopeSize = cumulativeScopeSize(starts.size, durationVars.size, resourceVars.size, capacityVar)

    override val variables: VarList = MixedVars(
        spanInts = when {
            scopeSize == null -> distinctIntScope()
            scopeSize == starts.size -> starts
            else -> IntArray(scopeSize).also { out ->
                starts.copyInto(out)
                durationVars.copyInto(out, starts.size)
                resourceVars.copyInto(out, starts.size + durationVars.size)
                if (capacityVar >= 0) out[out.lastIndex] = capacityVar
            }
        },
        boolVars = presents.litVars(),
    )

    /** Number of tasks. */
    val n: Int = starts.size

    /**
     * No-overlap shape: constant unit demands over a constant capacity of 1. Propagation and local search
     * dispatch the stronger disjunctive reasoning here.
     */
    val unary: Boolean =
        capacityVar < 0 && capacity == 1L && resourceVars.isEmpty() && resources.all { it == 1L }

    private val startPos = positions(starts)
    private val durPos = positions(durationVars)
    private val resPos = positions(resourceVars)

    // Avoid task-sized index arrays in the compact case. The map retains the last occurrence.
    private fun positions(role: IntArray): IntIntMap? =
        if (scopeSize == null) null else IntIntMap.build(role, IntArray(role.size) { it }, absent = -1)

    /** Index of [varId] in [starts], or `-1` if it is not a start variable. */
    fun startPosOf(varId: Int): Int = startPos?.get(varId) ?: starts.lastIndexOf(varId)

    /** Index of [varId] in `durationVars`, or `-1` if it is not a duration variable. */
    fun durPosOf(varId: Int): Int = durPos?.get(varId) ?: durationVars.lastIndexOf(varId)

    /** Index of [varId] in `resourceVars`, or `-1` if it is not a resource variable. */
    fun resPosOf(varId: Int): Int = resPos?.get(varId) ?: resourceVars.lastIndexOf(varId)

    // One write may move several tasks, or change several roles of a single task. Keep role traversal order.
    @InternalKlauseApi
    val aliasedTasks: MutableIntObjectMap<IntArray> by lazy {
        val positions = MutableIntObjectMap<MutableList<Int>>()
        for (role in arrayOf(starts, durationVars, resourceVars)) {
            for ((task, variable) in role.withIndex()) positions.getOrPut(variable) { ArrayList() }.add(task)
        }
        val aliases = MutableIntObjectMap<IntArray>()
        positions.forEach { variable, tasks ->
            if (tasks.size > 1 || variable == capacityVar) aliases.put(variable, tasks.distinct().toIntArray())
        }
        aliases
    }

    @InternalKlauseApi
    val repeatedPresenceVars: IntHashSet by lazy {
        val seen = IntHashSet()
        val repeated = IntHashSet()
        for (lit in presents) {
            val variable = Lit.variable(lit)
            if (!seen.add(variable)) repeated.add(variable)
        }
        repeated
    }

    /** Factories for the [Cumulative] special cases. */
    companion object {
        /** The no-overlap special case: unit demands over capacity 1, the [unary] shape. */
        fun unary(
            starts: IntArray,
            durations: LongArray,
            presents: IntArray = emptyIntArray(),
            durationVars: IntArray = emptyIntArray(),
        ): Cumulative = Cumulative(
            starts = starts,
            durations = durations,
            resources = LongArray(starts.size) { 1L },
            capacity = 1L,
            presents = presents,
            durationVars = durationVars,
        )
    }
}

// Leave room for the array header on runtimes that cannot allocate Int.MAX_VALUE elements.
private const val MAX_SCOPE_SLOTS = Int.MAX_VALUE - 8

internal fun cumulativeScopeSize(starts: Int, durations: Int, resources: Int, capacityVar: Int): Int? {
    val count = starts.toLong() + durations + resources + if (capacityVar >= 0) 1 else 0
    return if (count <= MAX_SCOPE_SLOTS) count.toInt() else null
}

// Scope scans need membership. Task positions and multiplicity live in the separate role arrays.
// Split ids into two halves so a sparse high id needs only one page of bits.
internal fun Cumulative.distinctIntScope(): IntArray {
    val pageSize = 1 shl Short.SIZE_BITS
    val pages = arrayOfNulls<Bits>(pageSize)
    val capacityRole = if (capacityVar >= 0) intArrayOf(capacityVar) else emptyIntArray()
    val roles = arrayOf(starts, durationVars, resourceVars, capacityRole)
    for (role in roles) {
        for (id in role) {
            val page = id ushr Short.SIZE_BITS
            val bits = pages[page] ?: Bits(pageSize).also { pages[page] = it }
            bits.set(id and (pageSize - 1))
        }
    }
    val count = pages.sumOf { it?.cardinality()?.toLong() ?: 0L }
    require(count <= MAX_SCOPE_SLOTS) { "Cumulative scope has $count distinct integer variables" }
    val scope = IntArray(count.toInt())
    var index = 0
    for (role in roles) {
        for (id in role) {
            val bits = checkNotNull(pages[id ushr Short.SIZE_BITS])
            val offset = id and (pageSize - 1)
            if (bits[offset]) {
                scope[index++] = id
                bits.clear(offset)
            }
        }
    }
    return scope
}
