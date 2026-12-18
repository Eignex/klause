package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.arrays.emptyIntArray

/** A presolve transformation together with its solution reconstruction. */
class Presolved(
    /** The transformed model. */
    val problem: BakedProblem,
    /** Reconstructs a transformed-model sample in the original variable space. */
    val reconstruct: (Sample) -> Sample,
    /** Problem-stage passes that changed the model, in first-fire order. */
    val passesFired: List<PresolvePass> = emptyList(),
    /** Whether presolve proved the input infeasible. */
    val infeasible: Boolean = false,
) {
    /** Objective over [problem], when a pass substituted an objective coordinate. */
    var objective: LinearObjective? = null
        internal set

    internal var mapping: SourceMapping =
        SourceMapping(problem, problem, TransformationGuarantees.IDENTITY, lift = reconstruct)
}

internal class SourcePresolved(
    // The input itself when no pass fired.
    val problem: Problem,
    // In first-fire order.
    val passesFired: List<PresolvePass> = emptyList(),
    val infeasible: Boolean = false,
    // Recovers eliminated columns in reverse transformation order.
    val rebuild: SourceRebuilds = SourceRebuilds.NONE,
    val objective: LinearObjective? = null,
)

// A source pass's change to its input. Narrower than [PassDelta]: no finite domains, and reconstruction as
// lane-neutral data rather than a closure over one lane's witness, so the type states what a pass running
// before any finite projection may produce. [bounds] is a model-level range (how far a column can reach),
// not a finite domain (which values it may take).
internal class SourceDelta(
    val droppedIndices: IntArray = emptyIntArray(),
    // Appended after the retained input factors.
    val addedFactors: List<Factor> = emptyList(),
    // Null when every column's range is left as declared.
    val bounds: IntBounds? = null,
    val infeasible: Boolean = false,
    val rebuild: SourceRebuilds = SourceRebuilds.NONE,
    // Closed declared value sets intersected with their existing model bounds.
    val clippedValueSets: Map<Int, IntDomain> = emptyMap(),
    val realLower: DoubleArray? = null,
    val realUpper: DoubleArray? = null,
) {
    var objective: LinearObjective? = null

    val changesDeclarations: Boolean
        get() = bounds != null || clippedValueSets.isNotEmpty() || realLower != null || realUpper != null

    // [rebuild] counts: an empty delta is never applied, so a pass that only eliminated a column would
    // otherwise lose its reconstruction.
    val isEmpty: Boolean
        get() = droppedIndices.isEmpty() && addedFactors.isEmpty() && !changesDeclarations && rebuild.isEmpty

    // A proved range reaches the finite lane as a narrowing of [rootDomains]: the lane branches on values,
    // so a bound not folded into a domain would never be enforced. An emptied domain is a refutation.
    fun asPassDelta(rootDomains: Array<IntDomain>): PassDelta {
        val lift = rebuild.asSampleLift()
        val proved = bounds
        fun result(domains: Array<IntDomain>?, refuted: Boolean = infeasible): PassDelta =
            PassDelta(droppedIndices, addedFactors, domains, lift, infeasible = refuted).also {
                it.rebuild = rebuild
                it.objective = objective
                it.realLower = realLower
                it.realUpper = realUpper
            }
        var narrowed: Array<IntDomain>? = null
        if (proved != null) {
            require(proved.size == rootDomains.size) {
                "proved ranges for ${proved.size} columns over a model of ${rootDomains.size}"
            }
            for (v in rootDomains.indices) {
                val next = rootDomains[v].narrowedBy(proved, v) ?: return result(null, refuted = true)
                if (next !== rootDomains[v]) (narrowed ?: rootDomains.copyOf().also { narrowed = it })[v] = next
            }
        }
        for ((v, clipped) in clippedValueSets) {
            val current = narrowed?.get(v) ?: rootDomains[v]
            // The root already respects the same declared value set. Only its new interval is needed here.
            val next = current.narrowedTo(clipped.min, clipped.max) ?: return result(null, refuted = true)
            if (next !== current) (narrowed ?: rootDomains.copyOf().also { narrowed = it })[v] = next
        }
        return result(narrowed)
    }
}

// Null when nothing remains.
private fun IntDomain.narrowedBy(bounds: IntBounds, v: Int): IntDomain? {
    val lower = if (bounds.hasLower(v)) bounds.lower(v) else min
    val upper = if (bounds.hasUpper(v)) bounds.upper(v) else max
    return narrowedTo(lower, upper)
}

internal fun IntDomain.narrowedTo(lower: Long, upper: Long): IntDomain? {
    if (lower <= min && upper >= max) return this
    if (lower > upper || lower > max || upper < min) return null
    val raised = withMinAtLeast(lower)
    return if (raised.min > upper) null else raised.withMaxAtMost(upper)
}

/** A single pass's explicit change to its input problem. */
class PassDelta(
    /** Indices of input factors removed or replaced. */
    val droppedIndices: IntArray = emptyIntArray(),
    /** New or replacement factors to append after the retained input factors. */
    val addedFactors: List<Factor> = emptyList(),
    /** Directly tightened integer domains, or `null` when unchanged. */
    val domains: Array<IntDomain>? = null,
    /** Lifts a transformed sample to this pass's input variable space. */
    val reconstruct: ((Sample) -> Sample)? = null,
    /** Whether the pass proved infeasibility. */
    val infeasible: Boolean = false,
) {
    /** Replacement objective committed with this delta. */
    var objective: LinearObjective? = null
        internal set

    // Nonempty steps describe the entire finite reconstruction, including every written column.
    internal var rebuild: SourceRebuilds = SourceRebuilds.NONE

    internal var realLower: DoubleArray? = null
    internal var realUpper: DoubleArray? = null

    /** Whether the pass left factors, domains and reconstruction unchanged. */
    val isEmpty: Boolean get() = droppedIndices.isEmpty() && addedFactors.isEmpty() &&
        domains == null && reconstruct == null && rebuild.isEmpty && realLower == null && realUpper == null
}

// A transform offered to the source lane may only rewrite factors and refute; a domain or sample lift is
// rejected rather than dropped. A finite domain is not weakened into a range either: its hull would state
// a bound the pass never proved, and its holes would be lost.
internal fun PassDelta.asSourceDelta(): SourceDelta {
    require(domains == null && reconstruct == null) { "source presolve may only rewrite factors" }
    return SourceDelta(
        droppedIndices, addedFactors, infeasible = infeasible, realLower = realLower, realUpper = realUpper,
    )
}
