package com.eignex.klause.theory.transcendental

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchModelKey
import com.eignex.klause.solver.search.SearchTheoryDecision
import com.eignex.klause.solver.search.completedSearchSample
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.tighten
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

internal data class TranscendentalSplit(
    val coordinate: Int,
    val boundary: BigFraction,
    val atMost: Boolean,
) : SearchTheoryDecision

/**
 * The split depth at which a traversal leaves a region undecided. A null [maximum] lets [deepen] raise it between
 * passes; without any limit a depth-first search would refine one region forever and never reach its sibling.
 */
@InternalKlauseApi
class TranscendentalSplitDepth(private val maximum: Int? = null) {
    private var limit = maximum ?: INITIAL_SPLIT_DEPTH
    private var truncated = false
    val deepened: Boolean get() = maximum == null && limit > INITIAL_SPLIT_DEPTH

    fun admits(depth: Int): Boolean = (depth < limit).also { if (!it) truncated = true }

    fun deepen(): Boolean {
        if (maximum != null || !truncated) return false
        limit += SPLIT_DEPTH_STEP
        truncated = false
        return true
    }
}

/**
 * The comparison series-term cap for one deepening pass. Starting small lets a pass skip over equal or
 * slow-to-separate comparisons and finish cheaper atoms or branches first; [deepen] doubles the cap only
 * when a comparison actually reached it.
 */
@InternalKlauseApi
class TranscendentalComparisonPrecision(
    private val initial: Int = INITIAL_COMPARISON_TERMS,
) {
    var limit: Int = initial
        private set
    private var truncated = false

    fun recordTruncation() {
        truncated = true
    }

    fun deepen(): Boolean {
        if (!truncated || limit > ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2) return false
        limit *= 2
        truncated = false
        return true
    }
}

@InternalKlauseApi
class TranscendentalSearchComponent(
    private val source: TranscendentalProblem,
    private val service: TranscendentalTheoryService,
    private val root: TranscendentalCondition = TranscendentalCondition(),
    private val depth: TranscendentalSplitDepth = TranscendentalSplitDepth(),
    rootUnknown: Boolean = false,
    private val finiteIntegers: Map<Int, Int> = emptyMap(),
    private val capture: ((TranscendentalWitness) -> Sample)? = null,
    private val precision: TranscendentalComparisonPrecision? = null,
) : SearchBrancher, SearchBranchProposal {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    val witnessKey = SearchModelKey(TranscendentalWitness::class)
    private val integerCoordinates = source.integerCoordinates.toSet()

    // Only these can change an answer of the service. A circuit beside the formula has many more, whose values would
    // each repeat a check and lengthen every conflict.
    private val booleans = service.booleansOf(root).sorted().toIntArray()
    private val decisions = ArrayList<Pair<Int, Pair<SearchDecision, TranscendentalSplit>>>()
    private var outcome: TranscendentalCheckResult? = if (rootUnknown) TranscendentalCheckResult.Unknown else null
    private var signature: TranscendentalCondition? = if (rootUnknown) root else null

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (decision is SearchDecision.Theory) {
            val registered = decision.decision as? RegisteredTheoryDecision
            val payload = registered?.payload ?: decision.decision
            if (payload is TranscendentalSplit) {
                decisions.add(context.decisionLevel to (decision to payload))
            }
        }
        return ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        while (decisions.lastOrNull()?.first?.let { it > decisionLevel } == true) {
            decisions.removeAt(decisions.lastIndex)
        }
    }

    override fun initialize(context: SearchContext): ComponentResult = propagate(context)

    @Suppress("ReturnCount")
    override fun propagate(context: SearchContext): ComponentResult {
        if (context.cancelled()) return ComponentResult.Consistent
        val current = condition(context)
        if (hasLocalContradiction(context, current)) {
            outcome = TranscendentalCheckResult.Refuted
            signature = current
            return ComponentResult.Conflict(explainConflict(context))
        }
        // Defer expensive transcendental B&B/CAD checks on partial discrete assignments until the Booleans they read
        // and the finite integers are complete, unless evaluating the root or refining an active split box.
        if (context.decisionLevel > 0 && decisions.isEmpty() && !isRegionComplete(context)) {
            return ComponentResult.Consistent
        }
        return when (evaluate(context, current)) {
            TranscendentalCheckResult.Refuted -> ComponentResult.Conflict(explainConflict(context))
            else -> ComponentResult.Consistent
        }
    }

    override fun check(context: SearchContext): ComponentCheck {
        if ((0 until source.boolCount).any { context.boolValue(it) == null } || !isRegionComplete(context)) {
            return ComponentCheck.Indeterminate
        }
        return when (evaluate(context)) {
            is TranscendentalCheckResult.Witness -> ComponentCheck.Feasible
            TranscendentalCheckResult.Refuted -> ComponentCheck.Infeasible(explainConflict(context))
            else -> ComponentCheck.Indeterminate
        }
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        if (evaluate(context) != TranscendentalCheckResult.Unknown || source.numericCount == 0 ||
            service.exhausted || context.cancelled()
        ) return null
        val condition = condition(context)
        val candidates = (0 until source.numericCount).filter {
            it !in finiteIntegers.values &&
                (condition.rational.lower[it] == null || condition.rational.lower[it] != condition.rational.upper[it])
        }
        if (candidates.isEmpty() || !depth.admits(decisions.size)) return null
        val coordinate = candidates[decisions.size % candidates.size]
        val lower = condition.rational.lower[coordinate]
        val upper = condition.rational.upper[coordinate]
        val middle = when {
            lower != null && upper != null -> {
                val midpoint = (lower + upper) * BigFraction.ofLong(2).reciprocal()
                if (coordinate in integerCoordinates) BigFraction.ofInteger(midpoint.floorInteger()) else midpoint
            }
            lower != null -> lower + BigFraction.ONE
            upper != null -> upper - BigFraction.ONE
            else -> BigFraction.ZERO
        }
        val positive = TranscendentalSplit(coordinate, middle, true)
        val negative = TranscendentalSplit(coordinate, middle, false)
        return context.registerAtom(positive, negative)?.alternatives()
            ?: listOf(SearchDecision.Theory(positive), SearchDecision.Theory(negative))
    }

    override fun contributeModel(model: SearchModel, context: SearchContext) {
        val checked = (requireNotNull(outcome) as TranscendentalCheckResult.Witness).value
        val bools = checked.bools
        for (id in bools.indices) context.boolValue(id)?.let { bools[id] = it }
        val witness = checked.withBooleans(bools)
        model.contribute(witnessKey, witness)
        capture?.let { model.contribute(completedSearchSample, it(witness)) }
    }

    private fun isRegionComplete(context: SearchContext): Boolean =
        booleans.all { context.boolValue(it) != null } &&
            finiteIntegers.keys.all {
                val lower = context.intLowerBound(it)
                lower != null && lower == context.intUpperBound(it)
            }

    private fun hasLocalContradiction(context: SearchContext, current: TranscendentalCondition): Boolean =
        root.rational.bools.any { (id, value) -> context.boolValue(id)?.let { it != value } == true } ||
            current.rational.lower.any { (id, lo) ->
                current.rational.upper[id]?.let { hi ->
                    lo > hi || (lo == hi && (id in current.lowerStrict || id in current.upperStrict))
                } == true
            }

    private fun explainConflict(context: SearchContext): SearchExplanation? {
        if (context.decisionLevel == 0) return SearchExplanation(intArrayOf())
        val premises = ArrayList<SearchAtomPremise>()
        for (id in booleans) {
            context.boolValue(id)?.let { truth ->
                premises += SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(id, truth)))
            }
        }
        for (id in finiteIntegers.keys) {
            if (context.intLowerBound(id) != null) premises += context.intLowerBoundPremise(id)
            if (context.intUpperBound(id) != null) premises += context.intUpperBoundPremise(id)
        }
        for ((_, entry) in decisions) {
            premises += SearchAtomPremise.Asserted(entry.first)
        }
        return context.explainAtoms(SearchAtomPremise.All(premises))
    }

    private fun evaluate(
        context: SearchContext,
        precomputed: TranscendentalCondition? = null,
    ): TranscendentalCheckResult {
        if (context.cancelled()) return TranscendentalCheckResult.Unknown
        val current = precomputed ?: condition(context)
        if (signature?.let {
                it.rational == current.rational && it.lowerStrict == current.lowerStrict &&
                    it.upperStrict == current.upperStrict
            } == true) outcome?.let { return it }
        if (hasLocalContradiction(context, current)) {
            return TranscendentalCheckResult.Refuted.also {
                outcome = it
                signature = current
            }
        }
        if (!context.consumeCheck() || context.cancelled()) return TranscendentalCheckResult.Unknown
        return service.check(
            current,
            ExecutionControl { context.cancelled() },
            comparisonPrecision = precision,
        ).also {
            if (it != TranscendentalCheckResult.Unknown || !context.cancelled()) {
                outcome = it
                signature = current
            }
        }
    }

    private fun condition(context: SearchContext): TranscendentalCondition {
        val lower = root.rational.lower.toMutableMap()
        val upper = root.rational.upper.toMutableMap()
        val strictLower = root.lowerStrict.toMutableSet()
        val strictUpper = root.upperStrict.toMutableSet()
        for ((id, coordinate) in finiteIntegers) {
            context.intLowerBound(id)?.let { value ->
                if (lower.tighten(coordinate, BigFraction.ofLong(value), upper = false)) strictLower.remove(coordinate)
            }
            context.intUpperBound(id)?.let { value ->
                if (upper.tighten(coordinate, BigFraction.ofLong(value), upper = true)) strictUpper.remove(coordinate)
            }
        }
        for ((_, entry) in decisions) {
            val split = entry.second
            if (split.atMost) {
                if (upper.tighten(split.coordinate, split.boundary, upper = true)) strictUpper.remove(split.coordinate)
            } else {
                val old = lower[split.coordinate]
                if (old == null || split.boundary >= old) {
                    lower[split.coordinate] = split.boundary
                    strictLower.add(split.coordinate)
                }
            }
        }
        // Open integer coordinates carry only integral solutions, so fractional or strict bounds tighten to integers.
        for (coordinate in integerCoordinates) {
            lower[coordinate]?.let { bound ->
                val tightened = if (coordinate in strictLower) {
                    bound.floorInteger() + BIG_ONE
                } else {
                    bound.ceilInteger()
                }
                lower[coordinate] = BigFraction.ofInteger(tightened)
                strictLower.remove(coordinate)
            }
            upper[coordinate]?.let { bound ->
                val tightened = if (coordinate in strictUpper) {
                    bound.ceilInteger() - BIG_ONE
                } else {
                    bound.floorInteger()
                }
                upper[coordinate] = BigFraction.ofInteger(tightened)
                strictUpper.remove(coordinate)
            }
        }
        val bools = booleans.toList().mapNotNull { id -> context.boolValue(id)?.let { id to it } }.toMap()
        return TranscendentalCondition(
            PolynomialCondition(root.rational.bools + bools, lower, upper), strictLower, strictUpper, root.objective,
        )
    }
}
