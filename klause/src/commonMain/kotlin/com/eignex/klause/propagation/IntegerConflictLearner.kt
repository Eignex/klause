package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanPropagator
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo

// Derives an integer row by walking the trail down from the conflict. The working row stays violated on a box of
// historical bounds ([IntegerConflictBox]) whose cursor moves below each bound event the walk resolves, so a reason
// of an earlier event reads every variable at the bound standing before it.
internal class IntegerConflictLearner(private val state: PropagationState) {
    private val budget = ArithmeticLearningBudget(state)
    private val initialWork = state.work
    private val sources = GuardedIntegerSource(state, budget)
    private val normalized = mutableMapOf<Pair<Any, Boolean>, IntegerConflictRow?>()
    private val box = IntegerConflictBox(state, budget)

    // One bit per [IntegerEndpointDecline] an endpoint of the current discovery reached.
    private var endpointCauses = 0

    // The cause of the latest endpoint decline, which a pin keeps for later discoveries.
    private var endpointCause = IntegerEndpointDecline.Other

    // One side of a row term as [readEndpoint] last read it at a trail prefix: the bound standing there, the reason,
    // antecedents and level recorded beside it, and the trail position of the move that set it, -1 for none.
    private var endpointBound = 0L
    private var endpointReason = -1
    private var endpointRecorded: IntArray? = null
    private var endpointLevel = 0
    private var endpointEvent = -1

    // Trace rounding of the latest combination: 0 exact, 1 mixed-integer rounded reason, 2 unit-pivot division.
    private var rounding = 0L

    fun learn(
        factorId: Int,
        currentLevel: Int,
        fallback: ConflictAnalyzer.AnalysisResult.Learned,
    ): ConflictAnalyzer.AnalysisResult.LearnedIntegerRow? = try {
        derive(factorId, currentLevel, fallback)
    } catch (stop: ArithmeticLearningDeclined) {
        decline(if (stop.reason == "work") IntegerLearningDecline.Work else IntegerLearningDecline.Allocation)
    } catch (_: CheckedLongOverflowException) {
        decline(IntegerLearningDecline.Overflow)
    } finally {
        state.integerRowAnalysisWork += state.work - initialWork
    }

    private fun decline(cause: IntegerLearningDecline): Nothing? {
        state.declineIntegerRow(cause)
        return null
    }

    private fun derive(
        factorId: Int,
        currentLevel: Int,
        fallback: ConflictAnalyzer.AnalysisResult.Learned,
    ): ConflictAnalyzer.AnalysisResult.LearnedIntegerRow? {
        if (currentLevel <= state.bindingTop) return decline(IntegerLearningDecline.Root)
        if (!fallback.asserting) return decline(IntegerLearningDecline.FallbackNonasserting)
        if (fallback.literals.isEmpty()) return decline(IntegerLearningDecline.FallbackEmpty)
        if (fallback.backjumpLevel !in 0 until currentLevel) return decline(IntegerLearningDecline.FallbackTarget)
        // Search never retracts below the binding top, so the row must assert on the bounds standing there.
        val target = maxOf(fallback.backjumpLevel, state.bindingTop)
        val trail = state.integerLearningTrailAtLevel?.invoke(target)
            ?: return decline(IntegerLearningDecline.AssertionUnavailable)
        state.arithmeticLearningTrace?.record("integer.fallback-target", target.toLong(), trail.toLong())
        val source = sourceFactor(factorId) ?: return decline(IntegerLearningDecline.SeedSource)
        var row = when {
            source.hasUpper && source.hasLower -> {
                val upper = normalizedSource(source, useLo = true)
                    ?: return decline(IntegerLearningDecline.SeedNormalization)
                if (box.excess(upper) > BIG_ZERO) upper
                else normalizedSource(source, useLo = false)
            }
            source.hasUpper -> normalizedSource(source, useLo = true)
            source.hasLower -> normalizedSource(source, useLo = false)
            else -> null
        } ?: return decline(IntegerLearningDecline.SeedNormalization)
        state.arithmeticLearningTrace?.row("integer.seed-row", row, state)
        if (box.excess(row) <= BIG_ZERO) return decline(IntegerLearningDecline.SeedNotConflicting)
        if (factorId >= state.baseFactorCount) state.integerRowRetainedSeedUses++
        var steps = 0
        var pivoted = false
        var unasserted = false
        var duplicated = false
        while (true) {
            budget.spend()
            val event = resolveLatest(row, trail) ?: run {
                state.declineIntegerEndpoints(endpointCauses, pivoted, unasserted, duplicated)
                return decline(IntegerLearningDecline.NoQualifiedEndpoint)
            }
            pivoted = true
            steps++
            budget.spend(bytes = 48)
            state.arithmeticLearningTrace?.row("integer.pivot-row", event.row, state, event.trail)
            val combination = event.combination
            row = combination.reduced(state, budget = budget) ?: combination
            // The endpoint check certifies this combination on the same box.
            if (row !== combination && box.excess(row) <= BIG_ZERO) {
                return decline(IntegerLearningDecline.CombinationLostConflict)
            }
            val duplicate = state.learned.integerRows?.anySameDirection(row.directionHash, { budget.spend() }) {
                budget.spend()
                if (it.outsidePublicationSubtree) return@anySameDirection false
                if (it.row.directionHash == row.directionHash) budget.spend(row.variables.size.toLong())
                it.row.subsumes(row)
            } == true
            if (duplicate) {
                duplicated = true
                continue
            }
            val asserts = row.assertsAt(state, trail, budget)
            state.arithmeticLearningTrace?.record("integer.assertion", target.toLong(), trail.toLong(),
                if (asserts) 1 else 0)
            if (!asserts) {
                unasserted = true
                continue
            }
            // Rows beyond the word kernel propagate in exact arithmetic at every wake; the clause keeps the conflict.
            if (!row.fitsWordKernel(state, budget)) return decline(IntegerLearningDecline.Wide)
            val metadataSize = row.variables.size.toLong() + fallback.decisionLevels.size
            budget.spend(work = metadataSize * (Long.SIZE_BITS - metadataSize.countLeadingZeroBits()),
                bytes = metadataSize * 40)
            val levels = row.variables.indices.map { index ->
                budget.spend()
                val variable = row.variables[index]
                val lower = row.coefficients[index] > BIG_ZERO
                val domain = state.intDomains[variable]
                state.boundEstablishmentLevel(variable, if (lower) domain.min else domain.max, lower) ?: 0
            }.plus(fallback.decisionLevels.toList()).distinct().sorted().toIntArray()
            val workBefore = state.work
            val below = if (target > state.bindingTop) state.integerLearningTrailAtLevel?.invoke(target - 1) else null
            val deeper = below != null && row.assertsAt(state, below)
            state.work = workBefore
            row.quality = intArrayOf(if (box.pinned) 1 else 0, IntegerRowQuality.bucket(steps), if (deeper) 1 else 0,
                IntegerRowQuality.bucket(row.variables.size), IntegerRowQuality.bucket(fallback.lbd))
            return ConflictAnalyzer.AnalysisResult.LearnedIntegerRow(row, target, levels.size, levels, fallback)
        }
    }

    private fun normalizedSource(source: IntegerSourceRow, useLo: Boolean): IntegerConflictRow? {
        val key = source.identity to useLo
        if (normalized.containsKey(key)) return normalized[key]
        budget.spend(bytes = 80)
        val row = source.row(useLo, budget)
        normalized[key] = row
        return row
    }

    private fun sourceFactor(
        factorId: Int,
        trail: Int = state.undo.size,
        forBoundReason: Boolean = false,
    ): IntegerSourceRow? = sources.source(factorId, trail, forBoundReason)

    private fun endpointDecline(cause: IntegerEndpointDecline): Nothing? {
        endpointCauses = endpointCauses or (1 shl cause.ordinal)
        endpointCause = cause
        return null
    }

    // Resolves [row] through the latest qualifying bound event above [trail] and moves the box cursor to it. The
    // candidates are the row's unpinned sides, each at the event that set the bound standing at the cursor. A side
    // that declines is pinned at the bound its event set, so the row keeps relying on that bound below the event.
    private fun resolveLatest(row: IntegerConflictRow, trail: Int): BoundEvent? {
        endpointCauses = 0
        var candidates: LongArray? = null
        var count = 0
        for (index in row.variables.indices) {
            budget.spend()
            val variable = row.variables[index]
            val lower = row.coefficients[index] > BIG_ZERO
            val kept = box.pinCause(variable, lower)
            if (kept >= 0) {
                endpointCauses = endpointCauses or (1 shl kept)
                continue
            }
            readEndpoint(variable, lower, box.cursor)
            if (state.bindingTop > 0 && endpointLevel <= state.bindingTop) {
                keep(variable, lower, IntegerEndpointDecline.BindingFact)
                continue
            }
            // A bound standing at the assertion target needs no resolution for the row to assert there.
            if (endpointEvent < trail) continue
            if (!state.hasIntegerArithmeticSource(endpointReason)) {
                keep(variable, lower,
                    state.nonArithmeticReason(variable, endpointReason, endpointRecorded, endpointLevel))
                continue
            }
            val priorities = candidates ?: run {
                budget.spend(bytes = row.variables.size.toLong() * Long.SIZE_BYTES)
                LongArray(row.variables.size).also { candidates = it }
            }
            // Signed high words order trails; complemented low words prefer the earlier coordinate on ties.
            priorities[count++] = (endpointEvent.toLong() shl Int.SIZE_BITS) or (index.toLong().inv() and 0xFFFF_FFFFL)
        }
        val priorities = candidates ?: return null
        fun later(left: Long, right: Long): Boolean {
            budget.spend()
            return left > right
        }
        fun sift(start: Int, size: Int) {
            var root = start
            while (root * 2 + 1 < size) {
                budget.spend()
                var child = root * 2 + 1
                if (child + 1 < size && later(priorities[child + 1], priorities[child])) child++
                if (!later(priorities[child], priorities[root])) return
                val swap = priorities[root]
                priorities[root] = priorities[child]
                priorities[child] = swap
                root = child
            }
        }
        for (root in count / 2 - 1 downTo 0) sift(root, count)
        var remaining = count
        while (remaining > 0) {
            val priority = priorities[0]
            val index = priority.toInt().inv()
            val event = (priority shr Int.SIZE_BITS).toInt()
            remaining--
            priorities[0] = priorities[remaining]
            sift(0, remaining)
            budget.spend()
            endpointCause = IntegerEndpointDecline.Other
            qualifiedReason(row, index, event)?.let { return it }
            box.pin(row.variables[index], row.coefficients[index] > BIG_ZERO, event + 1, endpointCause)
        }
        return null
    }

    // Keeps the side [readEndpoint] just read at the bound its event set.
    private fun keep(variable: Int, lower: Boolean, cause: IntegerEndpointDecline) {
        endpointDecline(cause)
        box.pin(variable, lower, endpointEvent + 1, cause)
    }

    // The undo log keeps each move's prior state, so the state standing at a prefix is the prior state of the
    // variable's first move at or after it, or the live state when no such move exists.
    private fun readEndpoint(variable: Int, lower: Boolean, position: Int) {
        budget.spend()
        val history = state.boundHistory
        val next = if (position >= state.undo.size) -1 else history.firstMoveAtOrAfter(variable, position)
        if (next < 0) {
            val live = state.intDomains[variable]
            endpointBound = if (lower) live.min else live.max
            endpointReason = if (lower) state.intMinReason[variable] else state.intMaxReason[variable]
            endpointRecorded = if (lower) state.intMinAntecedents[variable] else state.intMaxAntecedents[variable]
            endpointLevel = if (lower) state.intMinLevel[variable] else state.intMaxLevel[variable]
        } else {
            val entry = history.movePosition(variable, next)
            endpointBound = history.priorBound(variable, lower, next)
            endpointReason = if (lower) state.undo.minReason[entry] else state.undo.maxReason[entry]
            endpointRecorded = if (lower) state.undo.minAnt[entry] else state.undo.maxAnt[entry]
            endpointLevel = if (lower) state.undo.minLvl[entry] else state.undo.maxLvl[entry]
        }
        val moves = history.movesBefore(variable, endpointBound, lower) { budget.spend() }
        endpointEvent = if (moves == 0) -1 else history.movePosition(variable, moves - 1)
    }

    // A bound-reason source declines for a guard, projection or history; an Element support reason never qualifies.
    private fun sourceDecline(factorId: Int): IntegerEndpointDecline =
        if (factorId in 0 until state.baseFactorCount && state.problem.factors[factorId] is Element) {
            IntegerEndpointDecline.ElementSupport
        } else {
            IntegerEndpointDecline.Source
        }

    // The lazy marker [readEndpoint] read, or one reconstructed for an eager arithmetic reason of the move at [event].
    private fun endpointMarker(variable: Int, lower: Boolean, event: Int): IntArray? {
        val recorded = endpointRecorded ?: return endpointDecline(IntegerEndpointDecline.History)
        if (isLazyReason(recorded)) {
            if (recorded.size != LAZY_PAYLOAD + 6 || recorded[1] != endpointReason) {
                state.arithmeticLearningTrace?.record("integer.endpoint-decline.marker-shape")
                return endpointDecline(IntegerEndpointDecline.History)
            }
            return recorded
        }
        budget.spend(bytes = 96)
        return eagerEndpoint(variable, lower, event)
    }

    private fun eagerEndpoint(variable: Int, lower: Boolean, trail: Int): IntArray? {
        val factorId = endpointReason
        if (factorId < 0) return endpointDecline(IntegerEndpointDecline.Other)
        val source = sourceFactor(factorId, trail, forBoundReason = true)
            ?: return endpointDecline(sourceDecline(factorId))
        budget.spend(source.variables.size.toLong())
        val position = source.variables.indexOf(variable)
        if (position < 0) return endpointDecline(IntegerEndpointDecline.SourceShape)
        val positive = normalizedSource(source, source.hasUpper)?.coefficient(variable)
            ?: return endpointDecline(IntegerEndpointDecline.SourceShape)
        val useLo = source.hasUpper && (positive > BIG_ZERO) != lower
        return linearLazyReason(state, factorId, position, useLo, 0,
            source.guard xor 1, source.guard != Lit.NONE).also {
            it[2] = trail
        }
    }

    private fun qualifiedReason(row: IntegerConflictRow, index: Int, event: Int): BoundEvent? {
        val variable = row.variables[index]
        val lower = row.coefficients[index] > BIG_ZERO
        readEndpoint(variable, lower, box.cursor)
        // The cursor stands above the event and no later move of this side precedes it.
        val established = endpointBound
        val marker = endpointMarker(variable, lower, event) ?: return null
        state.arithmeticLearningTrace?.marker(variable, lower, marker)
        val factorId = marker[1]
        val source = sourceFactor(factorId, marker[2], forBoundReason = true)
        if (source == null) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.source", factorId.toLong())
            return endpointDecline(sourceDecline(factorId))
        }
        val extra = marker[LAZY_PAYLOAD + 5] != 0
        if (extra != (source.guard != Lit.NONE) ||
            (extra && marker[LAZY_PAYLOAD + 4] != (source.guard xor 1))) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.guard-marker", source.guard.toLong())
            return endpointDecline(IntegerEndpointDecline.Source)
        }
        if (row.guard != Lit.NONE && source.guard != Lit.NONE && row.guard != source.guard) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.incompatible-guard")
            return endpointDecline(IntegerEndpointDecline.Source)
        }
        val position = marker[LAZY_PAYLOAD]
        if (source.variables.getOrNull(position) != variable) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.source-position")
            return endpointDecline(IntegerEndpointDecline.SourceShape)
        }
        val useLo = marker[LAZY_PAYLOAD + 1] == 1
        if (if (useLo) !source.hasUpper else !source.hasLower) {
            return endpointDecline(IntegerEndpointDecline.SourceShape)
        }
        val sourceRow = normalizedSource(source, useLo) ?: return endpointDecline(IntegerEndpointDecline.SourceShape)
        if ((sourceRow.coefficient(variable) > BIG_ZERO) == lower) {
            return endpointDecline(IntegerEndpointDecline.SourceShape)
        }
        state.arithmeticLearningTrace?.row("integer.endpoint-row", sourceRow, state, marker[2])
        val proposed = sourceRow.boundFor(state, variable, marker[2], budget)
        if (proposed == null) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.unavailable-bound")
            return endpointDecline(IntegerEndpointDecline.RawEndpoint)
        }
        if (!state.rawIntegerEndpointSupported(variable, lower, proposed, marker[2], established)) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.raw-endpoint-provenance", proposed,
                box.bound(variable, lower = true), box.bound(variable, lower = false), marker[2].toLong())
            return endpointDecline(IntegerEndpointDecline.RawEndpoint)
        }
        val standing = box.cursor
        box.cursor = event
        val combination = combinationAt(row, sourceRow, variable) ?: run {
            box.cursor = standing
            return null
        }
        if (rounding == 2L) state.integerRowDividedReasons++
        if (factorId >= state.baseFactorCount) {
            state.integerRowRetainedEndpointUses++
            state.noteLearnedRowRead(factorId)
        }
        state.arithmeticLearningTrace?.record("integer.eliminate", variable.toLong(), factorId.toLong(),
            marker[2].toLong(), rounding)
        return BoundEvent(sourceRow, marker[2], combination)
    }

    // The combination eliminating [variable], with every excess and minimum read on the box at the event's prefix.
    private fun combinationAt(row: IntegerConflictRow, sourceRow: IntegerConflictRow,
        variable: Int): IntegerConflictRow? {
        rounding = 0L
        val exact = row.resolveConflict(sourceRow, variable, state, budget, box) ?: run {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.combination-shape-or-guard")
            return endpointDecline(IntegerEndpointDecline.CombinationShape)
        }
        val exactRow = (exact as? IntegerConflictRow.ConflictCombination.Violated)?.row
        // The exact sum loses nothing while it stays in word arithmetic. Past that, scaling the conflict side to the
        // pivot multiplies its coefficients at every step, so the reason is divided to a unit pivot instead.
        return exactRow?.takeIf { it.fitsWordKernel(state, budget) }
            ?: dividedCombination(row, sourceRow, variable)?.also { rounding = 2L }
            ?: exactRow
            ?: run {
                rounding = 1L
                val reduced = sourceRow.reduced(state, sourceRow.coefficient(variable).abs(), budget)
                if (reduced == null || reduced === sourceRow) {
                    return endpointDecline(IntegerEndpointDecline.Nonconflicting)
                }
                val resolution = row.resolveConflict(reduced, variable, state, budget, box)
                    ?: return endpointDecline(IntegerEndpointDecline.CombinationShape)
                (resolution as? IntegerConflictRow.ConflictCombination.Violated)?.row
                    ?: return endpointDecline(IntegerEndpointDecline.Nonconflicting)
            }
    }

    // The reason divided to a unit pivot, added to the unscaled conflict side, when that sum still conflicts.
    private fun dividedCombination(row: IntegerConflictRow, reason: IntegerConflictRow,
        variable: Int): IntegerConflictRow? {
        val unit = reason.dividedAtPivot(state, variable, budget, box) ?: return null
        if (unit === reason) return null
        return (row.resolveConflict(unit, variable, state, budget, box)
            as? IntegerConflictRow.ConflictCombination.Violated)?.row
    }

    private class BoundEvent(
        val row: IntegerConflictRow,
        val trail: Int,
        val combination: IntegerConflictRow,
    )
}

// Why a derivation produced no row. `trace` is the arithmetic trace suffix; `key` names the lifecycle counter.
internal enum class IntegerLearningDecline(val trace: String, val key: String) {
    Root("root", "learningIntegerDeclineRoot"),
    FallbackNonasserting("fallback-nonasserting", "learningIntegerDeclineFallbackNonasserting"),
    FallbackEmpty("fallback-empty", "learningIntegerDeclineFallbackEmpty"),
    FallbackTarget("fallback-target", "learningIntegerDeclineFallbackTarget"),
    AssertionUnavailable("assertion-unavailable", "learningIntegerDeclineAssertionUnavailable"),
    SeedSource("seed-source", "learningIntegerDeclineSeedSource"),
    SeedBooleanTerms("seed-boolean-terms", "learningIntegerDeclineSeedBooleanTerms"),
    SeedNormalization("seed-normalization", "learningIntegerDeclineSeedNormalization"),
    SeedNotConflicting("seed-not-conflicting", "learningIntegerDeclineSeedNotConflicting"),
    NoQualifiedEndpoint("no-qualified-endpoint", "learningIntegerDeclineNoQualifiedEndpoint"),
    CombinationLostConflict("combination-lost-conflict", "learningIntegerDeclineCombinationLostConflict"),
    Work("work", "learningIntegerDeclineWork"),
    Allocation("allocation", "learningIntegerDeclineAllocation"),
    Overflow("overflow", "learningIntegerDeclineOverflow"),
    Wide("wide", "learningIntegerDeclineWide"),
}

internal fun PropagationState.declineIntegerRow(cause: IntegerLearningDecline) {
    integerRowDeclines[cause.ordinal]++
    arithmeticLearningTrace?.record("integer.decline.${cause.trace}")
}

// Why an endpoint of a conflicting row could not be eliminated. Entries run from the earliest discovery stage to the
// latest, so a later entry got closer to a combination. [BindingFact] names a bound fixed at or below the binding
// top, which is never resolved through; [Other] through [Clause] name a bound reason that is no arithmetic source;
// the rest name the stage at which an arithmetic reason declined.
internal enum class IntegerEndpointDecline {
    BindingFact,
    Other,
    Decision,
    ExternalReason,
    RelaxationPremise,
    OtherFactor,
    UnsupportedLinear,
    ElementSupport,
    RetainedIneligible,
    CutoffBooleanTerms,
    PseudoBoolean,
    LearnedClause,
    Clause,
    History,
    Source,
    SourceShape,
    RawEndpoint,
    CombinationShape,
    Nonconflicting,
    ;

    val key: String = "learningIntegerEndpointDecline$name"
    val presentKey: String = "learningIntegerEndpointPresent$name"
}

// A declined discovery counts once under the latest stage any endpoint reached, and once per stage present.
internal fun PropagationState.declineIntegerEndpoints(
    causes: Int,
    pivoted: Boolean,
    unasserted: Boolean,
    duplicated: Boolean,
) {
    integerEndpointDeclines[if (causes == 0) 0 else Int.SIZE_BITS - 1 - causes.countLeadingZeroBits()]++
    var remaining = causes
    while (remaining != 0) {
        integerEndpointPresent[remaining.countTrailingZeroBits()]++
        remaining = remaining and (remaining - 1)
    }
    if (pivoted) integerEndpointDeclinesAfterPivot++
    if (unasserted) integerEndpointDeclinesAfterUnasserted++
    if (duplicated) integerEndpointDeclinesAfterDuplicate++
}

// The kind of a bound reason that is no arithmetic source. Reads factor types without building a native clause view.
internal fun PropagationState.nonArithmeticReason(
    variable: Int,
    factorId: Int,
    recorded: IntArray?,
    level: Int,
): IntegerEndpointDecline = when {
    isPremiseReason(recorded) -> IntegerEndpointDecline.RelaxationPremise
    // A decided bound that snaps past a hole cites its prior bound but remains the level's decision.
    factorId < 0 -> if (recorded == null || decidedAt(variable, level)) {
        IntegerEndpointDecline.Decision
    } else {
        IntegerEndpointDecline.ExternalReason
    }
    factorId >= totalFactorCount -> IntegerEndpointDecline.Other
    factorId < baseFactorCount -> sourceFactorKind(problem.factors[factorId])
    incremental -> sourceFactorKind(midlife.factors[factorId - baseFactorCount])
    nativeEngine != null -> IntegerEndpointDecline.LearnedClause
    else -> when (factorAt(factorId)) {
        is ClausePropagator -> IntegerEndpointDecline.LearnedClause
        is PseudoBooleanPropagator, is LearnedExactPbPropagator -> IntegerEndpointDecline.PseudoBoolean
        is ObjectiveCutoffPropagator -> IntegerEndpointDecline.CutoffBooleanTerms
        is LearnedIntegerPropagator -> IntegerEndpointDecline.RetainedIneligible
        else -> IntegerEndpointDecline.Other
    }
}

private fun PropagationState.decidedAt(variable: Int, level: Int): Boolean =
    level in 1..levelToDecisionVar.size && levelToDecisionVar[level - 1] == problem.numBoolVars + variable

private fun sourceFactorKind(factor: Factor): IntegerEndpointDecline = when (factor) {
    is Clause -> IntegerEndpointDecline.Clause
    is PseudoBoolean, is Cardinality -> IntegerEndpointDecline.PseudoBoolean
    is Linear -> IntegerEndpointDecline.UnsupportedLinear
    is Element -> IntegerEndpointDecline.ElementSupport
    else -> IntegerEndpointDecline.OtherFactor
}
