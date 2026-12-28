package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanPropagator
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.ElementPropagator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo

internal class IntegerConflictLearner(private val state: PropagationState) {
    private val budget = ArithmeticLearningBudget(state)
    private val initialWork = state.work
    private val sources = GuardedIntegerSource(state, budget)
    private var eagerMarkers: MutableIntObjectMap<Any>? = null

    // One bit per [IntegerEndpointDecline] an endpoint of the current discovery reached.
    private var endpointCauses = 0

    // Cache the current conflict row's and current source row's live excess without HashMap allocation.
    private var activeRow: IntegerConflictRow? = null
    private var activeRowExcess: BigInt? = null
    private var activeSourceRow: IntegerConflictRow? = null
    private var activeSource: IntegerSourceRow? = null
    private var activeSourceUseLo: Boolean = false

    // Derivation reads a fixed live box. Normalized source rows can recur at several pivots.
    private val liveExcess: (IntegerConflictRow) -> BigInt = { row ->
        when {
            row === activeRow -> activeRowExcess ?: computeLiveExcess(row).also { activeRowExcess = it }
            row === activeSourceRow -> {
                val src = activeSource
                if (src != null) {
                    val cached = if (activeSourceUseLo) src.upperExcess else src.lowerExcess
                    cached ?: computeLiveExcess(row).also {
                        if (activeSourceUseLo) src.upperExcess = it else src.lowerExcess = it
                    }
                } else {
                    computeLiveExcess(row)
                }
            }
            else -> computeLiveExcess(row)
        }
    }

    private fun computeLiveExcess(row: IntegerConflictRow): BigInt {
        budget.spend(bytes = 64)
        return row.liveExcess(state, budget)
    }

    private fun setActiveRow(row: IntegerConflictRow, excess: BigInt? = null) {
        activeRow = row
        activeRowExcess = excess
    }

    private fun setActiveSource(source: IntegerSourceRow, useLo: Boolean, row: IntegerConflictRow) {
        activeSource = source
        activeSourceUseLo = useLo
        activeSourceRow = row
    }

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
        var seedUseLo = true
        var row = when {
            source.hasUpper && source.hasLower -> {
                val upper = normalizedSource(source, useLo = true)
                    ?: return decline(IntegerLearningDecline.SeedNormalization)
                setActiveSource(source, useLo = true, upper)
                if (liveExcess(upper) > BIG_ZERO) upper
                else {
                    seedUseLo = false
                    normalizedSource(source, useLo = false)
                }
            }
            source.hasUpper -> normalizedSource(source, useLo = true)
            source.hasLower -> {
                seedUseLo = false
                normalizedSource(source, useLo = false)
            }
            else -> null
        } ?: return decline(IntegerLearningDecline.SeedNormalization)
        setActiveSource(source, seedUseLo, row)
        state.arithmeticLearningTrace?.row("integer.seed-row", row, state)
        val seedExcess = liveExcess(row)
        if (seedExcess <= BIG_ZERO) return decline(IntegerLearningDecline.SeedNotConflicting)
        setActiveRow(row, seedExcess)
        if (factorId >= state.baseFactorCount) state.integerRowRetainedSeedUses++
        var used: LongHashSet? = null
        var pivoted = false
        var unasserted = false
        var duplicated = false
        while (true) {
            budget.spend()
            val event = reason(row, used) ?: run {
                state.declineIntegerEndpoints(endpointCauses, pivoted, unasserted, duplicated)
                return decline(IntegerLearningDecline.NoQualifiedEndpoint)
            }
            pivoted = true
            budget.spend(bytes = 48)
            val usedSet = used ?: LongHashSet(8).also { used = it }
            usedSet.add(event.key)
            state.arithmeticLearningTrace?.row("integer.pivot-row", event.row, state, event.trail)
            val combination = event.combination
            row = combination.reduced(state, budget = budget) ?: combination
            setActiveRow(row)
            // The endpoint check certifies this combination on the same live bounds.
            if (row !== combination && liveExcess(row) <= BIG_ZERO) {
                return decline(IntegerLearningDecline.CombinationLostConflict)
            }
            val duplicate = state.learned.integerRows?.anySameDirection(row.directionHash, { budget.spend() }) {
                budget.spend()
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
            val metadataSize = row.variables.size.toLong() + row.guards.size + fallback.decisionLevels.size
            budget.spend(work = metadataSize * (Long.SIZE_BITS - metadataSize.countLeadingZeroBits()),
                bytes = metadataSize * 40)
            val levels = collectDistinctSortedLevels(row, fallback.decisionLevels)
            return ConflictAnalyzer.AnalysisResult.LearnedIntegerRow(row, target, levels.size, levels, fallback)
        }
    }

    private fun collectDistinctSortedLevels(row: IntegerConflictRow, fallbackLevels: IntArray): IntArray {
        val raw = IntArrayList(row.variables.size + row.guards.size + fallbackLevels.size)
        for (index in row.variables.indices) {
            budget.spend()
            val variable = row.variables[index]
            val lvl = if (isBoolRowVar(variable)) {
                val boolVar = rowBoolVar(variable)
                if (state.boolAssignedAt(boolVar)) state.booleanReasons.levelAt(boolVar).coerceAtLeast(0) else 0
            } else {
                val lower = row.coefficients[index] > BIG_ZERO
                val domain = state.intDomains[variable]
                state.boundEstablishmentLevel(variable, if (lower) domain.min else domain.max, lower) ?: 0
            }
            raw.add(lvl)
        }
        for (guard in row.guards) {
            budget.spend()
            val variable = Lit.variable(guard)
            val lvl = if (variable < state.problem.numBoolVars) {
                if (state.boolAssignedAt(variable)) state.booleanReasons.levelAt(variable).coerceAtLeast(0) else 0
            } else {
                val atom = state.atomIdOf(variable)
                val intVar = state.atoms.intVar[atom]
                val threshold = state.atoms.threshold[atom]
                when (state.atoms.kind[atom]) {
                    AtomKind.EQ -> {
                        val lo = state.boundEstablishmentLevel(intVar, threshold, lower = true) ?: 0
                        val hi = state.boundEstablishmentLevel(intVar, threshold, lower = false) ?: 0
                        maxOf(lo, hi)
                    }
                    AtomKind.GE, AtomKind.LE -> state.boundAtomEstablishmentLevel(atom, Lit.isPositive(guard)) ?: 0
                }
            }
            raw.add(lvl)
        }
        for (lvl in fallbackLevels) raw.add(lvl)
        val sorted = raw.toIntArray()
        sorted.sort()
        var unique = 0
        for (i in sorted.indices) {
            if (i == 0 || sorted[i] != sorted[i - 1]) sorted[unique++] = sorted[i]
        }
        return if (unique == sorted.size) sorted else sorted.copyOf(unique)
    }

    private fun normalizedSource(source: IntegerSourceRow, useLo: Boolean): IntegerConflictRow? =
        source.cachedRow(useLo, budget)

    private fun sourceFactor(
        factorId: Int,
        trail: Int = state.undo.size,
        forBoundReason: Boolean = false,
    ): IntegerSourceRow? = sources.source(factorId, trail, forBoundReason)

    private fun endpointDecline(cause: IntegerEndpointDecline): Nothing? {
        endpointCauses = endpointCauses or (1 shl cause.ordinal)
        return null
    }

    private fun reason(row: IntegerConflictRow, used: LongHashSet?): BoundEvent? {
        endpointCauses = 0
        var candidates: LongArray? = null
        var count = 0
        for (index in row.variables.indices) {
            budget.spend()
            val variable = row.variables[index]
            val lower = row.coefficients[index] > BIG_ZERO
            val trail = if (isBoolRowVar(variable)) {
                val boolVar = rowBoolVar(variable)
                if (!state.boolAssignedAt(boolVar) || state.boolValueAt(boolVar) != lower) continue
                val level = state.booleanReasons.levelAt(boolVar)
                if (level <= state.bindingTop) {
                    if (state.bindingTop > 0) endpointDecline(IntegerEndpointDecline.BindingFact)
                    continue
                }
                val factorId = state.booleanReasons.factorAt(boolVar)
                if (!state.hasIntegerArithmeticSource(factorId) && !state.hasBooleanClauseReason(factorId)) {
                    endpointDecline(state.nonArithmeticBoolReason(boolVar))
                    continue
                }
                state.booleanReasons.positionAt(boolVar)
            } else {
                if (state.bindingTop > 0 &&
                    (if (lower) state.intMinLevel[variable] else state.intMaxLevel[variable]) <= state.bindingTop
                ) {
                    endpointDecline(IntegerEndpointDecline.BindingFact)
                    continue
                }
                val factorId = if (lower) state.intMinReason[variable] else state.intMaxReason[variable]
                if (!state.hasIntegerArithmeticSource(factorId)) {
                    endpointDecline(state.nonArithmeticReason(variable, lower))
                    continue
                }
                endpointTrail(variable, lower, factorId) ?: continue
            }
            val key = packUsedKey(variable, lower, trail)
            if (used != null && used.contains(key)) {
                endpointDecline(IntegerEndpointDecline.Used)
                continue
            }
            val priorities = candidates ?: run {
                budget.spend(bytes = row.variables.size.toLong() * Long.SIZE_BYTES)
                LongArray(row.variables.size).also { candidates = it }
            }
            // Signed high words order trails; complemented low words prefer the earlier coordinate on ties.
            priorities[count++] = (trail.toLong() shl Int.SIZE_BITS) or (index.toLong().inv() and 0xFFFF_FFFFL)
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
            remaining--
            priorities[0] = priorities[remaining]
            sift(0, remaining)
            budget.spend()
            qualifiedReason(row, index, (priority shr Int.SIZE_BITS).toInt())?.let { return it }
        }
        return null
    }

    private fun endpointTrail(variable: Int, lower: Boolean, factorId: Int): Int? {
        val recorded = if (lower) state.intMinAntecedents[variable] else state.intMaxAntecedents[variable]
        if (recorded == null) return endpointDecline(IntegerEndpointDecline.History)
        if (isLazyReason(recorded)) {
            if (recorded[1] != factorId) {
                state.arithmeticLearningTrace?.record("integer.endpoint-decline.marker-shape")
                return endpointDecline(IntegerEndpointDecline.History)
            }
            if (recorded.size == LAZY_PAYLOAD + 6) return recorded[2]
            if (state.factorAt(factorId) is ElementPropagator && recorded.size >= 3) return recorded[2]
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.marker-shape")
            return endpointDecline(IntegerEndpointDecline.History)
        }
        budget.spend(bytes = 48)
        val cached = eagerMarkers?.get(packMarkerKey(variable, lower))
        if (cached != null) {
            return (cached as? IntArray)?.get(2) ?: endpointDecline(sourceDecline(factorId))
        }
        return eagerEndpointTrail(variable, lower) ?: endpointDecline(IntegerEndpointDecline.History)
    }

    // A bound-reason source declines for a guard, projection or history; an unfixed Element declines as support.
    private fun sourceDecline(factorId: Int): IntegerEndpointDecline =
        if (factorId in 0 until state.baseFactorCount && state.problem.factors[factorId] is Element) {
            IntegerEndpointDecline.ElementSupport
        } else {
            IntegerEndpointDecline.Source
        }

    private fun endpointMarker(row: IntegerConflictRow, index: Int, trail: Int): IntArray? {
        val variable = row.variables[index]
        val lower = row.coefficients[index] > BIG_ZERO
        val recorded = if (lower) state.intMinAntecedents[variable] else state.intMaxAntecedents[variable]
        if (isLazyReason(recorded) && recorded.size == LAZY_PAYLOAD + 6) return recorded
        if (recorded == null) return endpointDecline(IntegerEndpointDecline.History)
        val key = packMarkerKey(variable, lower)
        val cached = eagerMarkers?.get(key)
        if (cached != null) {
            return (cached as? IntArray) ?: endpointDecline(sourceDecline(
                if (lower) state.intMinReason[variable] else state.intMaxReason[variable]))
        }
        budget.spend(bytes = 96)
        val marker = eagerEndpoint(variable, lower, trail)
        val markers = eagerMarkers ?: MutableIntObjectMap<Any>(8).also { eagerMarkers = it }
        markers.put(key, marker ?: NO_EAGER_MARKER)
        return marker
    }

    private fun eagerEndpointTrail(variable: Int, lower: Boolean): Int? {
        val live = state.intDomains[variable].let { if (lower) it.min else it.max }
        return state.boundHistory.endpointTrail(variable, lower, live, budget)
    }

    private fun eagerEndpoint(variable: Int, lower: Boolean, trail: Int): IntArray? {
        val factorId = if (lower) state.intMinReason[variable] else state.intMaxReason[variable]
        if (factorId < 0) return endpointDecline(IntegerEndpointDecline.Other)
        val source = sourceFactor(factorId, trail, forBoundReason = true)
            ?: return endpointDecline(sourceDecline(factorId))
        budget.spend(source.variables.size.toLong())
        val position = source.variables.indexOf(variable)
        if (position < 0) return endpointDecline(IntegerEndpointDecline.SourceShape)
        val positive = normalizedSource(source, source.hasUpper)?.coefficient(variable)
            ?: return endpointDecline(IntegerEndpointDecline.SourceShape)
        val useLo = source.hasUpper && (positive > BIG_ZERO) != lower
        val singleGuard = source.guards.size == 1
        return linearLazyReason(state, factorId, position, useLo, 0,
            if (singleGuard) source.guards[0] xor 1 else 0, singleGuard).also {
            it[2] = trail
        }
    }

    private fun qualifiedReason(row: IntegerConflictRow, index: Int, trail: Int): BoundEvent? {
        val variable = row.variables[index]
        if (isBoolRowVar(variable)) return qualifiedBoolReason(row, index, trail)
        val lower = row.coefficients[index] > BIG_ZERO
        val marker = endpointMarker(row, index, trail) ?: return null
        state.arithmeticLearningTrace?.marker(variable, lower, marker)
        val factorId = marker[1]
        val key = packUsedKey(variable, lower, marker[2])
        val source = sourceFactor(factorId, marker[2], forBoundReason = true)
        if (source == null) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.source", factorId.toLong())
            return endpointDecline(sourceDecline(factorId))
        }
        val extra = marker[LAZY_PAYLOAD + 5] != 0
        if (source.guards.size <= 1) {
            if (extra != (source.guards.size == 1) ||
                (extra && marker[LAZY_PAYLOAD + 4] != (source.guards[0] xor 1))) {
                state.arithmeticLearningTrace?.record("integer.endpoint-decline.guard-marker", source.guard.toLong())
                return endpointDecline(IntegerEndpointDecline.Source)
            }
        } else if (extra) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.guard-marker", source.guards.size.toLong())
            return endpointDecline(IntegerEndpointDecline.Source)
        }
        if (!guardsCompatible(row.guards, source.guards)) {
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
        if (!state.rawIntegerEndpointSupported(variable, lower, proposed, marker[2])) {
            val domain = state.intDomains[variable]
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.raw-endpoint-provenance", proposed,
                domain.min, domain.max, marker[2].toLong())
            return endpointDecline(IntegerEndpointDecline.RawEndpoint)
        }
        setActiveSource(source, useLo, sourceRow)
        return combineEndpoint(row, sourceRow, variable, factorId, marker[2], key)
    }

    private fun qualifiedBoolReason(row: IntegerConflictRow, index: Int, trail: Int): BoundEvent? {
        val variable = row.variables[index]
        val boolVar = rowBoolVar(variable)
        val lower = row.coefficients[index] > BIG_ZERO
        val factorId = state.booleanReasons.factorAt(boolVar)
        val key = packUsedKey(variable, lower, trail)
        val source = sourceFactor(factorId, trail, forBoundReason = true)
        if (source == null) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.source", factorId.toLong())
            return endpointDecline(sourceDecline(factorId))
        }
        if (!guardsCompatible(row.guards, source.guards)) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.incompatible-guard")
            return endpointDecline(IntegerEndpointDecline.Source)
        }
        var useLo = true
        val sourceRow = pickOppositeRow(source, variable, lower) { useLo = it }
            ?: return endpointDecline(IntegerEndpointDecline.SourceShape)
        state.arithmeticLearningTrace?.row("integer.endpoint-row", sourceRow, state, trail)
        val proposed = sourceRow.boundFor(state, variable, trail, budget)
        if (proposed == null) {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.unavailable-bound")
            return endpointDecline(IntegerEndpointDecline.RawEndpoint)
        }
        if (if (lower) proposed < 1L else proposed > 0L) {
            return endpointDecline(IntegerEndpointDecline.RawEndpoint)
        }
        setActiveSource(source, useLo, sourceRow)
        return combineEndpoint(row, sourceRow, variable, factorId, trail, key)
    }

    private inline fun pickOppositeRow(
        source: IntegerSourceRow,
        variable: Int,
        lower: Boolean,
        onSide: (Boolean) -> Unit,
    ): IntegerConflictRow? {
        if (source.hasUpper) {
            val upper = normalizedSource(source, useLo = true)
            if (upper != null) {
                val c = upper.coefficient(variable)
                if (c != BIG_ZERO && (c > BIG_ZERO) != lower) {
                    onSide(true)
                    return upper
                }
            }
        }
        if (source.hasLower) {
            val lowerRow = normalizedSource(source, useLo = false)
            if (lowerRow != null) {
                val c = lowerRow.coefficient(variable)
                if (c != BIG_ZERO && (c > BIG_ZERO) != lower) {
                    onSide(false)
                    return lowerRow
                }
            }
        }
        return null
    }

    private fun combineEndpoint(
        row: IntegerConflictRow,
        sourceRow: IntegerConflictRow,
        variable: Int,
        factorId: Int,
        trail: Int,
        key: Long,
    ): BoundEvent? {
        val exact = row.resolveConflict(sourceRow, variable, state, budget, liveExcess) ?: run {
            state.arithmeticLearningTrace?.record("integer.endpoint-decline.combination-shape-or-guard")
            return endpointDecline(IntegerEndpointDecline.CombinationShape)
        }
        val exactRow = (exact as? IntegerConflictRow.ConflictCombination.Violated)?.row
        // Trace rounding: 0 exact combination, 1 mixed-integer rounded reason, 2 unit-pivot division.
        var rounding = 0L
        // The exact sum loses nothing while it stays in word arithmetic. Past that, scaling the conflict side to the
        // pivot multiplies its coefficients at every step, so the reason is divided to a unit pivot instead.
        val combination = exactRow?.takeIf { it.fitsWordKernel(state, budget) }
            ?: dividedCombination(row, sourceRow, variable)?.also { rounding = 2L }
            ?: exactRow
            ?: run {
                rounding = 1L
                val reduced = sourceRow.reduced(state, sourceRow.coefficient(variable).abs(), budget)
                if (reduced == null || reduced === sourceRow) {
                    return endpointDecline(IntegerEndpointDecline.Nonconflicting)
                }
                val resolution = row.resolveConflict(reduced, variable, state, budget, liveExcess)
                    ?: return endpointDecline(IntegerEndpointDecline.CombinationShape)
                (resolution as? IntegerConflictRow.ConflictCombination.Violated)?.row
                    ?: return endpointDecline(IntegerEndpointDecline.Nonconflicting)
            }
        if (rounding == 2L) {
            state.integerRowDividedReasons++
            // The division weakens or rounds each term by the live box, which a replay reads from this record.
            state.arithmeticLearningTrace?.row("integer.divide-box", sourceRow, state)
        }
        if (factorId >= state.baseFactorCount) state.integerRowRetainedEndpointUses++
        state.arithmeticLearningTrace?.record("integer.eliminate", variable.toLong(), factorId.toLong(),
            trail.toLong(), rounding)
        return BoundEvent(sourceRow, trail, key, combination)
    }

    // The reason divided to a unit pivot, added to the unscaled conflict side, when that sum still conflicts.
    private fun dividedCombination(row: IntegerConflictRow, reason: IntegerConflictRow,
        variable: Int): IntegerConflictRow? {
        val unit = reason.dividedAtPivot(state, variable, budget) ?: return null
        if (unit === reason) return null
        return (row.resolveConflict(unit, variable, state, budget, liveExcess)
            as? IntegerConflictRow.ConflictCombination.Violated)?.row
    }

    private class BoundEvent(
        val row: IntegerConflictRow,
        val trail: Int,
        val key: Long,
        val combination: IntegerConflictRow,
    )

    private companion object {
        val NO_EAGER_MARKER = Any()

        fun packUsedKey(variable: Int, lower: Boolean, trail: Int): Long =
            (variable.toLong() shl 32) or ((if (lower) trail else trail.inv()).toLong() and 0xFFFF_FFFFL)

        fun packMarkerKey(variable: Int, lower: Boolean): Int =
            (variable shl 1) or (if (lower) 1 else 0)
    }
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
    Used,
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

internal fun PropagationState.nonArithmeticBoolReason(boolVar: Int): IntegerEndpointDecline {
    val factorId = booleanReasons.factorAt(boolVar)
    val recorded = booleanReasons.antecedentsAt(boolVar)
    return when {
        isPremiseReason(recorded) -> IntegerEndpointDecline.RelaxationPremise
        factorId < 0 -> if (recorded == null) IntegerEndpointDecline.Decision else IntegerEndpointDecline.ExternalReason
        else -> reasonFactorKind(factorId)
    }
}

private fun PropagationState.reasonFactorKind(factorId: Int): IntegerEndpointDecline = when {
    factorId >= totalFactorCount -> IntegerEndpointDecline.Other
    factorId < baseFactorCount -> sourceFactorKind(problem.factors[factorId])
    nativeEngine != null -> IntegerEndpointDecline.LearnedClause
    else -> when (factorAt(factorId)) {
        is ClausePropagator -> IntegerEndpointDecline.LearnedClause
        is PseudoBooleanPropagator, is LearnedExactPbPropagator -> IntegerEndpointDecline.PseudoBoolean
        is ObjectiveCutoffPropagator -> IntegerEndpointDecline.CutoffBooleanTerms
        is LearnedIntegerPropagator -> IntegerEndpointDecline.RetainedIneligible
        else -> IntegerEndpointDecline.Other
    }
}

// The kind of a bound reason that is no arithmetic source. Reads factor types without building a native clause view.
internal fun PropagationState.nonArithmeticReason(variable: Int, lower: Boolean): IntegerEndpointDecline {
    val factorId = if (lower) intMinReason[variable] else intMaxReason[variable]
    val recorded = if (lower) intMinAntecedents[variable] else intMaxAntecedents[variable]
    return when {
        isPremiseReason(recorded) -> IntegerEndpointDecline.RelaxationPremise
        // A decided bound that snaps past a hole cites its prior bound but remains the level's decision.
        factorId < 0 -> if (recorded == null || decidedAt(variable, lower)) {
            IntegerEndpointDecline.Decision
        } else {
            IntegerEndpointDecline.ExternalReason
        }
        else -> reasonFactorKind(factorId)
    }
}

private fun PropagationState.decidedAt(variable: Int, lower: Boolean): Boolean {
    val level = if (lower) intMinLevel[variable] else intMaxLevel[variable]
    return level in 1..levelToDecisionVar.size && levelToDecisionVar[level - 1] == problem.numBoolVars + variable
}

private fun sourceFactorKind(factor: Factor): IntegerEndpointDecline = when (factor) {
    is Clause -> IntegerEndpointDecline.Clause
    is PseudoBoolean, is Cardinality -> IntegerEndpointDecline.PseudoBoolean
    is Linear -> IntegerEndpointDecline.UnsupportedLinear
    is Element -> IntegerEndpointDecline.ElementSupport
    else -> IntegerEndpointDecline.OtherFactor
}
