package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.randomValue
import com.eignex.util.collections.IntHashSet

internal class LiteralChannelRepair(
    private val state: LocalSearchState,
    private val sink: MoveSink,
    private val limit: Int = state.tuning.repairMaxAlternatives,
) {
    private var visitsLeft: Int = LITERAL_CHANNEL_MAX_VISITS
    private var failedPredicates: IntHashSet? = null

    fun propose(output: Int, target: Long): Int = propose(output, target, 0, limit)

    fun proposePredicate(indicator: Int, desired: Boolean): Int = proposePredicate(indicator, desired, 0, limit)

    internal fun hasBudget(): Boolean = visitsLeft > 0

    internal fun proposeNestedPredicate(indicator: Int, desired: Boolean, depth: Int, remaining: Int): Int =
        proposePredicate(indicator, desired, depth, remaining)

    internal fun proposeIntInput(variable: Int, target: Long, depth: Int, remaining: Int): Int =
        input(variable, target, depth, remaining)

    private fun propose(variable: Int, target: Long, depth: Int, remaining: Int): Int {
        val tuning = state.tuning
        if (depth >= tuning.repairMaxDepth || remaining <= 0 || target !in 0L..1L ||
            target !in state.rootDomains[variable] || !sink.allowsDefinedInt(variable)
        ) return 0
        val network = state.invariants ?: return 0
        val channel = network.literalChannel(variable) ?: return 0
        val b = Lit.variable(channel.literal)
        val desired = (target == 1L) == Lit.isPositive(channel.literal)
        if (state.assumptions.isFrozenBool(b) || state.assignment.boolValue(b) == desired) return 0
        if (sink.allowsBool(b)) {
            val coordinated = searchedChoices(variable, b, desired, minOf(remaining, tuning.repairMaxAlternatives))
            if (coordinated > 0) return coordinated
            val before = sink.size
            sink.addBoolFlip(b)
            return sink.size - before
        }
        return proposePredicate(b, desired, depth, remaining)
    }

    private fun proposePredicate(b: Int, desired: Boolean, depth: Int, remaining: Int): Int {
        if (depth >= state.tuning.repairMaxDepth || remaining <= 0 || visitsLeft <= 0 ||
            state.assumptions.isFrozenBool(b) ||
            !sink.allowsDefinedBool(b) || state.assignment.boolValue(b) == desired
        ) return 0
        val key = (b shl 1) or if (desired) 1 else 0
        if (failedPredicates?.contains(key) == true) return 0
        visitsLeft--
        val added = proposePredicateBody(b, desired, depth, remaining)
        if (added == 0 && visitsLeft > 0) {
            (failedPredicates ?: IntHashSet().also { failedPredicates = it }).add(key)
        }
        return added
    }

    private fun proposePredicateBody(b: Int, desired: Boolean, depth: Int, remaining: Int): Int {
        val network = state.invariants ?: return 0
        val literal = network.booleanLiteral(b)
        if (literal != null) {
            val source = Lit.variable(literal)
            val target = desired == Lit.isPositive(literal)
            if (state.assumptions.isFrozenBool(source) || state.assignment.boolValue(source) == target) return 0
            if (!sink.allowsBool(source)) return proposePredicate(source, target, depth + 1, remaining)
            val before = sink.size
            sink.addBoolFlip(source)
            return sink.size - before
        }
        val predicate = network.unaryPredicate(b)
        if (predicate == null) {
            val writerIdx = network.boolWriter(b)
            if (writerIdx < 0) return 0
            return BooleanDefinitionRepair(state, sink, this)
                .propose(network.node(writerIdx), desired, depth, remaining)
        }
        val domain = state.rootDomains[predicate.input]
        val equality = (predicate.op == LinearOp.EQ && desired) || (predicate.op == LinearOp.NE && !desired)
        if (equality) {
            if (predicate.value !in domain) return 0
            return input(predicate.input, predicate.value, depth, minOf(remaining, state.tuning.repairMaxAlternatives))
        }
        if (predicate.op == LinearOp.EQ || predicate.op == LinearOp.NE) {
            return predicateAlternatives(predicate, desired, depth, remaining)
        }
        val below = (predicate.op == LinearOp.LE) == desired
        val threshold = when {
            !desired && predicate.op == LinearOp.LE -> {
                if (predicate.value == Long.MAX_VALUE) return 0
                predicate.value + 1L
            }
            !desired && predicate.op == LinearOp.GE -> {
                if (predicate.value == Long.MIN_VALUE) return 0
                predicate.value - 1L
            }
            else -> predicate.value
        }
        if ((below && threshold < domain.min) || (!below && threshold > domain.max)) return 0
        val clamped = domain.clamp(threshold)
        val target = when {
            below && clamped > threshold -> domain.lower(clamped)
            !below && clamped < threshold -> domain.higher(clamped)
            else -> clamped
        }
        if (predicate.holds(target) != desired) return 0
        return input(predicate.input, target, depth, minOf(remaining, state.tuning.repairMaxAlternatives))
    }

    private fun predicateAlternatives(
        predicate: UnaryPredicateDefinition,
        desired: Boolean,
        depth: Int,
        remaining: Int,
    ): Int {
        val tuning = state.tuning
        val domain = state.rootDomains[predicate.input]
        val maxChoiceValues = tuning.repairMaxChoiceValues
        val span = domain.spanOrNull(maxChoiceValues)
        val offset = if (span == null) 0 else state.rng.nextInt(span.size)
        var next = if (span == null) domain.randomValue(state.rng) else 0L
        var added = 0
        val cap = minOf(remaining, tuning.repairMaxAlternatives)
        for (i in 0 until (span?.size ?: maxChoiceValues.coerceAtMost(Int.MAX_VALUE.toLong()).toInt())) {
            val value = if (span == null) next else span.valueAt((offset + i) % span.size)
            if (span == null) next = if (next == domain.max) domain.min else domain.higher(next)
            if (predicate.holds(value) != desired || value == state.assignment.intValue(predicate.input)) continue
            added += input(predicate.input, value, depth, cap - added)
            if (added >= cap) break
        }
        return added
    }

    private fun searchedChoices(channel: Int, indicator: Int, desired: Boolean, remaining: Int): Int {
        var added = 0
        for (fid in state.projection.boolOccurrences[indicator]) {
            val row = (state.problem.factors[fid] as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: continue
            if (row.op != LinearOp.EQ || row.vars.size != 1 || row.vars[0] == channel) continue
            val constants = row.integerConstants ?: continue
            val variable = row.vars[0]
            if (constants.coeff(0) != 1L || !sink.allowsInt(variable)) continue
            val domain = state.rootDomains[variable]
            if (desired) {
                val target = constants.bound
                if (target !in domain || target == state.assignment.intValue(variable)) continue
                val before = sink.size
                sink.addChannelingIntSet(state, variable, target)
                added += sink.size - before
            } else {
                val span = domain.spanOrNull(state.tuning.repairMaxChoiceValues) ?: continue
                val offset = state.rng.nextInt(span.size)
                for (i in 0 until span.size) {
                    val target = span.valueAt((offset + i) % span.size)
                    if (target == constants.bound || target == state.assignment.intValue(variable)) continue
                    val before = sink.size
                    sink.addChannelingIntSet(state, variable, target)
                    added += sink.size - before
                    if (added >= remaining) break
                }
            }
            if (added >= remaining) break
        }
        return added
    }

    private fun input(variable: Int, target: Long, depth: Int, remaining: Int): Int {
        if (!sink.allowsDefinedInt(variable)) return 0
        if (state.invariants?.literalChannel(variable) != null) return propose(variable, target, depth + 1, remaining)
        val before = sink.size
        sink.addChannelingIntSet(state, variable, target)
        return sink.size - before
    }
}
