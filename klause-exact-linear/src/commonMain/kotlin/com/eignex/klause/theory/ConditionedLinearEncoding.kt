package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.LinearEncodingInterrupted
import com.eignex.klause.lowering.LinearFormulaLowering
import com.eignex.klause.lowering.powerBounds
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf

@InternalKlauseApi
fun PreparedFactorProjections.conditionedLinearSupported(
    index: Int,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Boolean = conditionedLinearDomains(index, cancellation) != null

private fun PreparedFactorProjections.conditionedLinearDomains(
    index: Int,
    cancellation: ExecutionControl,
): List<Pair<SourceIntId, IntSpan>>? {
    val selected = capturedEncoder(index, EncodingTarget.LINEAR) ?: return null
    if (selected.support != EncoderSupport.CONDITIONED || selected.requiredBooleans.isNotEmpty()) return null
    val conditions = selected.requiredIntegers.distinct()
    var cases = 1L
    return conditions.map { id ->
        if (cancellation()) return null
        if (cancellation.stoppedAfter()) return null
        if (id.index !in 0 until problem.numIntVars || !problem.intBounds.hasLower(id.index) ||
            !problem.intBounds.hasUpper(id.index)
        ) return null
        val values = problem.declaredIntDomains.finiteDomain(id.index)
        // The conditioned power encoder needs a representable result for every base it pins.
        val factor = problem.factors[index]
        if (factor is Power && powerBounds(values.min, values.max, factor.exponent) == null) return null
        val domain = values.spanOrNull(MAX_CONDITIONED_LINEAR_CASES.toLong()) ?: return null
        cases *= domain.size.toLong()
        if (cases > MAX_CONDITIONED_LINEAR_CASES) return null
        id to domain
    }
}

internal fun PreparedFactorProjections.installConditionedLinearFactor(
    index: Int,
    integerPins: Map<SourceIntId, BigInt>,
    booleanPins: Map<SourceBoolId, Boolean>,
    cancellation: ExecutionControl,
    allocator: EncodingRealAllocator,
    onDecline: (EncoderDecline) -> Unit,
    conditions: EncodingConditions = EncodingConditions.of(integerPins, booleanPins),
): List<EncodedTheoryFactor>? {
    val domains = conditionedLinearDomains(index, cancellation) ?: run {
        onDecline(if (cancellation()) EncoderDecline.RESOURCE else EncoderDecline.CONDITIONS)
        return null
    }
    val source = problem.factors[index]
    val lowering = LinearFormulaLowering(cancellation)
    val result = ArrayList<EncodedTheoryFactor>()
    val pins = integerPins.toMutableMap()
    fun install(position: Int): Boolean {
        lowering.checkpoint()
        if (position < domains.size) {
            val (id, domain) = domains[position]
            val fixed = integerPins[id]
            var matched = false
            for (offset in 0 until domain.size) {
                lowering.checkpoint()
                val value = bigIntOf(domain.valueAt(offset))
                if (fixed != null && value != fixed) continue
                matched = true
                pins[id] = value
                if (!install(position + 1)) return false
            }
            if (!matched) {
                onDecline(EncoderDecline.CONDITIONS)
                return false
            }
            if (fixed == null) pins.remove(id) else pins[id] = fixed
            return true
        }
        val relations = installLinearFactor(index, EncodingTarget.LINEAR, pins, booleanPins,
            cancellation, allocator, onDecline) ?: return false
        val guards = domains.map { (id, _) ->
            ExactSearchRow.of(intArrayOf(Term.ofIntVar(id.index)),
                listOf(BigFraction.ONE), LinearOp.NE, BigFraction.ofInteger(checkNotNull(pins[id])))
        }
        for (relation in relations) {
            lowering.checkpoint()
            val clauses = lowering.or(listOf(listOf(guards), lowering.relation(relation.linearForm)))
            val previous = relation.attribution
            val attribution = EncodingAttribution(previous.sourceFactorIndex,
                previous.booleans, (previous.integers + domains.map { it.first }).distinct(), previous.reals,
                auxiliaries = previous.auxiliaries, affineAuxiliaries = previous.affineAuxiliaries,
                linearGuards = previous.linearGuards, conditions = conditions)
            for (form in lowering.forms(clauses)) result += EncodedTheoryFactor(source, form, attribution)
        }
        return true
    }
    return try {
        if (!install(0) || cancellation()) {
            if (cancellation()) onDecline(EncoderDecline.RESOURCE)
            null
        } else result
    } catch (_: LinearEncodingInterrupted) {
        onDecline(EncoderDecline.RESOURCE)
        null
    }
}
