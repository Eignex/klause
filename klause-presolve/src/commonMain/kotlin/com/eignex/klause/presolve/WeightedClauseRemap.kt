package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lowering.WeightedClauseAccumulator
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

private const val PIN_NONE: Byte = 0
private const val PIN_FALSE: Byte = 1
private const val PIN_TRUE: Byte = 2

// Remaps soft clauses through proven hard pins and signed literal equivalences, folds satisfied
// and falsified clauses, normalizes surviving literals, and coalesces identical clauses. Must
// run before eliminated columns are artificially pinned in the search root.
@InternalKlauseApi
fun remapWeightedClauses(
    source: WeightedClauseSource,
    hard: BakedProblem,
    mapping: SourceMapping,
    cancellation: ExecutionControl,
): WeightedClauseSource? {
    if (cancellation()) return null
    val root = hard.rootDeductions as? PropagationResult.Implied ?: return source
    check(!mapping.stages.any { it.opaqueReconstruction }) {
        "weighted clause presolve cannot use opaque reconstruction"
    }
    val steps = mapping.rebuild.steps
    val hasMerges = steps.isNotEmpty()
    val hasPins = root.boolKeys.isNotEmpty()
    if (!hasMerges && !hasPins && source.coalesced) return source

    val width = hard.numBoolVars
    val litOfVar = if (hasMerges) buildLiteralSubstitution(width, steps, cancellation) ?: return null else null
    val pinState = if (hasPins) buildPinTable(width, root, cancellation) ?: return null else null
    val remapper = SoftClauseRemapper(source, litOfVar, pinState)
    return remapper.remap(cancellation)
}

private class SoftClauseRemapper(
    private val source: WeightedClauseSource,
    private val litOfVar: IntArray?,
    private val pinState: ByteArray?,
) {
    private val accumulator = WeightedClauseAccumulator(source.numSoftClauses)
    private val buffer = IntArrayList()
    private var fixedCost = source.fixedCost
    private var anyChanged = false

    fun remap(cancellation: ExecutionControl): WeightedClauseSource? {
        for (index in source.softWeights.indices) {
            val weight = source.softWeights[index]
            require(weight >= 0L) { "weighted clause penalty must be non-negative: $weight" }
            if (weight == 0L) {
                anyChanged = true
                continue
            }
            if (!processClause(source.softLiterals[index], weight, cancellation)) return null
        }
        if (cancellation()) return null
        val coalesced = accumulator.build()
        if (!anyChanged && !coalesced.changed && fixedCost == source.fixedCost && source.coalesced) return source
        return WeightedClauseSource(
            source.problem,
            source.numOriginalBoolVars,
            coalesced.softLiterals,
            coalesced.softWeights,
            fixedCost,
            coalesced = true,
        )
    }

    private fun processClause(raw: IntArray, weight: Long, cancellation: ExecutionControl): Boolean {
        if (cancellation.stoppedAfter(raw.size.toLong().coerceAtLeast(1L))) return false
        buffer.clear()
        var firstFalseLit = Lit.NONE
        var clauseChanged = false
        for (literal in raw) {
            val mapped = mapLiteral(literal)
            if (mapped != literal) clauseChanged = true
            val pin = pinState?.get(Lit.variable(mapped)) ?: PIN_NONE
            if (pin != PIN_NONE) {
                if ((pin == PIN_TRUE) == Lit.isPositive(mapped)) {
                    anyChanged = true
                    return true
                }
                clauseChanged = true
                if (firstFalseLit == Lit.NONE) firstFalseLit = mapped
                continue
            }
            buffer.add(mapped)
        }
        if (buffer.isEmpty()) {
            return foldFalsified(firstFalseLit, weight, cancellation)
        }
        val normalized = normalizeSurviving(raw, clauseChanged)
        if (normalized == null) {
            anyChanged = true
            return true
        }
        if (clauseChanged || normalized !== raw) anyChanged = true
        return accumulator.addNormalized(normalized, weight, cancellation)
    }

    private fun mapLiteral(literal: Int): Int {
        val subs = litOfVar ?: return literal
        val target = subs[Lit.variable(literal)]
        return if (Lit.isPositive(literal)) target else Lit.negate(target)
    }

    private fun foldFalsified(firstFalseLit: Int, weight: Long, cancellation: ExecutionControl): Boolean {
        anyChanged = true
        if (weight <= Long.MAX_VALUE - fixedCost) {
            fixedCost += weight
            return true
        }
        // Retain a single proven-false literal so exact evaluation avoids 64-bit fixed-cost overflow.
        check(firstFalseLit != Lit.NONE)
        return accumulator.addNormalized(intArrayOf(firstFalseLit), weight, cancellation)
    }

    private fun normalizeSurviving(raw: IntArray, clauseChanged: Boolean): IntArray? =
        if (!clauseChanged && source.coalesced) {
            raw
        } else {
            Lit.distinctOrNull(if (clauseChanged) buffer.toIntArray() else raw)
        }
}

private fun buildLiteralSubstitution(
    width: Int,
    steps: List<RebuildStep>,
    cancellation: ExecutionControl,
): IntArray? {
    val litOfVar = IntArray(width) { Lit.make(it, true) }
    // Replay recovery steps symbolically so each source variable maps to its surviving representative literal.
    for (step in steps) {
        if (cancellation.stoppedAfter()) return null
        check(step is RebuildStep.CopyLiteral) {
            "weighted clause presolve permits only literal equivalence rebuilds, got ${step::class.simpleName}"
        }
        val sourceLit = step.source
        val resolved = litOfVar[Lit.variable(sourceLit)]
        litOfVar[step.variable] = if (Lit.isPositive(sourceLit)) resolved else Lit.negate(resolved)
    }
    return litOfVar
}

private fun buildPinTable(
    width: Int,
    root: PropagationResult.Implied,
    cancellation: ExecutionControl,
): ByteArray? {
    val pins = ByteArray(width)
    val keys = root.boolKeys
    val values = root.boolValues
    for (i in keys.indices) {
        if (cancellation.stoppedAfter()) return null
        val variable = keys[i]
        if (variable < width) pins[variable] = if (values[i]) PIN_TRUE else PIN_FALSE
    }
    return pins
}
