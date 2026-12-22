package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.OptPresence
import com.eignex.klause.factor.OptionalFactor
import com.eignex.klause.factor.ReifiedFactor
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.util.arrays.emptyIntArray

/**
 * `auxBoolVar ↔ cumulative(starts, durations, resources, capacity, presents)`: reified cumulative
 * scheduling constraint evaluated over full-width 64-bit integer start times without horizon
 * enumeration or `start + duration` wraparound.
 */
class ReifiedCumulative(
    override val auxBoolVar: Int,
    /** Task start-time variable ids. */
    val starts: IntArray,
    /** Nonnegative constant task durations, aligned with [starts]. */
    val durations: LongArray,
    /** Nonnegative constant per-task resource demands, aligned with [starts]. */
    val resources: LongArray,
    /** Nonnegative constant resource capacity. */
    val capacity: Long,
    /** Per-task presence literals, or empty when every task is present. */
    override val presents: IntArray = emptyIntArray(),
) : ReifiedFactor,
    OptionalFactor {

    init {
        require(auxBoolVar >= 0) { "ReifiedCumulative auxBoolVar must be ≥ 0, got $auxBoolVar" }
        require(starts.size == durations.size && starts.size == resources.size) {
            "ReifiedCumulative arrays must match: starts=${starts.size} " +
                "durations=${durations.size} resources=${resources.size}"
        }
        require(capacity >= 0L) { "ReifiedCumulative capacity must be ≥ 0, got $capacity" }
        for (i in durations.indices) {
            require(durations[i] >= 0L) { "ReifiedCumulative durations[$i] must be ≥ 0, got ${durations[i]}" }
            require(resources[i] >= 0L) { "ReifiedCumulative resources[$i] must be ≥ 0, got ${resources[i]}" }
        }
        require(presents.isEmpty() || presents.size == starts.size) {
            "ReifiedCumulative: presents must be empty or match starts arity"
        }
    }

    override fun remap(mapping: VarRemap): Factor = ReifiedCumulative(
        mapping.bool(auxBoolVar),
        mapping.ints(starts),
        durations,
        resources,
        capacity,
        mapping.lits(presents),
    )

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.REIFIED_CUMULATIVE, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.REIFIED_CUMULATIVE, mapping, ::buildKey)

    private fun buildKey(sink: KeySink) {
        sink.boolVar(auxBoolVar)
        sink.long(capacity)
        sink.constLongs(durations)
        sink.constLongs(resources)
        sink.intVars(starts)
        sink.boolLits(presents)
    }

    override val variables: VarList = MixedVars(
        spanInts = starts,
        boolVars = OptPresence.presenceVarIds(presents).let { presentVars ->
            if (auxBoolVar in presentVars) presentVars else presentVars + auxBoolVar
        },
    )

    override fun holdsNow(state: LocalSearchState, factorId: Int): Boolean = state.longPayload[factorId] == 0L

    override fun residualNow(state: LocalSearchState, factorId: Int, softCap: Int): Int =
        compressViolation(state.longPayload[factorId], softCap)
}
