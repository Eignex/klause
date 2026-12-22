package com.eignex.klause.factor

import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.BuiltInScoringProjectionProvider
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.ScoringCapability
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

/**
 * Generic reification wrapper: `auxBoolVar ↔ body`, where [body] is any discrete [Factor] with an
 * exact built-in assignment check.
 *
 * Retains [body] compactly without expanding it during compilation or parsing. Budgeted presolve may
 * replace `auxBoolVar = true` with [body] or decompose supported body factors (`NValue`, `Cumulative`)
 * under the caller's budget; otherwise native propagation and local search enforce the equivalence directly.
 */
class Reified(
    /** The reifying Boolean variable id, true iff [body] holds. */
    override val auxBoolVar: Int,
    /** The reified discrete constraint. */
    val body: Factor,
) : ReifiedFactor {

    init {
        require(auxBoolVar >= 0) { "reified: auxBoolVar must be >= 0, got $auxBoolVar" }
        require(body !is Reified) { "reified: nested Reified factors are not supported" }
        require(body.variables.reals.isEmpty()) { "reified: real-valued body factors are not supported" }
        val scoring = BuiltInScoringProjectionProvider.select(body)
        require(
            scoring != null &&
                scoring.capability != ScoringCapability.INERT &&
                scoring.assignmentCheck == AssignmentCheckCapability.EXACT,
        ) {
            "reified: body factor ${body::class.simpleName} does not have an exact discrete assignment check"
        }
    }

    override fun remap(mapping: VarRemap): Factor = Reified(mapping.bool(auxBoolVar), body.remap(mapping))

    override fun remapValues(valueMap: (Long) -> Long): Factor? =
        body.remapValues(valueMap)?.let { Reified(auxBoolVar, it) }

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.REIFIED) {
        int(auxBoolVar)
        body.structuralKey().writeTo(::long)
    }

    override val variables: VarList = run {
        val bodyVars = body.variables
        val bodyBools = bodyVars.boolVars
        val allBools = if (auxBoolVar in bodyBools) {
            bodyBools
        } else {
            IntArray(bodyBools.size + 1) { if (it == 0) auxBoolVar else bodyBools[it - 1] }
        }
        val bodyInts = bodyVars.ints
        if (bodyInts.isEmpty()) {
            BoolVars(allBools)
        } else {
            val span = bodyVars.spanInts
            val bound = when {
                span.isEmpty() -> bodyInts
                bodyVars is SpanIntVars -> emptyIntArray()
                else -> {
                    val spanSet = IntHashSet(span.size)
                    for (v in span) spanSet.add(v)
                    val rest = IntArrayList()
                    for (v in bodyInts) if (v !in spanSet) rest.add(v)
                    rest.toIntArray()
                }
            }
            MixedVars(
                spanInts = span,
                boundInts = bound,
                boolVars = allBools,
            )
        }
    }

    override fun holdsNow(state: LocalSearchState, factorId: Int): Boolean =
        (state.factors[factorId] as ReifiedInvariant).bodyHoldsNow(state, factorId)

    override fun residualNow(state: LocalSearchState, factorId: Int, softCap: Int): Int =
        (state.factors[factorId] as ReifiedInvariant).bodyResidualNow(state, factorId, softCap)
}
