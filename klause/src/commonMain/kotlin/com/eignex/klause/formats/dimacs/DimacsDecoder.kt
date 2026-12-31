@file:Suppress("MatchingDeclarationName")

package com.eignex.klause.formats.dimacs

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lowering.WeightedClauseAccumulator
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter

@Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
internal fun lowerDimacsDocument(
    numVars: Int,
    clauses: List<IntArray>,
    triviallyUnsat: Boolean,
    semantics: EffectiveSourceSemantics,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    softClauses: List<WeightedCnfClause>? = null,
    fixedCost: Long = 0L,
): DeferredSourceOutcome {
    if (cancellation()) return cancelled()
    require(numVars in 0..Lit.MAX_BOOL_VARS) { "Boolean variable count out of range: $numVars" }
    require(fixedCost >= 0L) { "WCNF fixed cost must be non-negative: $fixedCost" }

    // An empty hard clause refutes the model, but every declared literal and weight still needs validation.
    val ids = if (triviallyUnsat) null else BooleanSourceLayout.Builder(numVars)
    val role = if (softClauses == null) "clause" else "hard clause"
    for ((index, clause) in clauses.withIndex()) {
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) return cancelled()
        if (ids == null) validateClauseLiterals(clause, numVars, role, index) else ids.includeLiterals(clause)
    }

    var cost = fixedCost
    val accumulator = if (ids != null && softClauses != null) WeightedClauseAccumulator(softClauses.size) else null
    for ((index, soft) in softClauses.orEmpty().withIndex()) {
        if (cancellation.stoppedAfter(soft.literals.size.toLong().coerceAtLeast(1L))) return cancelled()
        validateSoftClause(soft, numVars, index)
        if (ids == null || soft.weight == 0L) continue
        if (soft.literals.isEmpty()) {
            if (cost > Long.MAX_VALUE - soft.weight) {
                return DeferredSourceOutcome.Declined(
                    TerminationReason.RepresentationDeclined,
                    "DIMACS wcnf fixed objective cost exceeds the supported 64-bit range",
                )
            }
            cost += soft.weight
            continue
        }
        val literals = Lit.distinctOrNull(soft.literals) ?: continue
        ids.includeLiterals(literals)
        if (!checkNotNull(accumulator).addNormalized(literals, soft.weight, cancellation)) return cancelled()
    }
    if (ids == null) return DeferredSourceOutcome.Refuted(semantics)
    if (accumulator != null && cancellation()) return cancelled()
    val coalesced = accumulator?.build()
    val layout = ids.build()
    val problem = clauseProblem(numVars, layout, clauses, settings, semantics, cancellation) ?: return cancelled()
    if (coalesced == null) return DeferredSourceOutcome.Ready(SourceAttachment(problem))
    if (layout != null && !remapSoftLiterals(coalesced.softLiterals, layout, cancellation)) return cancelled()
    val weighted = WeightedClauseSource(
        problem, numVars, coalesced.softLiterals, coalesced.softWeights, cost, coalesced = true,
    )
    return DeferredSourceOutcome.Ready(SourceAttachment(weighted), exactObjectiveValue = weighted::evaluateCost)
}

private fun cancelled() = DeferredSourceOutcome.Declined(TerminationReason.Cancelled)

private fun remapSoftLiterals(
    softLiterals: Array<IntArray>,
    layout: BooleanSourceLayout,
    cancellation: ExecutionControl,
): Boolean {
    for (index in softLiterals.indices) {
        val clause = softLiterals[index]
        if (cancellation.stoppedAfter(clause.size.toLong())) return false
        softLiterals[index] = layout.literals(clause)
    }
    return true
}

private fun validateSoftClause(soft: WeightedCnfClause, numVars: Int, index: Int) {
    require(soft.weight >= 0L) {
        "WCNF soft clause $index penalty must be non-negative: ${soft.weight}"
    }
    validateClauseLiterals(soft.literals, numVars, "soft clause", index)
}

private fun validateClauseLiterals(literals: IntArray, numVars: Int, role: String, index: Int) {
    for (literal in literals) {
        val variable = Lit.variable(literal)
        require(variable in 0 until numVars) {
            "$role $index references Boolean variable $variable outside [0, $numVars)"
        }
    }
}

private fun clauseProblem(
    numVars: Int,
    layout: BooleanSourceLayout?,
    clauses: List<IntArray>,
    settings: ProblemSettings,
    semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
): Problem? {
    val factors = Array<Factor>(clauses.size) { index ->
        val clause = clauses[index]
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) return null
        Clause(layout?.literals(clause) ?: clause)
    }
    if (cancellation()) return null
    val problem = Problem(
        layout?.active ?: numVars,
        0,
        emptyArray(),
        factors,
        settings = settings,
        semantics = semantics,
        skipFactorValidation = true,
    )
    return if (layout == null) problem else problem.copy(sourceLayout = layout)
}
