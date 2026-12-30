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

internal fun lowerCnfDocument(
    document: CnfDocument,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
): DeferredSourceOutcome {
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val numVars = document.numBoolVars
    require(numVars in 0..Lit.MAX_BOOL_VARS) { "Boolean variable count out of range: $numVars" }
    if (document.triviallyUnsat) {
        return if (validateClauses(document.clauses, numVars, "clause", cancellation)) {
            DeferredSourceOutcome.Refuted(document.semantics)
        } else {
            DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
    }
    val ids = BooleanSourceLayout.Builder(numVars)
    if (!ids.includeClauses(document.clauses, cancellation)) {
        return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    }
    val problem = clauseProblem(numVars, ids.build(), document.clauses, settings, document.semantics, cancellation)
        ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    return DeferredSourceOutcome.Ready(SourceAttachment(problem))
}

internal fun lowerWcnfDocument(
    document: WcnfDocument,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
): DeferredSourceOutcome {
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val numVars = document.numOriginalBoolVars
    require(numVars in 0..Lit.MAX_BOOL_VARS) { "Boolean variable count out of range: $numVars" }
    require(document.fixedCost >= 0L) { "WCNF fixed cost must be non-negative: ${document.fixedCost}" }
    if (document.triviallyUnsat) {
        return if (
            validateClauses(document.hardClauses, numVars, "hard clause", cancellation) &&
            validateSoftClauses(document.softClauses, numVars, cancellation)
        ) {
            DeferredSourceOutcome.Refuted(document.semantics)
        } else {
            DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
    }
    val ids = BooleanSourceLayout.Builder(numVars)
    if (!ids.includeClauses(document.hardClauses, cancellation)) {
        return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    }
    val softAccumulator = WeightedClauseAccumulator(document.softClauses.size)
    val fixedCost = when (val collected = collectSoftClauses(document, numVars, ids, softAccumulator, cancellation)) {
        is SoftCollection.Collected -> collected.fixedCost
        is SoftCollection.Declined -> return collected.outcome
    }
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val coalesced = softAccumulator.build()
    val softLiterals = coalesced.softLiterals
    val layout = ids.build()
    val problem = clauseProblem(numVars, layout, document.hardClauses, settings, document.semantics, cancellation)
        ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    if (layout != null && !remapSoftLiterals(softLiterals, layout, cancellation)) {
        return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    }
    val weighted = WeightedClauseSource(
        problem,
        document.numOriginalBoolVars,
        softLiterals,
        coalesced.softWeights,
        fixedCost,
        coalesced = true,
    )
    return DeferredSourceOutcome.Ready(
        SourceAttachment(weighted),
        exactObjectiveValue = weighted::evaluateCost,
    )
}

private sealed interface SoftCollection {
    class Collected(val fixedCost: Long) : SoftCollection
    class Declined(val outcome: DeferredSourceOutcome.Declined) : SoftCollection
}

private fun collectSoftClauses(
    document: WcnfDocument,
    numVars: Int,
    ids: BooleanSourceLayout.Builder,
    softAccumulator: WeightedClauseAccumulator,
    cancellation: ExecutionControl,
): SoftCollection {
    var fixedCost = document.fixedCost
    for (index in document.softClauses.indices) {
        val soft = document.softClauses[index]
        if (cancellation.stoppedAfter(soft.literals.size.toLong().coerceAtLeast(1L))) {
            return SoftCollection.Declined(DeferredSourceOutcome.Declined(TerminationReason.Cancelled))
        }
        validateSoftClause(soft, numVars, index)
        if (soft.weight == 0L) continue
        if (soft.literals.isEmpty()) {
            if (fixedCost > Long.MAX_VALUE - soft.weight) {
                return SoftCollection.Declined(
                    DeferredSourceOutcome.Declined(
                        TerminationReason.RepresentationDeclined,
                        "DIMACS wcnf fixed objective cost exceeds the supported 64-bit range",
                    ),
                )
            }
            fixedCost += soft.weight
            continue
        }
        val literals = Lit.distinctOrNull(soft.literals)
        if (literals != null) {
            ids.includeLiterals(literals)
            if (!softAccumulator.addNormalized(literals, soft.weight, cancellation)) {
                return SoftCollection.Declined(DeferredSourceOutcome.Declined(TerminationReason.Cancelled))
            }
        }
    }
    return SoftCollection.Collected(fixedCost)
}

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

private fun validateClauses(
    clauses: List<IntArray>,
    numVars: Int,
    role: String,
    cancellation: ExecutionControl,
): Boolean {
    for (index in clauses.indices) {
        val clause = clauses[index]
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) return false
        validateClauseLiterals(clause, numVars, role, index)
    }
    return true
}

private fun validateSoftClauses(
    clauses: List<WeightedCnfClause>,
    numVars: Int,
    cancellation: ExecutionControl,
): Boolean {
    for (index in clauses.indices) {
        val soft = clauses[index]
        if (cancellation.stoppedAfter(soft.literals.size.toLong().coerceAtLeast(1L))) return false
        validateSoftClause(soft, numVars, index)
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

private fun BooleanSourceLayout.Builder.includeClauses(
    clauses: List<IntArray>,
    cancellation: ExecutionControl,
): Boolean {
    for (clause in clauses) {
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) return false
        includeLiterals(clause)
    }
    return true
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
