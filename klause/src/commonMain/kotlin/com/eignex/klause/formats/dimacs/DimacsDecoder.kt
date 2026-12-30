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
    if (document.triviallyUnsat) return DeferredSourceOutcome.Refuted(document.semantics)
    val numVars = document.numBoolVars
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
    if (document.triviallyUnsat) return DeferredSourceOutcome.Refuted(document.semantics)
    val numVars = document.numOriginalBoolVars
    val ids = BooleanSourceLayout.Builder(numVars)
    if (!ids.includeClauses(document.hardClauses, cancellation)) {
        return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    }
    val softAccumulator = WeightedClauseAccumulator(document.softClauses.size)
    var fixedCost = document.fixedCost
    for (soft in document.softClauses) {
        if (cancellation.stoppedAfter(soft.literals.size.toLong().coerceAtLeast(1L))) {
            return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
        if (soft.weight == 0L) continue
        if (soft.literals.isEmpty()) {
            if (fixedCost > Long.MAX_VALUE - soft.weight) {
                return DeferredSourceOutcome.Declined(
                    TerminationReason.RepresentationDeclined,
                    "DIMACS wcnf fixed objective cost exceeds the supported 64-bit range",
                )
            }
            fixedCost += soft.weight
            continue
        }
        val literals = Lit.distinctOrNull(soft.literals)
        if (literals != null) {
            ids.includeLiterals(literals)
            if (!softAccumulator.addNormalized(literals, soft.weight, cancellation)) {
                return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            }
        }
    }
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val coalesced = softAccumulator.build()
    val softLiterals = coalesced.softLiterals
    val layout = ids.build()
    val problem = clauseProblem(numVars, layout, document.hardClauses, settings, document.semantics, cancellation)
        ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    if (layout != null) {
        for (index in softLiterals.indices) {
            val clause = softLiterals[index]
            if (cancellation.stoppedAfter(clause.size.toLong())) {
                return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            }
            softLiterals[index] = layout.literals(clause)
        }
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
