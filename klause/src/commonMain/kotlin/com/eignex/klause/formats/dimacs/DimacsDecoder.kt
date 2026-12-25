@file:Suppress("MatchingDeclarationName")

package com.eignex.klause.formats.dimacs

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.LongArrayList

internal fun lowerCnfDocument(
    document: CnfDocument,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
): DeferredSourceOutcome {
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    if (document.triviallyUnsat) return DeferredSourceOutcome.Refuted(document.semantics)
    val factors = ArrayList<Factor>(document.clauses.size)
    for (clause in document.clauses) {
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) {
            return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
        factors.add(Clause(clause))
    }
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val problem = Problem(
        document.numBoolVars,
        0,
        emptyArray(),
        factors.toTypedArray(),
        settings = settings,
        semantics = document.semantics,
    )
    return DeferredSourceOutcome.Ready(SourceAttachment(problem))
}

internal fun lowerWcnfDocument(
    document: WcnfDocument,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
): DeferredSourceOutcome {
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    if (document.triviallyUnsat) return DeferredSourceOutcome.Refuted(document.semantics)
    val hardFactors = ArrayList<Factor>(document.hardClauses.size)
    for (clause in document.hardClauses) {
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) {
            return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
        hardFactors.add(Clause(clause))
    }
    val softLiterals = ArrayList<IntArray>(document.softClauses.size)
    val softWeights = LongArrayList(document.softClauses.size)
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
        val normalized = normalizedSoftClause(soft.literals.copyOf())
        if (normalized != null) {
            softLiterals.add(normalized)
            softWeights.add(soft.weight)
        }
    }
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val problem = Problem(
        document.numOriginalBoolVars,
        0,
        emptyArray(),
        hardFactors.toTypedArray(),
        settings = settings,
        semantics = document.semantics,
    )
    val weighted = WeightedClauseSource(
        problem,
        document.numOriginalBoolVars,
        softLiterals.toTypedArray(),
        softWeights.toLongArray(),
        fixedCost,
    )
    return DeferredSourceOutcome.Ready(
        SourceAttachment(weighted),
        exactObjectiveValue = weighted::evaluateCost,
    )
}

private fun normalizedSoftClause(literals: IntArray): IntArray? {
    if (literals.size == 1) return literals
    literals.sort()
    var size = 1
    for (i in 1 until literals.size) {
        val literal = literals[i]
        val previous = literals[size - 1]
        if (literal == previous) continue
        if (literal == Lit.negate(previous)) return null
        literals[size++] = literal
    }
    return if (size == literals.size) literals else literals.copyOf(size)
}
