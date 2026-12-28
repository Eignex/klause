@file:Suppress("MatchingDeclarationName")

package com.eignex.klause.formats.dimacs

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.EffectiveSourceSemantics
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
    val numVars = document.numBoolVars
    val factors = clauseFactors(document.clauses, numVars, cancellation)
        ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val problem = clauseProblem(numVars, factors, settings, document.semantics)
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
    val hardFactors = clauseFactors(document.hardClauses, numVars, cancellation)
        ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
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
    val problem = clauseProblem(numVars, hardFactors, settings, document.semantics)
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

private fun clauseFactors(clauses: List<IntArray>, numVars: Int, cancellation: ExecutionControl): Array<Factor>? =
    Array<Factor>(clauses.size) { index ->
        val clause = clauses[index]
        if (cancellation.stoppedAfter(clause.size.toLong().coerceAtLeast(1L))) return null
        validateClauseLiterals(clause, numVars, index)
        Clause(clause)
    }

private fun clauseProblem(
    numVars: Int,
    factors: Array<Factor>,
    settings: ProblemSettings,
    semantics: EffectiveSourceSemantics,
): Problem = Problem(
    numVars,
    0,
    emptyArray(),
    factors,
    settings = settings,
    semantics = semantics,
    skipFactorValidation = true,
)

private fun validateClauseLiterals(literals: IntArray, numBoolVars: Int, factorId: Int) {
    for (lit in literals) {
        val variable = Lit.variable(lit)
        require(variable in 0 until numBoolVars) {
            "factor $factorId references Boolean variable $variable outside [0, $numBoolVars)"
        }
    }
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
