@file:Suppress("MatchingDeclarationName")

package com.eignex.klause.formats.dimacs

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.lowering.WeightedUnitCosts
import com.eignex.klause.lowering.appendClauseViolationDefinition
import com.eignex.klause.lowering.postContradiction

/** A WCNF document lowered to hard clauses and a weighted soft-clause objective. */
data class WcnfProblem(
    /** Compiled solver problem. */
    val problem: Problem,
    /** Soft-clause objective. */
    val objective: LinearObjectiveSpec,
    /** Number of original, non-relaxation variables. */
    val numOriginalBoolVars: Int,
    /** Exact soft-clause violation definitions over original literals. */
    val boolFolds: List<BoolFoldDefinition> = emptyList(),
) : SourceSemanticsOwner {
    /** Effective interpretation captured by the lowered source. */
    override val semantics: EffectiveSourceSemantics get() = problem.semantics

    /** Construct a problem without soft-clause fold metadata. */
    constructor(problem: Problem, objective: LinearObjectiveSpec, numOriginalBoolVars: Int) :
        this(problem, objective, numOriginalBoolVars, emptyList())

    /** Copy the core fields while retaining [boolFolds]. */
    fun copy(
        problem: Problem = this.problem,
        objective: LinearObjectiveSpec = this.objective,
        numOriginalBoolVars: Int = this.numOriginalBoolVars,
    ): WcnfProblem = WcnfProblem(problem, objective, numOriginalBoolVars, boolFolds)
}

/** Lower this parsed CNF document to a solver problem. */
fun CnfDocument.toProblem(
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): Problem {
    val semantics = dimacsSemantics.resolve(semanticOverrides)
    val totalVars = numBoolVars + if (triviallyUnsat) 1 else 0
    val factors = ArrayList<Factor>(clauses.size + if (triviallyUnsat) 2 else 0)
    clauses.mapTo(factors, ::Clause)
    if (triviallyUnsat) factors.postContradiction(numBoolVars)
    return Problem(totalVars, 0, emptyArray(), factors.toTypedArray(), settings = settings, semantics = semantics)
}

/** Lower this parsed WCNF document to hard clauses and a weighted soft-clause objective. */
fun WcnfDocument.toProblem(
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): WcnfProblem {
    val semantics = wcnfSemantics.resolve(semanticOverrides)
    val units = WeightedUnitCosts(numOriginalBoolVars, fixedCost)
    val direct = BooleanArray(softClauses.size)
    val unitWeight = softClauses.firstOrNull()?.weight
    if (softClauses.all { it.weight == unitWeight }) {
        for ((index, soft) in softClauses.withIndex()) {
            direct[index] = soft.literals.size == 1 && units.fold(soft.literals[0], soft.weight)
        }
    }
    val relaxedClauses = direct.count { !it }
    val totalVars = numOriginalBoolVars + relaxedClauses + if (triviallyUnsat) 1 else 0
    val factors = ArrayList<Factor>(hardClauses.size + relaxedClauses + if (triviallyUnsat) 2 else 0)
    hardClauses.mapTo(factors, ::Clause)
    units.reserveColumns(totalVars)
    val boolFolds = ArrayList<BoolFoldDefinition>(relaxedClauses)
    var relax = numOriginalBoolVars
    for ((index, soft) in softClauses.withIndex()) {
        if (direct[index]) continue
        boolFolds.add(appendClauseViolationDefinition(soft.literals, relax) { factors.add(it) })
        units.priceGuard(relax++, soft.weight)
    }
    if (triviallyUnsat) factors.postContradiction(numOriginalBoolVars + relaxedClauses)
    return WcnfProblem(
        Problem(totalVars, 0, emptyArray(), factors.toTypedArray(), settings = settings, semantics = semantics),
        units.objective(),
        numOriginalBoolVars,
        boolFolds,
    )
}
