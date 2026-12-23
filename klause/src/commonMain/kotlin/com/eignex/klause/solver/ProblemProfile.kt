package com.eignex.klause.solver

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile

/** The profile of [problem], [optimizing] when the solve has an objective. */
fun problemProfileOf(problem: Problem, optimizing: Boolean): ProblemProfile =
    ProblemProfile(problemClassOf(problem), optimizing, isWide(problem), hasScheduling(problem))

/** The class of [problem]. */
fun problemClassOf(problem: Problem): ProblemClass = when {
    !problem.hasFiniteIntegerRanges() -> ProblemClass.Open
    problem.numRealVars > 0 && problem.numIntVars == 0 && problem.numBoolVars == 0 -> ProblemClass.Continuous
    problem.numRealVars > 0 -> ProblemClass.MixedInteger
    problem.numIntVars > 0 -> ProblemClass.FiniteCp
    problem.isClausal() -> ProblemClass.Sat
    else -> ProblemClass.PseudoBoolean
}

private fun isWide(problem: Problem): Boolean {
    val bounds = problem.intBounds
    for (v in 0 until problem.numIntVars) {
        if (!bounds.hasLower(v) || !bounds.hasUpper(v)) return true
        if (bounds.lower(v) < Int.MIN_VALUE || bounds.upper(v) > Int.MAX_VALUE) return true
    }
    return problem.factors.any {
        (it is Linear && it.hasWideStorage) ||
            (it is PseudoBoolean && it.constants is WideConstants) ||
            (it is ReifiedPseudoBoolean && it.constants is WideConstants)
    }
}

private fun hasScheduling(problem: Problem): Boolean = problem.factors.any { it is Cumulative || it is Diffn }

/** Whether every integer column states both of its sides. */
fun Problem.hasFiniteIntegerRanges(): Boolean =
    (0 until numIntVars).all { intBounds.hasLower(it) && intBounds.hasUpper(it) }

/** Whether [this] is Boolean columns under clauses alone, at least one of each: the native-SAT lane's model. */
fun Problem.isClausal(): Boolean =
    numIntVars == 0 && numRealVars == 0 && numBoolVars > 0 && factors.isNotEmpty() && factors.all { it is Clause }
