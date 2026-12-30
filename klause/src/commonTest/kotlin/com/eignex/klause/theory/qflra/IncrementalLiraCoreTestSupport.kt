package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.exactForm
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.realProblem
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertTrue

// Runs [body] on a system over [problem] once its columns are installed in an LP of at most [maxRows] rows.
internal inline fun withInstalledSystem(
    problem: Problem = source(),
    maxRows: Int = Int.MAX_VALUE,
    body: (LpPropagator, IncrementalLiraCore) -> Unit,
) {
    LpPropagator(object : LpSearchPolicy {}, effort = { LpEffortProfile(maxRows = maxRows) }).use { lp ->
        val system = installedSystem(problem, lp)
        body(lp, system)
    }
}

internal fun installedSystem(problem: Problem, lp: LpPropagator, strictMargin: Boolean = false): IncrementalLiraCore {
    val system = IncrementalLiraCore(
        lp = lp,
        modelKey = problem,
        marginPosition = if (strictMargin) MarginPosition.Trailing else MarginPosition.None,
    )
    system.registerStaticProblemColumns(problem)
    val terms = LinkedHashSet<ExactOrderedTerms>()
    for (row in problem.factors.flatMap { it.linearRows }) {
        if (row.activator != LinearRow.ALWAYS) continue
        system.preInternRow(row.exactForm(problem.numRealVars), strictSides = emptyList(), terms)
    }
    assertTrue(system.install(terms.toList()))
    return system
}

internal fun initializedSession(lp: LpPropagator) = SearchSession(listOf(lp)).also { it.initialize() }

internal fun source(): Problem = realProblem(
    numBoolVars = 4,
    intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
    realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
    realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY },
)

internal fun row(coefficients: List<Int>, rhs: Int): ExactRationalInequality = ExactRationalInequality(
    coefficients.indices.toList().toIntArray(),
    coefficients.map { BigFraction.ofLong(it.toLong()) },
    BigFraction.ofLong(rhs.toLong()),
)

internal fun premise(variable: Int): SearchAtomPremise =
    SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(variable, true)))

internal val axiom = SearchAtomPremise.All(emptyList())
