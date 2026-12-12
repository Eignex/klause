package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.exactCost
import com.eignex.klause.lp.engine.forEachCheckedIntegralLpOptimum
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull

internal class ComponentOptimumFixing(val variable: Int, val value: Long)

internal fun integralPresolveOptima(
    problem: BakedProblem,
    objective: LinearObjective,
    token: ExecutionControl,
): List<ComponentOptimumFixing> {
    val available = token.admission?.quotaAvailable ?: return emptyList()
    if (problem.semantics.relaxesFeasibility || problem.numRealVars != 0 || problem.intBounds.hasOpenSides ||
        problem.factorProjections?.builtInRelaxation == false ||
        available / 8L < problem.numIntVars + problem.numFactors.toLong() || token()
    ) return emptyList()
    val relaxer = CpToLpRelaxation(problem, objective, deferred = true, projections = problem.factorProjections,
        reuseSourceTemplates = false)
    var built: LpRelaxation? = null
    try {
        relaxer.prepareBuild(RootDomains(problem), token, onWork = { token.charge(it * LpNodeOverhead.BUILD) },
            stopAfterCharge = true) { built = it }.forEach { }
    } catch (_: LpAssemblyCancelled) {
        return emptyList()
    } catch (_: CheckedLongOverflowException) {
        return emptyList()
    }
    val relaxation = built ?: return emptyList()
    val check = ComponentOptimumScope(problem, relaxation, objective, token)
    val fixed = ArrayList<ComponentOptimumFixing>()
    forEachCheckedIntegralLpOptimum(relaxation.model, token) { columns, values ->
        check.fixings(columns, values)?.let(fixed::addAll)
    }
    return if (token()) emptyList() else fixed
}

private class ComponentOptimumScope(
    private val problem: BakedProblem,
    private val relaxation: LpRelaxation,
    private val objective: LinearObjective,
    private val token: ExecutionControl,
) {
    fun fixings(columns: IntArray, values: LongArray): List<ComponentOptimumFixing>? {
        token.charge(6L * columns.size)
        if (token() || columns.size != values.size) return null
        val assigned = HashMap<Int, Long>(columns.size)
        val fixings = ArrayList<ComponentOptimumFixing>()
        for (index in columns.indices) {
            val column = columns[index]
            val variable = relaxation.colVarId[column]
            if (relaxation.colIsBool[column] || variable !in 0 until problem.numIntVars ||
                column != relaxation.intColOf[variable]
            ) return null
            val cost = objective.intCoefficientValues.getOrElse(variable) { 0L }
            if (relaxation.model.exactCost(column) != BigFraction.ofLong(cost)) return null
            val value = values[index]
            val domain = problem.rootIntDomain(variable)
            if (value !in domain || assigned.put(variable, value) != null) return null
            if (domain.min != domain.max) fixings.add(ComponentOptimumFixing(variable, value))
        }
        fun value(variable: Int): Long? = assigned[variable]
            ?: problem.rootIntDomain(variable).let { domain -> domain.min.takeIf { it == domain.max } }
        for (factor in problem.factors) {
            val variables = factor.intVars
            token.charge(2L * variables.size + 1L)
            if (token()) return null
            if (variables.none { it in assigned }) continue
            // An unprojected reader may still join the block to the finite search.
            if (factor !is Linear && factor !is ExactLinear && factor !is ExactLinearInterval) return null
            if (factor.boolVars.isNotEmpty() || factor.variables.reals.isNotEmpty() ||
                variables.any { value(it) == null }
            ) return null
            val rows = (factor.linearForm as? LinearForm.Conjunction)?.rows ?: return null
            if (rows.any { !accepts(it, ::value) }) return null
        }
        return fixings.takeUnless { token() }
    }

    private fun accepts(row: LinearRow, value: (Int) -> Long?): Boolean {
        token.charge(4L * row.size + 1L)
        if (token() || !row.isLongUnconditional || !row.isIntegerOnly) return false
        var activity = 0L
        for (index in 0 until row.size) {
            val coordinate = value(Term.intVar(row.ref(index))) ?: return false
            val term = mulExactOrNull(row.coeff(index), coordinate) ?: return false
            activity = addExactOrNull(activity, term) ?: return false
        }
        return when (row.relation) {
            LinearOp.LE -> activity <= row.bound
            LinearOp.GE -> activity >= row.bound
            LinearOp.EQ -> activity == row.bound
            LinearOp.NE -> activity != row.bound
        }
    }
}
