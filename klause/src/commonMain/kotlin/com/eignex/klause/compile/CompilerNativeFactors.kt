package com.eignex.klause.compile

import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.intdomain.intDomainFromRuns
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.FactorConstraint
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntDomainSpec
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.LexExpr
import com.eignex.klause.model.NValueExpr
import com.eignex.klause.model.VariableCumulativeExpr
import com.eignex.util.collections.LongArrayList

// The box is storage for finite lanes. Only the side flags distinguish an absent bound from a declared
// signed-word endpoint when deriving auxiliary domains.
internal fun Lowering.declareIntDomain(spec: IntDomainSpec): Int {
    val runs = spec.values
    val domain = if (runs == null) {
        IntDomain(spec.lower ?: Long.MIN_VALUE, spec.upper ?: Long.MAX_VALUE)
    } else {
        intDomainFromRuns(
            LongArrayList(runs.size * 2).apply {
                for (run in runs) {
                    add(run[0])
                    add(run[1])
                }
            },
        )
    }
    val id = newIntVar(domain)
    if (spec.lower == null || spec.upper == null) markOpenInt(id, spec.lower == null, spec.upper == null)
    return id
}

internal fun Lowering.assertNValue(expr: NValueExpr) {
    val target = varIdOfLifted(expr.n)
    val xs = IntArray(expr.xs.size) { varIdOfLifted(expr.xs[it]) }
    factors += NValue(target, xs, expr.mode.toFactorMode(), exceptSet = expr.except.toLongArray())
}

internal fun Lowering.assertLex(expr: LexExpr) {
    val xs = IntArray(expr.xs.size) { varIdOfLifted(expr.xs[it]) }
    val ys = IntArray(expr.ys.size) { varIdOfLifted(expr.ys[it]) }
    factors += LexLess(xs, ys, expr.strict)
}

// `lex(x, y) ⟺ x(0) < y(0) ∨ (x(0) = y(0) ∧ lex(x(1..), y(1..)))`, lowered iteratively from the last
// index inward so long lists do not recurse through nested Boolean expressions.
internal fun Lowering.reifyLex(expr: LexExpr): Int {
    val last = expr.xs.lastIndex
    var result = reifyIntCompare(
        IntCompare(expr.xs[last], if (expr.strict) IntCmpOp.LT else IntCmpOp.LE, expr.ys[last]),
    )
    for (i in last - 1 downTo 0) {
        val left = lift(expr.xs[i])
        val right = lift(expr.ys[i])
        val less = reifyIntCompare(IntCompare(left, IntCmpOp.LT, right))
        val equal = reifyIntCompare(IntCompare(left, IntCmpOp.EQ, right))
        val trueLit = trueLitCache
        val falseLit = if (trueLit >= 0) Lit.negate(trueLit) else -1
        val tail = when {
            equal == falseLit || result == falseLit -> falseLit
            equal == trueLit -> result
            result == trueLit -> equal
            else -> tseitinAnd(listOf(equal, result))
        }
        result = when {
            less == trueLit || tail == trueLit -> trueLit
            less == falseLit -> tail
            tail == falseLit -> less
            else -> tseitinOr(listOf(less, tail))
        }
    }
    return result
}

// Literal arrays stay constant; any other array becomes columns, each with its upper bound as the constant
// the factor keeps beside it.
internal fun Lowering.assertVariableCumulative(expr: VariableCumulativeExpr) {
    val starts = IntArray(expr.starts.size) { varIdOfLifted(expr.starts[it]) }
    val (durations, durationVars) = constantsOrColumns(expr.durations)
    val (demands, demandVars) = constantsOrColumns(expr.demands)
    val capacity = expr.capacity
    val capacityVar = if (capacity is IntLit) -1 else varIdOfLifted(capacity)
    factors += Cumulative(
        starts = starts,
        durations = durations,
        resources = demands,
        capacity = if (capacity is IntLit) capacity.value.toLong() else intDomains[capacityVar].max,
        durationVars = durationVars,
        resourceVars = demandVars,
        capacityVar = capacityVar,
    )
}

private fun Lowering.constantsOrColumns(exprs: List<IntExpr>): Pair<LongArray, IntArray> {
    if (exprs.all { it is IntLit }) {
        return LongArray(exprs.size) { (exprs[it] as IntLit).value.toLong() } to IntArray(0)
    }
    val columns = IntArray(exprs.size) { varIdOfLifted(exprs[it]) }
    return LongArray(columns.size) { intDomains[columns[it]].max } to columns
}

internal fun Lowering.assertFactorConstraint(expr: FactorConstraint) {
    val local = factorCodecs.decodeFromJsonElement(expr.node)
    val bools = IntArray(expr.bools.size) {
        boolVarIdByName[expr.bools[it]] ?: error("Unknown Boolean variable '${expr.bools[it]}'")
    }
    val ints = IntArray(expr.ints.size) { intVarOf(expr.ints[it]) }
    val reals = IntArray(expr.reals.size) {
        realVarIdByName[expr.reals[it]] ?: error("Unknown float variable '${expr.reals[it]}'")
    }
    val variables = local.variables
    require(variables.boolVars.all { it in bools.indices }) { "factor: a Boolean id has no bound name" }
    require(variables.ints.all { it in ints.indices }) { "factor: an integer id has no bound name" }
    require(variables.reals.all { it in reals.indices }) { "factor: a real id has no bound name" }
    val mapping = if (local is SymmetryHandling) {
        // Permutation images need room for the compiled namespaces, including unbound columns.
        val boolMapping = IntArray(maxOf(bools.size, numBoolVars)) { bools.getOrElse(it) { -1 } }
        val intMapping = IntArray(maxOf(ints.size, numIntVars)) { ints.getOrElse(it) { -1 } }
        VarRemap(boolMapping, intMapping, reals)
    } else {
        VarRemap(bools, ints, reals)
    }
    factors += local.remap(mapping)
}
