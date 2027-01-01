package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.util.arrays.emptyDoubleArray

// Each integer or real variable enters as a single column with its native [l, u] bounds, open sides left absent.
@InternalKlauseApi
class OpenRelaxation(
    val builder: LpBuilder,
    val col: IntArray,
    val realCol: HashMap<Int, Int>,
)

// Columns have zero cost: callers probe one column at a time through objective swaps on the built model.
@InternalKlauseApi
fun openRelaxation(
    bounds: Array<OpenIntBounds>,
    constraints: List<Linear>,
    realConstraints: List<Linear> = emptyList(),
    realLower: DoubleArray = emptyDoubleArray(),
    realUpper: DoubleArray = emptyDoubleArray(),
): OpenRelaxation {
    val n = bounds.size
    val builder = LpBuilder()
    val col = IntArray(n) { v ->
        val b = bounds[v]
        if (b.lo != null && b.hi != null) builder.addVar(b.lo, b.hi) else builder.addFreeVar(b.lo, b.hi)
    }
    for (f in constraints) {
        val rel = relationOfLinear(f) ?: continue
        val row = f.integerConstants ?: continue
        val cols = IntArray(f.vars.size) { col[f.vars[it]] }
        val vals = LongArray(f.vars.size) { row.coeff(it) }
        builder.addRow(cols, vals, rel, row.bound)
    }
    // A variable defined only through a real row (a floor definition, a to_real bridge) stays reachable.
    // A strict row enters non-strict, which is a sound relaxation.
    val realCol = HashMap<Int, Int>()
    for (f in realConstraints) {
        val rel = relationOfLinear(f) ?: continue
        val row = f.realConstants ?: continue
        val intVars = row.intCoefficients.sourceVariables(f.vars)
        val realVars = row.realCoefficients.sourceVariables(f.realVars)
        for (rv in realVars) {
            if (rv !in realCol) {
                val lo = realLower.getOrNull(rv)?.takeIf { it.isFinite() }
                val hi = realUpper.getOrNull(rv)?.takeIf { it.isFinite() }
                realCol[rv] = builder.addRealVar(lo, hi)
            }
        }
        val cols = IntArray(intVars.size + realVars.size)
        val vals = DoubleArray(cols.size)
        var w = 0
        for (k in intVars.indices) {
            cols[w] = col[intVars[k]]
            vals[w] = row.intCoefficients.sourceAt(k)
            w++
        }
        for (j in realVars.indices) {
            cols[w] = realCol.getValue(realVars[j])
            vals[w] = row.realCoefficients.sourceAt(j)
            w++
        }
        builder.addRealRow(cols, vals, rel, row.bound)
    }
    return OpenRelaxation(builder, col, realCol)
}

private fun relationOfLinear(f: Linear): Relation? = when (f.op) {
    LinearOp.LE -> Relation.LE
    LinearOp.GE -> Relation.GE
    LinearOp.EQ -> Relation.EQ
    else -> null
}
