package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation

// One column per variable with its native [l, u] bounds, shared by open-range relaxation and Farkas refutation.
internal class OpenColumns(val builder: LpBuilder, val col: IntArray)

internal fun builderOf(): LpBuilder = LpBuilder()

internal fun openColumns(builder: LpBuilder, bounds: Array<OpenIntBounds>): OpenColumns {
    val col = IntArray(bounds.size) { v ->
        val b = bounds[v]
        if (b.lo != null && b.hi != null) builder.addVar(b.lo, b.hi) else builder.addFreeVar(b.lo, b.hi)
    }
    return OpenColumns(builder, col)
}

internal fun relationOfLinear(f: Linear): Relation? = when (f.op) {
    LinearOp.LE -> Relation.LE
    LinearOp.GE -> Relation.GE
    LinearOp.EQ -> Relation.EQ
    else -> null
}
