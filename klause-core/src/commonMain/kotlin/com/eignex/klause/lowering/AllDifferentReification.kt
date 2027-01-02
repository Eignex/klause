package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit

// Each assignment to `vars` extends uniquely: when all terms differ, `q = n` and `p = 0`; otherwise `q` is
// the earliest position duplicating an earlier term and `p < q` is its unique match in the distinct prefix.
// Preserves `d ↔ all_different(vars)` and exact solution counts without a quadratic pairwise encoding.
@InternalKlauseApi
fun CnfLowering.reifyAllDifferentWitness(
    vars: IntArray,
    domainMin: Long,
    domainSize: Int,
    freshInt: (Long, Long) -> Int,
): Int {
    val n = vars.size
    require(n >= 2) { "reified all_different needs at least two terms" }
    val p = freshInt(0L, (n - 1).toLong())
    val q = freshInt(1L, n.toLong())
    val witness = freshInt(domainMin, domainMin + (domainSize - 1))
    val presents = IntArray(n)
    presents[0] = trueLit()
    for (i in 1 until n - 1) {
        val lit = Lit.make(newBool(), positive = true)
        factors.add(Linear.reified(lit, longArrayOf(1L), intArrayOf(q), LinearOp.GE, (i + 1).toLong()))
        presents[i] = lit
    }
    val dLit = Lit.make(newBool(), positive = true)
    factors.add(Linear.reified(dLit, longArrayOf(1L), intArrayOf(q), LinearOp.GE, n.toLong()))
    presents[n - 1] = dLit
    val pCells = LongArray(n) { vars[it].toLong() }
    val qCells = LongArray(n) { vars[(it + 1) % n].toLong() }
    factors.add(AllDifferent(vars, presents = presents))
    factors.add(Element(p, witness, pCells, arrIsVars = true, indexOffset = 0))
    factors.add(Element(q, witness, qCells, arrIsVars = true, indexOffset = 1))
    factors.add(Linear(intArrayOf(1, -1), intArrayOf(p, q), LinearOp.LE, -1))
    factors.add(Linear.implied(dLit, longArrayOf(1L), intArrayOf(p), LinearOp.LE, 0L))
    return dLit
}

// Below four terms, pairwise reification has a smaller search footprint.
@InternalKlauseApi
const val ALL_DIFFERENT_WITNESS_MIN_ARITY: Int = 4

// Callers retain the pairwise encoding for a value window wider than an Int.
@InternalKlauseApi
fun allDifferentWindowSize(min: Long, max: Long): Int? {
    if (min > max) return null
    if (min < 0L && max > Long.MAX_VALUE + min) return null
    val span = max - min
    if (span > Int.MAX_VALUE - 1L) return null
    return (span + 1L).toInt()
}
