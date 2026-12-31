package com.eignex.klause.ir.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.arrays.argsortBy

// Orders Boolean columns before integer columns before real columns, each by ascending id.
@InternalKlauseApi
fun termOrderKey(ref: Int): Long = when {
    Term.isBool(ref) -> Lit.variable(Term.lit(ref)).toLong()
    Term.isInt(ref) -> (1L shl 32) or Term.intVar(ref).toLong()
    else -> (2L shl 32) or Term.realVar(ref).toLong()
}

// A Boolean term over its positive literal; any other term is unchanged.
@InternalKlauseApi
fun positiveTerm(ref: Int): Int =
    if (Term.isBool(ref)) Term.ofLit(Lit.make(Lit.variable(Term.lit(ref)), true)) else ref

// Null when [refs] already follow the term order.
@InternalKlauseApi
fun termOrderOrNull(refs: IntArray): IntArray? {
    for (k in 1 until refs.size) {
        if (termOrderKey(refs[k - 1]) > termOrderKey(refs[k])) {
            return argsortBy(refs.size) { a, b -> termOrderKey(refs[a]).compareTo(termOrderKey(refs[b])) }
        }
    }
    return null
}

// Visits [refs] in term order, grouping the positions of equal references: [first] and [next] take a position,
// [finish] the reference. Each caller keeps its own typed running sum, so no coefficient is boxed.
@InternalKlauseApi
inline fun forEachEqualTermGroup(
    refs: IntArray,
    first: (Int) -> Unit,
    next: (Int) -> Unit,
    finish: (Int) -> Unit,
) {
    val order = termOrderOrNull(refs)
    var start = 0
    while (start < refs.size) {
        val leading = order?.get(start) ?: start
        val ref = refs[leading]
        first(leading)
        var end = start + 1
        while (end < refs.size) {
            val index = order?.get(end) ?: end
            if (refs[index] != ref) break
            next(index)
            end++
        }
        finish(ref)
        start = end
    }
}
