package com.eignex.klause.factor

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.collections.IntDisjointSet

// Joins items, factors or rows numbered like them, that read a common variable. A variable remembers the first
// item that read it.
@InternalKlauseApi
class FactorComponents(items: Int, booleans: Int, integers: Int, reals: Int) {
    private val sets = IntDisjointSet(items)
    private val boolOwner = IntArray(booleans) { -1 }
    private val intOwner = IntArray(integers) { -1 }
    private val realOwner = IntArray(reals) { -1 }

    var size: Int = items
        private set

    var readVariables: Int = 0
        private set

    fun link(factor: Factor, item: Int) = factor.forEachVariable(
        onBool = { link(boolOwner, it, item) },
        onInt = { link(intOwner, it, item) },
        onReal = { link(realOwner, it, item) },
    )

    fun linkBool(variable: Int, item: Int) = link(boolOwner, variable, item)

    fun linkInt(variable: Int, item: Int) = link(intOwner, variable, item)

    private fun link(owners: IntArray, variable: Int, item: Int) {
        val previous = owners[variable]
        if (previous < 0) {
            owners[variable] = item
            readVariables++
            return
        }
        val root = sets.find(item)
        val other = sets.find(previous)
        if (root != other) {
            sets.union(root, other)
            size--
        }
    }

    // The representative item of the component that holds `item`.
    fun componentOf(item: Int): Int = sets.find(item)

    // The representative item of the component that reads the variable of `term`, or -1 when no item reads it.
    fun readerOf(term: Int): Int {
        val owner = when {
            Term.isBool(term) -> boolOwner[Lit.variable(Term.lit(term))]
            Term.isInt(term) -> intOwner[Term.intVar(term)]
            else -> realOwner[Term.realVar(term)]
        }
        return if (owner < 0) -1 else sets.find(owner)
    }

    fun groups(): List<IntArray> = sets.groups()
}
