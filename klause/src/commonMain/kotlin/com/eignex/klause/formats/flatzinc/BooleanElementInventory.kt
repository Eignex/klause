package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Lit
import com.eignex.util.io.CharReader
import com.eignex.util.io.CharSource

/** Structural Boolean element inventory, using the production declaration and element lowering paths. */
fun inspectBooleanElementEntries(source: CharSource): LongArray {
    val model = FlatZincParser(FlatZincLexer(CharReader(source))).parse()
    val lookups = model.constraints.filter { it.name == "array_var_bool_element" || it.name == "array_bool_element" }
    if (lookups.isEmpty()) return LongArray(6)
    val compiler = FlatZincCompiler(model)
    compiler.processDeclarations()
    var widest = 0
    var variableLookups = 0
    var occurrences = 0L
    val literals = HashSet<Int>()
    val entryChannels = HashSet<Int>()
    val resultChannels = HashSet<Int>()
    for (lookup in lookups) {
        val firstFactor = compiler.factors.size
        compiler.locateConstraint(lookup)
        compiler.emitArrayBoolElement(lookup, lookup.name == "array_var_bool_element")
        val element = compiler.factors.last() as Element
        resultChannels.add(element.result)
        if (!element.arrIsVars) continue
        variableLookups++
        widest = maxOf(widest, element.arr.size)
        occurrences += element.arr.size
        for (id in firstFactor until compiler.factors.lastIndex) {
            val factor = compiler.factors[id] as? ReifiedLinear ?: continue
            val column = factor.vars.single()
            if (column == element.result) continue
            entryChannels.add(column)
            literals.add(Lit.make(factor.auxBoolVar, factor.integerConstants!!.bound == 1L))
        }
    }
    return longArrayOf(
        widest.toLong(), variableLookups.toLong(), occurrences, literals.size.toLong(),
        entryChannels.size.toLong(), resultChannels.size.toLong(),
    )
}
