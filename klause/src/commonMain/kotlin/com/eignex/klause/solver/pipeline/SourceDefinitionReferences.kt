package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.util.ExecutionControl

internal class SourceDefinitionReferences(definedVars: IntArray, boolFolds: List<BoolFoldDefinition>) {
    val integers = definedVars.copyOf()
    val folds = boolFolds.toList()

    fun remapped(coordinates: VarRemap, cancellation: ExecutionControl): SourceDefinitionReferences? {
        if (cancellation()) return null
        val mappedIntegers = ArrayList<Int>()
        for (id in integers) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (id in 0 until coordinates.intCount) {
                coordinates.int(id).takeIf { it >= 0 }?.let(mappedIntegers::add)
            }
        }
        var mappedFolds: ArrayList<BoolFoldDefinition>? = null
        for ((index, fold) in folds.withIndex()) {
            cancellation.charge(1)
            if (cancellation()) return null
            val mapped = fold.remapped(coordinates, cancellation) { return null }
            if (mapped !== fold && mappedFolds == null) {
                mappedFolds = ArrayList(folds.subList(0, index))
            }
            if (mapped != null) mappedFolds?.add(mapped)
        }
        if (cancellation()) return null
        val intArray = mappedIntegers.toIntArray()
        if (mappedFolds == null && intArray.contentEquals(integers)) return this
        return SourceDefinitionReferences(intArray, mappedFolds ?: folds)
    }
}

internal inline fun BoolFoldDefinition.remapped(
    coordinates: VarRemap,
    cancellation: ExecutionControl,
    onStop: () -> Nothing,
): BoolFoldDefinition? {
    if (out !in 0 until coordinates.boolCount) return null
    val output = coordinates.bool(out)
    if (output < 0) return null
    var changed: IntArray? = null
    for (i in literalValues.indices) {
        cancellation.charge(1)
        if (cancellation()) onStop()
        val literal = literalValues[i]
        val variable = Lit.variable(literal)
        if (variable !in 0 until coordinates.boolCount) return null
        val mapped = coordinates.bool(variable)
        if (mapped < 0) return null
        if (mapped != variable) {
            val literals = changed ?: literalValues.copyOf().also { changed = it }
            literals[i] = Lit.make(mapped, Lit.isPositive(literal))
        }
    }
    return if (output == out && changed == null) this else
        BoolFoldDefinition.takeLiterals(output, changed ?: literalValues, isAnd)
}
