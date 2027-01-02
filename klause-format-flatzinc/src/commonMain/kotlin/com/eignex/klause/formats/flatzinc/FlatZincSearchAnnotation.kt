package com.eignex.klause.formats.flatzinc

import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.ValueSelection
import com.eignex.klause.ir.VariableSelection
import com.eignex.util.collections.IntArrayList

internal fun FlatZincCompiler.compileSearchAnnotation(): SearchHints? {
    val blocks = model.solve.annotations.filter(::isSearchAnnotation).flatMap(::searchBlocksOf)
    val tiers = blocks.mapNotNull { compileSearchBlock(it) }
    if (tiers.isEmpty()) return null

    val firstBlockVarName = blocks.firstNotNullOfOrNull { (it.args.getOrNull(1) as? FznExpr.Ident)?.name }
    val firstBlockValName = blocks.firstNotNullOfOrNull { (it.args.getOrNull(2) as? FznExpr.Ident)?.name }
    val fallbackVar = firstBlockVarName?.let(::mapVariableStrategy) ?: VariableSelection.SmallestDomain
    val fallbackVal = firstBlockValName?.let(::mapValueStrategy) ?: ValueSelection.Minimum
    val isOptimize = when (model.solve) {
        is FznSolve.Minimize, is FznSolve.Maximize -> true
        else -> false
    }
    return SearchHints(
        tiers = tiers,
        fallbackVarSelector = fallbackVar,
        fallbackValueSelector = fallbackVal,
        solutionGuided = isOptimize,
    )
}

internal fun isSearchAnnotation(a: FznAnnotation): Boolean =
    a.name == "int_search" || a.name == "bool_search" || a.name == "set_search" || a.name == "seq_search"

internal fun FlatZincCompiler.searchBlocksOf(a: FznAnnotation): List<FznAnnotation> = when (a.name) {
    "int_search", "bool_search", "set_search" -> listOf(a)

    "seq_search" -> {
        val list = (a.args.firstOrNull() as? FznExpr.ArrayLit)?.elements.orEmpty()
        list.filterIsInstance<FznExpr.AnnCall>()
            .flatMap { searchBlocksOf(FznAnnotation(it.name, it.args)) }
    }

    else -> emptyList()
}

private fun FlatZincCompiler.compileSearchBlock(a: FznAnnotation): SearchGroup? {
    if (a.args.size < 3) return null
    val bools = IntArrayList()
    val ints = IntArrayList()
    collectSearchVars(a.args[0], bools, ints)
    if (bools.isEmpty() && ints.isEmpty()) return null
    val varName = (a.args[1] as? FznExpr.Ident)?.name
    val valName = (a.args[2] as? FznExpr.Ident)?.name
    return SearchGroup(
        boolVars = bools.toIntArray(),
        intVars = ints.toIntArray(),
        varSelector = varName?.let(::mapVariableStrategy) ?: VariableSelection.InputOrder,
        valueSelector = valName?.let(::mapValueStrategy) ?: ValueSelection.Minimum,
    )
}

private fun FlatZincCompiler.collectSearchVars(e: FznExpr, bools: IntArrayList, ints: IntArrayList) {
    fun collectArray(name: String, index: Int? = null) {
        val array = arrays[name] as? FlatZincArray.Vars ?: return
        val target = when (array.elementKind) {
            FlatZincArray.Vars.ElementKind.Bool -> bools
            FlatZincArray.Vars.ElementKind.Int -> ints
            FlatZincArray.Vars.ElementKind.Float -> return
        }
        if (index == null) {
            for (id in array.varIds) target.add(id)
        } else if (index in array.varIds.indices) {
            target.add(array.varIds[index])
        }
    }

    when (e) {
        is FznExpr.Ident -> {
            val name = e.name
            boolVars[name]?.let {
                bools.add(it)
                return
            }
            intVars[name]?.let {
                ints.add(it)
                return
            }
            if (name in floatVars) return
            val set = setVarsByName[name]
            if (set == null) collectArray(name) else for (id in set.indicatorBoolIds) bools.add(id)
        }
        is FznExpr.ArrayLit -> for (el in e.elements) collectSearchVars(el, bools, ints)
        is FznExpr.ArrayAccess -> collectArray(e.name, e.index - 1)
        else -> Unit
    }
}

internal fun mapValueStrategy(name: String): ValueSelection? = when (name) {
    "indomain_min", "indomain" -> ValueSelection.Minimum
    "indomain_max" -> ValueSelection.Maximum
    "indomain_middle" -> ValueSelection.Middle
    "indomain_median" -> ValueSelection.Median
    "indomain_split" -> ValueSelection.Split
    "indomain_random" -> ValueSelection.Random
    else -> null
}

private fun mapVariableStrategy(name: String): VariableSelection? = when (name) {
    "input_order" -> VariableSelection.InputOrder
    "first_fail" -> VariableSelection.SmallestDomain
    "most_constrained" -> VariableSelection.MostConstrained
    "dom_w_deg" -> VariableSelection.DomWdeg
    "occurrence" -> VariableSelection.Occurrence
    "anti_first_fail" -> VariableSelection.LargestDomain
    "smallest" -> VariableSelection.SmallestLowerBound
    "largest" -> VariableSelection.LargestUpperBound
    "max_regret" -> VariableSelection.MaxRegret
    "random_order" -> VariableSelection.RandomOrder
    else -> null
}
