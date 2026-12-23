package com.eignex.klause.formats.flatzinc

import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.ValueSelection
import com.eignex.klause.ir.VariableSelection
import com.eignex.util.collections.IntArrayList

internal fun FlatZincCompiler.compileSearchAnnotation(context: FlatZincProgram? = null): SearchHints? {
    val blocks = model.solve.annotations.filter(::isSearchAnnotation).flatMap(::searchBlocksOf)
    val tiers = blocks.mapNotNull { compileSearchBlock(it, context) }
    if (tiers.isEmpty()) return null

    val firstBlockVarName = blocks.firstNotNullOfOrNull { (it.args.getOrNull(1) as? FznExpr.Ident)?.name }
    val firstBlockValName = blocks.firstNotNullOfOrNull { (it.args.getOrNull(2) as? FznExpr.Ident)?.name }
    val fallbackVar = firstBlockVarName?.let(::mapFallbackVariableStrategy) ?: VariableSelection.SmallestDomain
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

private fun FlatZincCompiler.compileSearchBlock(a: FznAnnotation, context: FlatZincProgram?): SearchGroup? {
    if (a.args.size < 3) return null
    val bools = IntArrayList()
    val ints = IntArrayList()
    collectSearchVars(a.args[0], bools, ints, context)
    if (bools.isEmpty() && ints.isEmpty()) return null
    val varName = (a.args[1] as? FznExpr.Ident)?.name
    val valName = (a.args[2] as? FznExpr.Ident)?.name
    return SearchGroup(
        boolVars = bools.toIntArray(),
        intVars = ints.toIntArray(),
        varSelector = varName?.let(::mapTierVariableStrategy) ?: VariableSelection.InputOrder,
        valueSelector = valName?.let(::mapValueStrategy) ?: ValueSelection.Minimum,
    )
}

private fun FlatZincCompiler.collectSearchVars(
    e: FznExpr,
    bools: IntArrayList,
    ints: IntArrayList,
    context: FlatZincProgram?,
) {
    val boolNames = context?.boolVarsByName ?: boolVars
    val intNames = context?.intVarsByName ?: intVars
    val floatNames = context?.floatVarsByName ?: floatVars
    val setNames = context?.setVarsByName ?: setVarsByName
    val arrayNames = context?.arraysByName ?: arrays
    when (e) {
        is FznExpr.Ident -> {
            val name = e.name
            boolNames[name]?.let {
                bools.add(it)
                return
            }
            intNames[name]?.let {
                ints.add(it)
                return
            }
            floatNames[name]?.let {
                return
            }
            setNames[name]?.let { layout ->
                for (b in layout.indicatorBoolIds) bools.add(b)
                return
            }
            when (val arr = arrayNames[name]) {
                is FlatZincArray.Vars -> {
                    when (arr.elementKind) {
                        FlatZincArray.Vars.ElementKind.Bool -> for (v in arr.varIds) bools.add(v)

                        FlatZincArray.Vars.ElementKind.Int -> for (v in arr.varIds) ints.add(v)
                        FlatZincArray.Vars.ElementKind.Float -> Unit
                    }
                }

                else -> {}
            }
        }

        is FznExpr.ArrayLit -> for (el in e.elements) collectSearchVars(el, bools, ints, context)

        is FznExpr.ArrayAccess -> {
            val arr = arrayNames[e.name] as? FlatZincArray.Vars ?: return
            val idx = e.index - 1
            if (idx !in arr.varIds.indices) return
            when (arr.elementKind) {
                FlatZincArray.Vars.ElementKind.Bool -> bools.add(arr.varIds[idx])

                FlatZincArray.Vars.ElementKind.Int -> ints.add(arr.varIds[idx])
                FlatZincArray.Vars.ElementKind.Float -> Unit
            }
        }

        else -> {}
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

private fun mapTierVariableStrategy(name: String): VariableSelection? = when (name) {
    "input_order" -> VariableSelection.InputOrder
    "first_fail", "most_constrained", "dom_w_deg", "occurrence" -> VariableSelection.SmallestDomain
    "anti_first_fail" -> VariableSelection.LargestDomain
    "smallest" -> VariableSelection.SmallestLowerBound
    "largest" -> VariableSelection.LargestUpperBound
    "max_regret" -> VariableSelection.MaxRegret
    "random_order" -> VariableSelection.RandomOrder
    else -> null
}

private fun mapFallbackVariableStrategy(name: String): VariableSelection? = when (name) {
    "input_order" -> VariableSelection.InputOrder
    "first_fail", "most_constrained" -> VariableSelection.SmallestDomain
    "dom_w_deg" -> VariableSelection.DomWdeg
    "anti_first_fail", "occurrence" -> VariableSelection.LargestDomain
    "smallest" -> VariableSelection.SmallestLowerBound
    "largest" -> VariableSelection.LargestUpperBound
    "max_regret" -> VariableSelection.MaxRegret
    "random_order" -> VariableSelection.RandomOrder
    else -> null
}
