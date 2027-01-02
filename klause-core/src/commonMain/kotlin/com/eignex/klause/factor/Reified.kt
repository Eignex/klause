package com.eignex.klause.factor

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.global.Sort
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.scheduling.BoxPacking
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

/**
 * Generic reification wrapper: `auxBoolVar ↔ body`, where [body] is any discrete [Factor] with an
 * exact built-in assignment check.
 *
 * Retains [body] compactly without expanding it during compilation or parsing. Budgeted presolve may
 * replace `auxBoolVar = true` with [body] or decompose supported body factors (`NValue`, `Cumulative`)
 * under the caller's budget; otherwise native propagation and local search enforce the equivalence directly.
 */
class Reified(
    /** The reifying Boolean variable id, true iff [body] holds. */
    override val auxBoolVar: Int,
    /** The reified discrete constraint. */
    val body: Factor,
) : ReifiedFactor {

    init {
        require(auxBoolVar >= 0) { "reified: auxBoolVar must be >= 0, got $auxBoolVar" }
        require(body !is Reified) { "reified: nested Reified factors are not supported" }
        require(body.variables.reals.isEmpty()) { "reified: real-valued body factors are not supported" }
        require(isDiscreteReifiableBody(body)) {
            "reified: body factor ${body::class.simpleName} does not have an exact discrete assignment check"
        }
    }

    override fun remap(mapping: VarRemap): Factor = Reified(mapping.bool(auxBoolVar), body.remap(mapping))

    override fun remapValues(valueMap: (Long) -> Long): Factor? =
        body.remapValues(valueMap)?.let { Reified(auxBoolVar, it) }

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.REIFIED) {
        int(auxBoolVar)
        body.structuralKey().writeTo(::long)
    }

    override val variables: VarList = run {
        val bodyVars = body.variables
        val bodyBools = bodyVars.boolVars
        val allBools = if (auxBoolVar in bodyBools) {
            bodyBools
        } else {
            IntArray(bodyBools.size + 1) { if (it == 0) auxBoolVar else bodyBools[it - 1] }
        }
        val bodyInts = bodyVars.ints
        if (bodyInts.isEmpty()) {
            BoolVars(allBools)
        } else {
            val span = bodyVars.spanInts
            val bound = when {
                span.isEmpty() -> bodyInts
                bodyVars is SpanIntVars -> emptyIntArray()
                else -> {
                    val spanSet = IntHashSet(span.size)
                    for (v in span) spanSet.add(v)
                    val rest = IntArrayList()
                    for (v in bodyInts) if (v !in spanSet) rest.add(v)
                    rest.toIntArray()
                }
            }
            MixedVars(
                spanInts = span,
                boundInts = bound,
                boolVars = allBools,
            )
        }
    }
}

private fun isDiscreteReifiableBody(body: Factor): Boolean = when (body) {
    is Clause, is Cardinality, is PseudoBoolean, is ReifiedCardinality, is ReifiedPseudoBoolean,
    is Table, is ConflictTable, is RootedTree, is Mdd, is GlobalCardinality,
    is NValue, is Inverse, is ValuePrecedeChain, is DivMod, is Increasing,
    is Circuit, is Cumulative, is BinPacking, is Diffn, is BoxPacking,
    is ComparisonClause, is Xor, is LexLess, is Sort, is AllDifferentTuples -> true
    is ArrayMinMax -> !body.isReal
    is Element -> !body.isReal
    is AllDifferent -> !body.isAffine || body.variables.reals.isEmpty()
    is Abs -> !body.isReal
    is Linear -> !body.hasRealStorage && body.realVars.isEmpty()
    is Product -> body.isInteger
    is Power -> body.base is Power.Coordinate.Integer
    else -> false
}
