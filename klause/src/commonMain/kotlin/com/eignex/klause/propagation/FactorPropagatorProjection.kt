package com.eignex.klause.propagation

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.ReifiedPropagator
import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.factor.bool.internals.lower
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.factor.bool.internals.upper
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.circuit.CircuitPropagator
import com.eignex.klause.factor.circuit.SubcircuitPropagator
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.symmetry.SymmetryPropagator
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.factor.tree.RootedTreePropagator
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.PermutationGroup
import com.eignex.util.collections.LongHashSet

internal fun Factor.propagatorProjection(
    preparation: FactorProjectionPreparation? = null,
): Propagator = checkNotNull(BuiltInPropagationProjectionProvider.select(this)) {
    "unsupported propagation route for ${this::class.simpleName}; select a propagation provider"
}.create(this, preparation)

internal fun Factor.buildPropagatorProjection(preparation: FactorProjectionPreparation?): Propagator = when (this) {
    is AllDifferentTuples -> AllDifferentTuplesPropagator(this)

    is AllDifferent -> if (isAffine) {
        propagationView()
    } else AllDifferentPropagator(
        vars,
        presents,
        exceptSet,
        boundsConsistent,
        LongHashSet(exceptSet.size).also { set -> for (value in exceptSet) set.add(value) },
    )

    is Abs -> if (isAffine) AffineAbsPropagator(this) else AbsPropagator(operand, result)

    is ArrayMinMax -> ArrayMinMaxPropagator(result, xs, max, intVars)

    is Cardinality -> CardinalityPropagator(literals, min, max)

    is Circuit -> if (subcircuit) SubcircuitPropagator(succ, n) else CircuitPropagator(succ, n)

    is Clause -> ClausePropagator(literals)

    is ComparisonClause -> ComparisonClausePropagator(vars, ops, consts)

    is Cumulative -> cumulativePropagator()

    is BoxPacking -> BoxPackingPropagator(this)

    is Diffn -> DiffnPropagator(
        intVars, xs, ys, widths, heights, widthVars, heightVars, nonStrict, n, varSize, preparation?.diffnEnds(this),
    )

    is Element -> ElementPropagator(intVars, idx, result, arr, arrIsVars, indexOffset)

    is GaussianXor -> GaussianXorPropagator(constraints, boolVars)

    is GlobalCardinality -> if (!closed && presents.isEmpty() && cover.size == 1 && xs.isNotEmpty()) {
        SingleValueCountPropagator(this)
    } else {
        GlobalCardinalityPropagator(intVars, xs, coverGroups, countVars, closed, presents)
    }

    is Increasing -> IncreasingPropagator(xs, gap)

    is Inverse -> InversePropagator(intVars, f, g, fOffset, gOffset, fIndexOf, gIndexOf)

    is LexLess -> LexLessPropagator(intVars, xs, ys, strict)

    is Linear -> propagationView()

    is Mdd -> MddPropagator(
        intVars,
        seq,
        numStatesPerLayer,
        layerStarts,
        transitions,
        initial,
        accepting,
        recordStride,
        cost,
        preparation?.mddIndex(this),
        symbolHi,
    )

    is NValue -> NValuePropagator(intVars, n, xs, mode, presents, exceptSet.toSet())

    is Reified -> ReifiedPropagator(auxBoolVar, body, boolVars)

    is BinPacking -> BinPackingPropagator(bins, sizes, capacity)

    is ConflictTable -> ConflictTablePropagator(xs, tuples, arity, numTuples, hi)

    is SparseRegular -> SparseRegularPropagator(seq, numStates, srcStates, symbols, dstStates, q0, accepting)

    is DivMod -> if (isWide) WideDivModPropagator(this) else DivModPropagator(this)

    is Product -> ProductPropagator(a, b, result, intVars)

    is Power -> PowerPropagator((base as Power.Coordinate.Integer).id.index, exponent,
        (result as Power.Coordinate.Integer).id.index)

    is PseudoBoolean -> {
        val words = integerConstants?.takeIf(::permitsLongPseudoBoolean)
        when {
            words == null -> ExactPseudoBooleanPropagator(constants, literals, op)
            preparation != null -> IndexedPseudoBooleanPropagator
            else -> PseudoBooleanPropagator(
                words.coefficients, literals, op.lower(words.bound), op.upper(words.bound),
            )
        }
    }

    is RealFiniteDomain -> EmptyRealDomainPropagator

    is RootedTree -> RootedTreePropagator(this)

    is ReifiedCardinality -> ReifiedSumPropagator(
        auxBoolVar,
        literalWeights,
        distinctLiterals,
        lower = if (min == 0) PB_NO_LOWER else min.toLong(),
        upper = if (max == literalCount) PB_NO_UPPER else max.toLong(),
    )

    is ReifiedPseudoBoolean -> {
        val words = integerConstants?.takeIf(::permitsLongPseudoBoolean)
        if (words != null) {
            ReifiedSumPropagator(
                auxBoolVar, words.coefficients, literals, op.lower(words.bound), op.upper(words.bound),
            )
        } else {
            ExactPseudoBooleanPropagator(constants, literals, op, auxBoolVar)
        }
    }

    is Regular -> RegularPropagator(seq, numStates, alphabetSize, transitions, q0, accepting)

    is Sort -> SortPropagator(intVars, xs, ys)

    is SymmetricAllDifferent -> SymmetricAllDifferentPropagator(intVars, xs, indexOffset)

    is SymmetryHandling -> symmetryPropagator()

    is Table -> TablePropagator(xs, tuples, arity, numTuples, hi, preparation?.tableCache(this))

    is ValuePrecede -> ValuePrecedePropagator(s, t, xs)

    is ValuePrecedeChain -> ValuePrecedeChainPropagator(values, xs, covered)

    is Xor -> XorPropagator(boolVars, literals, targetParity)

    else -> error("no propagation projection for ${this::class.simpleName}")
}

private fun Cumulative.cumulativePropagator(): Propagator = if (unary) {
    DisjunctivePropagator(intVars, starts, durations, presents, durationVars, n)
} else {
    CumulativePropagator(
        intVars,
        starts,
        durations,
        resources,
        capacity,
        presents,
        durationVars,
        resourceVars,
        capacityVar,
        n,
        highDemandUnarySubset(),
    )
}

private fun SymmetryHandling.symmetryPropagator(): Propagator {
    val nInt = generators.first().first.size
    val nBool = generators.first().second.size
    val unified = generators.map { generator ->
        IntArray(nInt + nBool).also { out ->
            for (i in 0 until nInt) out[i] = generator.first[i]
            for (b in 0 until nBool) out[nInt + b] = nInt + generator.second[b]
        }
    }
    val order = lexOrder ?: IntArray(nInt + nBool) { it }
    val strong = PermutationGroup.strongGenerators(unified, nInt + nBool, 64, order)
    return SymmetryPropagator(
        strong.map { permutation ->
            val moved = order.filter { permutation[it] != it }.toIntArray()
            SymmetryPropagator.Generator(moved, IntArray(moved.size) { permutation[moved[it]] })
        },
        strong,
        nInt,
        order.filter { v -> strong.any { it[v] != v } }.toIntArray(),
    )
}
