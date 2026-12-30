package com.eignex.klause.localsearch

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.factor.bool.internals.lower
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.factor.bool.internals.upper
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.objective.objectiveSumIsWide
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.factor.toIntIntMap
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LongConsts
import com.eignex.klause.localsearch.factor.ReifiedInvariant
import com.eignex.klause.localsearch.factor.arithmetic.*
import com.eignex.klause.localsearch.factor.bool.*
import com.eignex.klause.localsearch.factor.circuit.CircuitInvariant
import com.eignex.klause.localsearch.factor.circuit.SubcircuitInvariant
import com.eignex.klause.localsearch.factor.global.*
import com.eignex.klause.localsearch.factor.objective.FloatObjectiveBoundInvariant
import com.eignex.klause.localsearch.factor.objective.ObjectiveBoundInvariant
import com.eignex.klause.localsearch.factor.scheduling.*
import com.eignex.klause.localsearch.factor.table.*
import com.eignex.klause.localsearch.factor.tree.RootedTreeInvariant
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap

// A linear row whose running sum can leave the 64-bit range over the searched domains takes the exact invariant.
internal fun Factor.invariantProjection(
    domains: Array<IntDomain>? = null,
    provider: ScoringProjectionProvider = BuiltInScoringProjectionProvider,
): Invariant = checkNotNull(provider.select(this)) {
    "unsupported local-search route for ${this::class.simpleName}; select a scoring provider"
}.create(this, domains)

internal fun Factor.buildInvariantProjection(domains: Array<IntDomain>?): Invariant = when (this) {
    is AllDifferentTuples -> AllDifferentTuplesInvariant(tuples)

    is AllDifferent -> if (isAffine) scoringView() else allDifferentInvariantProjection()

    is Abs -> when {
        isReal -> RealAbsInvariant(operand, result)
        isAffine -> AffineAbsInvariant(this)
        else -> AbsInvariant(operand, result)
    }

    is ArrayMinMax -> if (isReal) RealArrayMinMaxInvariant(this) else ArrayMinMaxInvariant(result, xs, max)

    is Cardinality -> PseudoBooleanInvariant(
        literalWeights,
        distinctLiterals,
        boolVars,
        lower = if (min == 0) PB_NO_LOWER else min.toLong(),
        upper = if (max == literalCount) PB_NO_UPPER else max.toLong(),
    )

    is Circuit -> if (subcircuit) {
        SubcircuitInvariant(succ, n, CircuitScoring(succ, subcircuit))
    } else {
        CircuitInvariant(succ, n, CircuitScoring(succ, subcircuit))
    }

    is RootedTree -> RootedTreeInvariant(this)

    is Clause -> ClauseInvariant.of(this)

    is ComparisonClause -> ComparisonClauseInvariant(vars, ops, consts)

    is Cumulative -> cumulativeInvariantProjection()

    is BoxPacking -> BoxPackingInvariant(this)

    is Diffn -> DiffnInvariant(xs, ys, widths, heights, widthVars, heightVars, nonStrict, n, ::varToRectOf)

    is Element -> if (isReal) RealElementInvariant(this) else ElementInvariant(idx, result, arr, arrIsVars, indexOffset)

    is GlobalCardinality -> GlobalCardinalityInvariant(
        xs,
        cover,
        coverGroups,
        countVars,
        countLow,
        countHigh,
        closed,
        presents,
        { state, idx -> OptionalPresence.isPresentInAssignment(presents, idx, state) },
    )

    is Increasing -> IncreasingInvariant(xs, gap)

    is Inverse -> InverseInvariant(f, g, fOffset, gOffset)

    is LexLess -> LexLessInvariant(xs, ys, strict)

    is Linear -> scoringView(domains)

    is Mdd -> MddInvariant(
        seq, numStatesPerLayer, layerStarts, transitions, initial, accepting, recordStride, cost, symbolHi,
    )

    is NValue -> NValueInvariant(
        n, xs, mode, presents, exceptSet.toSet(),
        { state, idx -> OptionalPresence.isPresentInAssignment(presents, idx, state) },
    )

    is Reified -> ReifiedInvariant(
        auxBoolVar,
        body,
        if (body is Clause) ClauseInvariant.owned(body) else body.buildInvariantProjection(domains),
    )

    is BinPacking -> BinPackingInvariant(bins, sizes, capacity)

    is ConflictTable -> ConflictTableInvariant(xs, tuples, arity, numTuples, hi)

    is ObjectiveBoundFactor ->
        if (realVars.isEmpty() && (domains == null || !objectiveSumIsWide(boolWeights, intVars, intCoeffs, domains))) {
            ObjectiveBoundInvariant(boolVars, boolWeights, intVars, intCoeffs, bound)
        } else {
            FloatObjectiveBoundInvariant(boolVars, boolWeights, intVars, intCoeffs, realVars, realCoeffs, bound)
        }

    is DivMod -> if (isWide) WideDivModInvariant(this) else DivModInvariant(this)

    is Product -> when (kind) {
        Product.Kind.INTEGER -> ProductInvariant(a, b, result)
        Product.Kind.MIXED -> RealProductInvariant(intOperand, realOperand, result)
        Product.Kind.REAL -> ContinuousProductInvariant(this)
    }

    is Power -> when (val coordinate = base) {
        is Power.Coordinate.Integer -> PowerInvariant(coordinate.id.index, exponent,
            (result as Power.Coordinate.Integer).id.index)
        is Power.Coordinate.Real -> RealPowerInvariant(coordinate.id.index, exponent,
            (result as Power.Coordinate.Real).id.index)
    }

    is RealFunction -> RealFunctionInvariant(this)

    is RealFiniteDomain -> RealFiniteDomainInvariant(this)

    is PseudoBoolean -> if (permitsLongPseudoBoolean(constants)) {
        val words = checkNotNull(integerConstants)
        PseudoBooleanInvariant(
            words.coefficients, literals, boolVars, op.lower(words.bound), op.upper(words.bound),
        )
    } else {
        ExactPseudoBooleanInvariant(constants, literals, op)
    }

    is ReifiedCardinality ->
        ReifiedSumInvariant(auxBoolVar, literalWeights, distinctLiterals, min.toLong(), max.toLong(), boolVars)

    is ReifiedPseudoBoolean -> if (permitsLongPseudoBoolean(constants)) {
        ReifiedSumInvariant(auxBoolVar, LongConsts(weights), literals, op.lower(bound), op.upper(bound), boolVars)
    } else {
        ExactPseudoBooleanInvariant(constants, literals, op, auxBoolVar)
    }

    is Sort -> SortInvariant(xs, ys)

    is Table -> tableInvariantProjection()

    is ValuePrecedeChain -> ValuePrecedeChainInvariant(values, xs, covered)

    is Xor -> XorInvariant(boolVars, literals, targetParity)

    else -> error("no scoring projection for ${this::class.simpleName}")
}

private fun Cumulative.cumulativeInvariantProjection(): Invariant = CumulativeInvariant(
    starts,
    durations,
    resources,
    capacity,
    presents,
    durationVars,
    resourceVars,
    capacityVar,
    n,
    ::startPosOf,
    ::durPosOf,
    ::resPosOf,
)

internal fun Table.tableInvariantProjection(cache: TableGroupCache = TableGroupCache(arity, tuples, hi)): Invariant {
    val (single, multi) = tableColumnMaps(xs, arity)
    return TableInvariant(xs, tuples, arity, numTuples, single, multi, hi, cache)
}

private fun AllDifferent.allDifferentInvariantProjection(): Invariant {
    val counts = MutableIntIntMap()
    for (v in vars) counts.addTo(v, 1)
    val occurrences = counts.toIntIntMap(absent = 0)
    val except = if (exceptSet.isEmpty()) AllDifferentInvariant.NO_EXCEPT else {
        LongHashSet(exceptSet.size).also { set -> for (value in exceptSet) set.add(value) }
    }
    return AllDifferentInvariant(
        vars, presents, except, occurrences,
        { state, idx -> OptionalPresence.isPresentInAssignment(presents, idx, state) },
    )
}
