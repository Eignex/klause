package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.circuit.CircuitInvariant
import com.eignex.klause.factor.circuit.SubcircuitInvariant
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.FloatObjectiveBoundInvariant
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.objective.ObjectiveBoundInvariant
import com.eignex.klause.factor.objective.objectiveSumIsWide
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.factor.tree.RootedTreeInvariant
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap

// A linear row whose running sum can leave the 64-bit range over the searched domains takes the exact invariant.
internal fun Factor.invariantProjection(
    domains: Array<IntDomain>? = null,
    provider: ScoringProjectionProvider = BuiltInScoringProjectionProvider,
): Invariant = if (provider === BuiltInScoringProjectionProvider) {
    BuiltInScoringProjectionProvider.create(this, domains)
} else {
    checkNotNull(provider.select(this)) {
        "unsupported local-search route for ${this::class.simpleName}; select a scoring provider"
    }.create(this, domains)
}

internal fun Factor.buildInvariantProjection(domains: Array<IntDomain>?): Invariant = when (this) {
    is AllDifferentTuples -> AllDifferentTuplesInvariant(tuples)

    is AllDifferent -> allDifferentInvariantProjection()

    is Abs -> when {
        isReal -> RealAbsInvariant(operand, result)
        isAffine -> AffineAbsInvariant(this)
        else -> AbsInvariant(operand, result)
    }

    // A leaf-enforced real extremum is inert in search: the candidate completion states it and checks every point.
    is ArrayMinMax -> if (isReal) {
        if (leafEnforced) NoInvariant else RealArrayMinMaxInvariant(this)
    } else ArrayMinMaxInvariant(result, xs, max)

    is Cardinality -> CardinalityInvariant(boolVars, literals, min, max)

    is Circuit -> if (subcircuit) {
        SubcircuitInvariant(succ, n, CircuitScoring(succ, subcircuit)::computeCost)
    } else {
        CircuitInvariant(succ, n, CircuitScoring(succ, subcircuit)::computeCost)
    }

    is RootedTree -> RootedTreeInvariant(this)

    is Clause -> ClauseInvariant.of(this)

    is ComparisonClause -> ComparisonClauseInvariant(vars, ops, consts)

    is Cumulative -> cumulativeInvariantProjection()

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

    is Distinct -> scoringView()

    is ExactLinear -> scoringView(domains)

    is ExactLinearInterval -> scoringView()

    is RealLinearInterval -> RealRowInvariant(
        intArrayOf(), doubleArrayOf(), realVars, realCoefficients.toDoubleArray(), LinearOp.EQ, 0.0, false,
        interval = interval,
    )

    is LinearIndicator -> scoringView()

    is LinearIntervalIndicator -> scoringView()

    is Linear -> integralConstants?.let { integral ->
        val integer = integerConstants
        if (integer != null && (domains == null || !needsExactSum(integer, vars, domains))) {
            LinearInvariant(integer.coeffs, vars, op, integer.bound)
        } else {
            ExactLinearInvariant(integral, vars, op)
        }
    } ?: realConstants?.let {
        RealRowInvariant(
            vars,
            it.intCoefficients.toDoubleArray(),
            realVars,
            it.realCoefficients.toDoubleArray(),
            op,
            it.bound,
            it.strict,
        )
    } ?: NoInvariant

    is Mdd -> MddInvariant(seq, numStatesPerLayer, layerStarts, transitions, initial, accepting, recordStride, cost)

    is NValue -> NValueInvariant(
        n, xs, mode, presents, exceptSet.toSet(),
        { state, idx -> OptionalPresence.isPresentInAssignment(presents, idx, state) },
    )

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

    is PseudoBoolean -> if (permitsLongPseudoBoolean(constants)) {
        PseudoBooleanInvariant(this)
    } else {
        ExactPseudoBooleanInvariant(constants, literals, op)
    }

    is RealFiniteDomain -> NoInvariant

    is ReifiedRealLinear -> RealRowInvariant(vars, intCoeffs, realVars, realCoeffs, op, bound, strict, aux)

    is GaussianXor,
    is SymmetryHandling,
    -> NoInvariant

    is ReifiedCardinality -> ReifiedCardinalityInvariant(auxBoolVar, literals, min, max, boolVars)

    is ReifiedLinear -> integerConstants.let { integer ->
        if (integer != null && (domains == null || !needsExactSum(integer, vars, domains))) {
            ReifiedLinearInvariant(auxBoolVar, integer.coeffs, vars, op, integer.bound)
        } else {
            ExactLinearInvariant(constants, vars, op, auxBoolVar)
        }
    }

    is ReifiedPseudoBoolean -> if (permitsLongPseudoBoolean(constants)) {
        ReifiedPseudoBooleanInvariant(auxBoolVar, weights, literals, op, bound, boolVars)
    } else {
        ExactPseudoBooleanInvariant(constants, literals, op, auxBoolVar)
    }

    is Regular -> RegularInvariant(seq, numStates, alphabetSize, transitions, q0, accepting)

    is Sort -> SortInvariant(xs, ys)

    is SymmetricAllDifferent -> SymmetricAllDifferentInvariant(xs, indexOffset)

    is Table -> tableInvariantProjection()

    is ValuePrecede -> ValuePrecedeInvariant(s, t, xs)

    is Xor -> XorInvariant(boolVars, literals, targetParity)

    else -> this as? Invariant ?: NoInvariant
}

private fun Cumulative.cumulativeInvariantProjection(): Invariant {
    val cumulative = CumulativeInvariant(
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
    return if (unary) {
        DisjunctiveInvariant(starts, durations, presents, durationVars, cumulative)
    } else {
        cumulative
    }
}

internal fun Table.tableInvariantProjection(cache: TableGroupCache = TableGroupCache(arity, tuples, hi)): Invariant {
    val (single, multi) = tableColumnMaps(xs, arity)
    return TableInvariant(xs, tuples, arity, numTuples, single, multi, hi, cache)
}

private fun AllDifferent.allDifferentInvariantProjection(): Invariant {
    val counts = MutableIntIntMap()
    for (v in vars) counts.addTo(v, 1)
    val keys = IntArrayList(counts.size)
    val values = IntArrayList(counts.size)
    counts.forEach { v, count ->
        keys.add(v)
        values.add(count)
    }
    val occurrences = IntIntMap.build(keys.toIntArray(), values.toIntArray(), absent = 0)
    val except = if (exceptSet.isEmpty()) AllDifferentInvariant.NO_EXCEPT else {
        LongHashSet(exceptSet.size).also { set -> for (value in exceptSet) set.add(value) }
    }
    return AllDifferentInvariant(
        vars, presents, except, occurrences,
        { state, idx -> OptionalPresence.isPresentInAssignment(presents, idx, state) },
    )
}
