package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.circuit.CircuitPropagator
import com.eignex.klause.factor.circuit.SubcircuitPropagator
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.symmetry.SymmetryPropagator
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.factor.tree.RootedTreePropagator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.propagation.difference.DifferenceSystemPropagator
import com.eignex.klause.util.PermutationGroup
import com.eignex.util.collections.LongHashSet

internal fun Factor.propagatorProjection(
    preparation: FactorProjectionPreparation? = null,
    provider: PropagationProjectionProvider = BuiltInPropagationProjectionProvider,
): Propagator = if (provider === BuiltInPropagationProjectionProvider) {
    BuiltInPropagationProjectionProvider.create(this, preparation)
} else {
    checkNotNull(provider.select(this)) {
        "unsupported propagation route for ${this::class.simpleName}; select a propagation provider"
    }.create(this, preparation)
}

internal fun Factor.buildPropagatorProjection(preparation: FactorProjectionPreparation?): Propagator = when (this) {
    is AllDifferentTuples -> AllDifferentTuplesPropagator(this)

    is AllDifferent -> AllDifferentPropagator(
        boolVars,
        intVars,
        vars,
        presents,
        exceptSet,
        boundsConsistent,
        LongHashSet(exceptSet.size).also { set -> for (value in exceptSet) set.add(value) },
        { idx, state -> OptionalPresence.isDefinitelyPresent(presents, idx, state) },
    )

    is Abs -> AbsPropagator(operand, result)

    is AffineAbs -> AffineAbsPropagator(this)

    is ArrayMinMax -> ArrayMinMaxPropagator(result, xs, max, boolVars, intVars)

    is Cardinality -> CardinalityPropagator(boolVars, intVars, literals, min, max)

    is Circuit -> if (subcircuit) SubcircuitPropagator(succ, n) else CircuitPropagator(succ, n)

    is Clause -> ClausePropagator(boolVars, intVars, literals)

    is ComparisonClause -> ComparisonClausePropagator(vars, ops, consts)

    is Cumulative -> cumulativePropagator()

    is DifferenceSystem -> DifferenceSystemPropagator(
        edges, indexGuards, intVars,
        if (privateVertices) emptyList() else preparation?.diffnExtents().orEmpty(),
    )

    is Diffn -> DiffnPropagator(
        intVars, xs, ys, widths, heights, widthVars, heightVars, nonStrict, n, varSize, preparation?.diffnEnds(this),
    )

    is Element -> ElementPropagator(boolVars, intVars, idx, result, arr, arrIsVars, indexOffset)

    is GaussianXor -> affineSeed?.let { AffineXorPropagator(it) } ?: GaussianXorPropagator(constraints, boolVars)

    is GlobalCardinality -> if (!closed && presents.isEmpty() && cover.size == 1 && xs.isNotEmpty()) {
        SingleValueCountPropagator(this)
    } else {
        GlobalCardinalityPropagator(
            boolVars,
            intVars,
            xs,
            coverGroups,
            countVars,
            closed,
            presents,
            { idx, state -> OptionalPresence.isDefinitelyPresent(presents, idx, state) },
            { idx, state -> OptionalPresence.isDefinitelyAbsent(presents, idx, state) },
        )
    }

    is Increasing -> IncreasingPropagator(xs, gap)

    is Inverse -> InversePropagator(boolVars, intVars, f, g, fOffset, gOffset, fIndexOf, gIndexOf)

    is LexLess -> LexLessPropagator(boolVars, intVars, xs, ys, strict)

    is Distinct -> propagationView()

    is ExactLinear -> propagationView()

    is ExactLinearInterval -> if (variables.reals.isEmpty()) LinearIntervalPropagator(this) else NoPropagator

    is RealLinearInterval -> NoPropagator

    is LinearIndicator -> propagationView()

    is LinearIntervalIndicator -> propagationView()

    is Linear -> when (val c = constants) {
        is RealConstants -> NoPropagator
        is WideConstants -> WideLinearPropagator(intVars, vars, c.coefficients.toTypedArray(), op, c.bound)
        is IntegerConstants -> LinearPropagator(boolVars, intVars, c.coeffs, vars, op, c.bound)
    }

    is Mdd -> MddPropagator(
        boolVars,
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
    )

    is NValue -> nValuePropagator()

    is ObjectiveBoundFactor -> NoPropagator

    is WideDivMod -> WideDivModPropagator(this)

    is DivMod -> DivModPropagator(this)

    is Product -> ProductPropagator(a, b, result, boolVars, intVars)

    is Power -> when (val coordinate = base) {
        is Power.Coordinate.Integer -> PowerPropagator(coordinate.id.index, exponent,
            (result as Power.Coordinate.Integer).id.index)
        is Power.Coordinate.Real -> NoPropagator
    }

    is PseudoBoolean -> if (permitsLongPseudoBoolean(constants)) {
        PseudoBooleanPropagator(boolVars, intVars, weights, literals, op, bound)
    } else {
        ExactPseudoBooleanPropagator(constants, literals, op)
    }

    is PseudoBooleanInterval -> ExactPseudoBooleanPropagator(constants, literals, PbOp.LE, lowerBound = lower)

    is RealAbs -> NoPropagator
    is RealArrayMinMax -> if (leafEnforced) NoPropagator else error("extremum without leaf enforcement")

    is RealFiniteDomain -> if (size == 0) EmptyRealDomainPropagator else NoPropagator

    is RealProduct, is ContinuousProduct -> NoPropagator
    is RealElement -> RealElementPropagator(this)

    is RootedTree -> RootedTreePropagator(this)

    is ReifiedCardinality -> ReifiedCardinalityPropagator(auxBoolVar, literals, min, max, boolVars, intVars)

    is ReifiedLinear -> when (val c = constants) {
        is WideConstants -> WideReifiedLinearPropagator(
            auxBoolVar,
            boolVars,
            intVars,
            c.coefficients.toTypedArray(),
            vars,
            op,
            c.bound,
        )

        is IntegerConstants -> ReifiedLinearPropagator(auxBoolVar, boolVars, intVars, c.coeffs, vars, op, c.bound)
    }

    is ReifiedPseudoBoolean -> if (permitsLongPseudoBoolean(constants)) {
        ReifiedPseudoBooleanPropagator(auxBoolVar, weights, literals, op, bound, boolVars, intVars)
    } else {
        ExactPseudoBooleanPropagator(constants, literals, op, auxBoolVar)
    }

    is ReifiedRealLinear -> NoPropagator

    is Regular -> RegularPropagator(boolVars, intVars, seq, numStates, alphabetSize, transitions, q0, accepting)

    is Sort -> SortPropagator(boolVars, intVars, xs, ys)

    is SymmetricAllDifferent -> SymmetricAllDifferentPropagator(boolVars, intVars, xs, indexOffset)

    is SymmetryHandling -> symmetryPropagator()

    is Table -> TablePropagator(boolVars, intVars, xs, tuples, arity, numTuples, hi, preparation?.tableCache(this))

    is ValuePrecede -> ValuePrecedePropagator(boolVars, intVars, s, t, xs)

    is Xor -> XorPropagator(boolVars, intVars, literals, targetParity)

    else -> this as? Propagator ?: error("no propagation projection for ${this::class.simpleName}")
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

private fun NValue.nValuePropagator(): Propagator {
    val watches = if (presents.isNotEmpty()) {
        null
    } else {
        val distinct = intVars.toHashSet()
        IntArray(distinct.size * IntEvent.COUNT).also { out ->
            var i = 0
            for (v in distinct) {
                out[i++] = IntEvent.pack(v, IntEvent.LB_RAISED)
                out[i++] = IntEvent.pack(v, IntEvent.UB_LOWERED)
                out[i++] = IntEvent.pack(v, IntEvent.VALUE_REMOVED)
                out[i++] = IntEvent.pack(v, IntEvent.FIXED)
            }
        }
    }
    return NValuePropagator(
        boolVars,
        intVars,
        n,
        xs,
        mode,
        presents,
        exceptSet.toSet(),
        watches,
        presents.isEmpty(),
        { idx, state -> OptionalPresence.isDefinitelyAbsent(presents, idx, state) },
        { idx, state -> OptionalPresence.isDefinitelyPresent(presents, idx, state) },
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
            val moved = order.filter { permutation[it] != it }
            val left = IntArray(moved.size)
            val right = IntArray(left.size)
            val isBool = BooleanArray(left.size)
            moved.forEachIndexed { i, v ->
                val offset = if (v >= nInt) nInt else 0
                left[i] = v - offset
                right[i] = permutation[v] - offset
                isBool[i] = v >= nInt
            }
            SymmetryPropagator.Generator(left, right, isBool)
        },
        strong,
        nInt,
        order.filter { v -> strong.any { it[v] != v } }.toIntArray(),
    )
}
