package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.functionFormula
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.encodingPreparationScope
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncodingAttribution
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf

internal class SharedTranscendentalModel(
    val source: Problem,
    val problem: TranscendentalProblem,
    val finite: Problem,
    val projections: PreparedFactorProjections,
    val finiteFactorIndices: List<Int>,
    val attributions: List<EncodingAttribution>,
    val finiteIntegerIds: List<Int>,
    val finiteMapping: VarRemap?,
) {
    val finiteProjections = projections.projected(finite, finiteFactorIndices.toIntArray(), finiteMapping)

    fun finiteIntegerId(sourceId: Int): Int? = (finiteMapping?.int(sourceId) ?: sourceId).takeIf { it >= 0 }
}

internal fun TranscendentalProblem.prepareFactorCompletion(
    projections: PreparedFactorProjections,
    cancellation: ExecutionControl,
): PreparedSourcePlan {
    val source = requireNotNull(factorModel)
    projections.requireSource(source)
    val stop = cancellation.encodingPreparationScope()
    val finiteIntegers = ArrayList<Int>()
    val openIntegers = ArrayList<Int>()
    val finiteIndices = ArrayList<Int>()
    val encoded = ArrayList<Int>()
    var failedFactor: Int? = null
    var encodingFailure: EncoderFailure? = null
    var activeFactor: Int? = null
    var decline: PreparedPlanDecline? = when {
        source.semantics.relaxesFeasibility || semantics.relaxesFeasibility ->
            PreparedPlanDecline.UNOWNED_SOURCE_COMPONENT
        else -> null
    }
    var completion: SharedTranscendentalModel? = null
    try {
        stop.polynomialSourceCheckpoint(1)
        val finiteInteger = BooleanArray(source.numIntVars) { id ->
            stop.polynomialSourceCheckpoint(1)
            val bounded = source.intBounds.hasLower(id) && source.intBounds.hasUpper(id)
            if (bounded) finiteIntegers += id else openIntegers += id
            bounded
        }
        for (index in source.factors.indices) {
            stop.polynomialSourceCheckpoint(1)
            val native = projections.hasFinitePeer(index) && projections.hasCompleteFiniteCheck(index) &&
                source.factors[index].intVars.all { id ->
                    stop.polynomialSourceCheckpoint(1)
                    finiteInteger[id]
                }
            if (native) finiteIndices += index else encoded += index
        }
        if (decline == null) {
            val scope = encoded.filter {
                val f = source.factors[it]
                f !is ExactRealEquality && !(f is RealFunction && f.kind.toExactTranscendentalFunction() != null)
            }
            val fixedIntegers = source.functionEncoderPins(projections, scope, stop)
            val request = projections.requestEncoders(EncodingTarget.POLYNOMIAL, scope,
                fixedIntegers = fixedIntegers, cancellation = stop, onFailure = {
                    encodingFailure = it
                    failedFactor = it.factorIndex
                }, onDecline = {
                    decline = source.functionEncodingDecline(projections, it, failedFactor, finiteInteger)
                })
            val selected = request?.let { scope.zip(it.encoders).toMap() }.orEmpty()
            val lowering = PolynomialRealLowering(numericCount)
            val formulas = ArrayList<PolynomialRealFormula>()
            val functionFormulas = arrayListOf(this.formula)
            val attributions = ArrayList<EncodingAttribution>()
            for (index in encoded) {
                if (decline != null) break
                activeFactor = index
                stop.polynomialSourceCheckpoint(1)
                val factor = source.factors[index]
                if (factor is ExactRealEquality) {
                    val certifiedValue = try {
                        certifyExactRealValue(factor.value, stop)
                    } catch (_: RealDomainInvalid) {
                        functionFormulas += TranscendentalFormula.Constant(false)
                        continue
                    } catch (_: RealCertificationUnavailable) {
                        decline = source.functionEncodingDecline(
                            projections, EncoderDecline.UNSUPPORTED, index, finiteInteger,
                        )
                        break
                    } catch (_: PolynomialInterrupted) {
                        decline = source.functionEncodingDecline(
                            projections, EncoderDecline.RESOURCE, index, finiteInteger,
                        )
                        break
                    } catch (_: TranscendentalInterrupted) {
                        decline = source.functionEncodingDecline(
                            projections, EncoderDecline.RESOURCE, index, finiteInteger,
                        )
                        break
                    } catch (_: PolynomialResourceLimit) {
                        decline = source.functionEncodingDecline(
                            projections, EncoderDecline.UNSUPPORTED, index, finiteInteger,
                        )
                        break
                    } catch (_: TranscendentalResourceLimit) {
                        decline = source.functionEncodingDecline(
                            projections, EncoderDecline.UNSUPPORTED, index, finiteInteger,
                        )
                        break
                    }
                    functionFormulas += TranscendentalFormula.Atom(
                        TranscendentalExpression.Variable(SourceRealId(realCoordinates[factor.id.index])),
                        PolynomialRelation.EQ, TranscendentalExpression.ExactValue(certifiedValue))
                    continue
                }
                if (factor is RealFunction) {
                    val encodedFn = encodeRealFunction(factor, realCoordinates)
                    if (encodedFn != null) {
                        functionFormulas += encodedFn
                        continue
                    }
                }
                val encoder = selected.getValue(index)
                val pins = encoder.requiredIntegers.associateWith { requireNotNull(request).fixedIntegers.getValue(it) }
                val context = PolynomialEncodingContext(index, source.factors[index], lowering,
                    requireNotNull(request).cancellation,
                    { integerCoordinates[it] }, { realCoordinates[it] }, fixedIntegers = pins)
                val refused = encoder.install(source.factors[index], context)
                if (refused != null || context.formulas.isEmpty()) {
                    request.reportFailure(refused ?: EncoderDecline.UNSUPPORTED, index)
                    failedFactor = index
                    decline = source.functionEncodingDecline(
                        projections, refused ?: EncoderDecline.UNSUPPORTED, index, finiteInteger,
                    )
                    break
                }
                formulas += context.formulas
                attributions += context.attribution()
            }
            activeFactor = null
            if (decline == null) {
                fun integerBound(id: Int, relation: PolynomialRelation, value: Long) {
                    formulas += PolynomialRealFormula.Atom(
                        PolynomialExpression.Variable(SourceRealId(integerCoordinates[id])), relation,
                        PolynomialRealLowering.constant(BigFraction.ofLong(value)))
                }
                for (id in openIntegers) {
                    stop.polynomialSourceCheckpoint(1)
                    if (source.intBounds.hasLower(id)) {
                        integerBound(id, PolynomialRelation.GE, source.intBounds.lower(id))
                    }
                    if (source.intBounds.hasUpper(id)) {
                        integerBound(id, PolynomialRelation.LE, source.intBounds.upper(id))
                    }
                }
                fun bound(id: Int, value: Double, relation: PolynomialRelation) {
                    require(!value.isNaN()) { "NaN real declaration bound" }
                    if (value.isFinite()) formulas += PolynomialRealFormula.Atom(
                        PolynomialExpression.Variable(SourceRealId(realCoordinates[id])), relation,
                        PolynomialRealLowering.constant(requireNotNull(BigFraction.ofDouble(value))))
                    else if ((relation == PolynomialRelation.GE && value == Double.POSITIVE_INFINITY) ||
                        (relation == PolynomialRelation.LE && value == Double.NEGATIVE_INFINITY)) {
                        formulas += PolynomialRealFormula.Constant(false)
                    }
                }
                for (id in 0 until source.numRealVars) {
                    stop.polynomialSourceCheckpoint(1)
                    bound(id, source.realLower[id], PolynomialRelation.GE)
                    bound(id, source.realUpper[id], PolynomialRelation.LE)
                }
                val formula = TranscendentalFormula.And(functionFormulas +
                    lowering.formula(formulas).functionFormula(stop))
                val mapping = if (openIntegers.isEmpty()) null else {
                    val sourceToFinite = IntArray(source.numIntVars) { -1 }
                    finiteIntegers.forEachIndexed { local, original ->
                        stop.polynomialSourceCheckpoint(1)
                        sourceToFinite[original] = local
                    }
                    VarRemap(IntArray(source.numBoolVars) { id ->
                        stop.polynomialSourceCheckpoint(1)
                        id
                    }, sourceToFinite)
                }
                val finite = if (mapping == null) source.finiteFactorPeer(finiteIndices)
                else source.finiteFactorPeer(finiteIndices, finiteIntegers, mapping, stop)
                stop.polynomialSourceCheckpoint(1)
                if (finite == null) {
                    decline = PreparedPlanDecline.UNOWNED_SOURCE_COMPONENT
                } else {
                    val prepared = SharedTranscendentalModel(source,
                        withFormula(formula, lowering.realCount - numericCount), finite, projections, finiteIndices,
                        attributions.toList(), finiteIntegers, mapping)
                    stop.polynomialSourceCheckpoint(1)
                    completion = prepared
                }
            }
        }
    } catch (_: PolynomialSourceInterrupted) {
        failedFactor = activeFactor
        encodingFailure = EncoderFailure(EncodingTarget.POLYNOMIAL, EncoderDecline.RESOURCE, activeFactor)
        decline = PreparedPlanDecline.RESOURCE
    }
    val support = if (completion == null) {
        unavailableContract(ExecutionDeclineCause.PREPARATION, "transcendental", decline,
            encodingFailure, failedFactor)
    } else transcendentalExecutionContract()
    val execution = if (completion == null) PreparedExecution.Declined(source, requireNotNull(decline))
    else PreparedExecution.Transcendental(this, completion)
    val components = listOf(
        ExecutionComponentDescriptor("finite", ComponentResponsibility.FINITE, finiteIndices,
            finiteIntegers, emptyList(), (0 until source.numBoolVars).toList(),
            source.finiteComponentContract(finiteIndices, finiteIntegers, null,
                sourceCompletion = completion != null, exactNeighborhood = false, projections = projections,
                authorities = setOf(ExecutionClaimAuthority.WITNESS, ExecutionClaimAuthority.REFUTATION))),
        ExecutionComponentDescriptor("transcendental", ComponentResponsibility.COMPLETION, encoded,
            openIntegers, (0 until source.numRealVars).toList(), execution = support),
    )
    return PreparedSourcePlan(this, execution, components, boolCount, integerCoordinates.size, realCoordinates.size,
        integerCoordinates = (0 until source.numIntVars).toList(),
        realCoordinates = (0 until source.numRealVars).toList(),
        operations = transcendentalOperations, factorProjections = projections)
}

private fun Problem.functionEncoderPins(
    projections: PreparedFactorProjections,
    scope: List<Int>,
    stop: ExecutionControl,
): Map<SourceIntId, BigInt> = buildMap {
    for (index in scope) {
        stop.polynomialSourceCheckpoint(1)
        for (id in projections.encoder(index, EncodingTarget.POLYNOMIAL).requiredIntegers) {
            stop.polynomialSourceCheckpoint(1)
            val column = id.index
            if (column !in 0 until numIntVars || !intBounds.hasLower(column) || !intBounds.hasUpper(column)) continue
            val lower = intBounds.lower(column)
            if (lower == intBounds.upper(column)) put(id, bigIntOf(lower))
        }
    }
}

private fun encodeRealFunction(
    factor: RealFunction,
    realCoordinates: List<Int>,
): List<TranscendentalFormula>? {
    val fn = factor.kind.toExactTranscendentalFunction() ?: return null
    val argVar = TranscendentalExpression.Variable(SourceRealId(realCoordinates[factor.arguments[0]]))
    val resVar = TranscendentalExpression.Variable(SourceRealId(realCoordinates[factor.result]))
    val out = ArrayList<TranscendentalFormula>(3)
    when (fn) {
        TranscendentalFunction.LOG -> out += TranscendentalFormula.Atom(
            argVar,
            PolynomialRelation.GT,
            TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BIG_ZERO)),
        )
        TranscendentalFunction.ASIN, TranscendentalFunction.ACOS -> {
            out += TranscendentalFormula.Atom(
                argVar,
                PolynomialRelation.GE,
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(bigIntOf(-1L))),
            )
            out += TranscendentalFormula.Atom(
                argVar,
                PolynomialRelation.LE,
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BIG_ONE)),
            )
        }
        else -> Unit
    }
    out += TranscendentalFormula.Atom(TranscendentalExpression.Function(fn, argVar), PolynomialRelation.EQ, resVar)
    return out
}

private fun RealFunction.Kind.toExactTranscendentalFunction(): TranscendentalFunction? = when (this) {
    RealFunction.Kind.EXP -> TranscendentalFunction.EXP
    RealFunction.Kind.LN -> TranscendentalFunction.LOG
    RealFunction.Kind.SIN -> TranscendentalFunction.SIN
    RealFunction.Kind.COS -> TranscendentalFunction.COS
    RealFunction.Kind.ATAN -> TranscendentalFunction.ATAN
    RealFunction.Kind.ASIN -> TranscendentalFunction.ASIN
    RealFunction.Kind.ACOS -> TranscendentalFunction.ACOS
    else -> null
}

private fun Problem.functionEncodingDecline(
    projections: PreparedFactorProjections,
    decline: EncoderDecline,
    factor: Int?,
    finiteInteger: BooleanArray,
): PreparedPlanDecline = when {
    decline == EncoderDecline.RESOURCE -> PreparedPlanDecline.RESOURCE
    factor != null && projections.hasFinitePeer(factor) && factors[factor].intVars.any { !finiteInteger[it] } ->
        PreparedPlanDecline.OPEN_FINITE_INTEGER
    else -> PreparedPlanDecline.POLYNOMIAL_ENCODING
}
