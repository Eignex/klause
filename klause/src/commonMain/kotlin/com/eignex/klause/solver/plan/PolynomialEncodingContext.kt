package com.eignex.klause.solver.plan

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.polynomialRow
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncodingAttribution
import com.eignex.klause.theory.EncodingConditions
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.TheoryEncoding
import com.eignex.klause.theory.TheoryRealId
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

internal class PolynomialEncodingContext(
    override val sourceFactorIndex: Int,
    private val factor: Factor,
    private val lowering: PolynomialRealLowering,
    override val cancellation: ExecutionControl,
    private val integerCoordinate: (Int) -> Int,
    private val realCoordinate: (Int) -> Int,
    private val fixedIntegers: Map<SourceIntId, BigInt> = emptyMap(),
    private val fixedBooleans: Map<SourceBoolId, Boolean> = emptyMap(),
    private val conditions: EncodingConditions = EncodingConditions.of(fixedIntegers, fixedBooleans),
) : TheoryEncoding {
    override val target = EncodingTarget.POLYNOMIAL
    val formulas = ArrayList<PolynomialRealFormula>()
    private val integerMapping = LinkedHashMap<SourceIntId, TheoryRealId>()
    private val realMapping = LinkedHashMap<SourceRealId, TheoryRealId>()
    private val auxiliaries = ArrayList<TheoryRealId>()
    private val coordinates = HashSet<Int>()
    private val sourceIntegers = factor.intVars.toSet()
    private val sourceReals = factor.variables.reals.toSet()
    private val booleans = factor.boolVars.toSet()

    override fun fixedInteger(id: SourceIntId): BigInt? = fixedIntegers[id]
    override fun fixedBoolean(id: SourceBoolId): Boolean? = fixedBooleans[id]
    override fun linear(form: LinearForm): Unit = error("polynomial target requires a formula")

    override fun polynomial(formula: PolynomialRealFormula) {
        validatePolynomialEncodingCoordinates(formula, null, coordinates, booleans, cancellation)
        formulas += formula
    }

    override fun integer(id: SourceIntId): PolynomialExpression {
        require(id.index in sourceIntegers)
        val coordinate = integerCoordinate(id.index)
        integerMapping[id] = TheoryRealId(coordinate)
        coordinates += coordinate
        return PolynomialExpression.Variable(SourceRealId(coordinate))
    }

    override fun real(id: SourceRealId): PolynomialExpression {
        require(id.index in sourceReals)
        val coordinate = realCoordinate(id.index)
        realMapping[id] = TheoryRealId(coordinate)
        coordinates += coordinate
        return PolynomialExpression.Variable(SourceRealId(coordinate))
    }

    fun privateReal(): PolynomialExpression = lowering.opaqueReal().also {
        recordAuxiliary(it.id.index)
    }

    override fun conditional(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialExpression,
        whenFalse: PolynomialExpression,
    ): PolynomialExpression {
        validatePolynomialEncodingCoordinates(condition, null, coordinates, booleans, cancellation)
        validatePolynomialEncodingCoordinates(null, whenTrue, coordinates, booleans, cancellation)
        validatePolynomialEncodingCoordinates(null, whenFalse, coordinates, booleans, cancellation)
        val before = lowering.realCount
        return lowering.conditional(condition, whenTrue, whenFalse).also {
            for (id in before until lowering.realCount) recordAuxiliary(id)
        }
    }

    private fun recordAuxiliary(id: Int) {
        auxiliaries += TheoryRealId(id)
        coordinates += id
    }

    // Declines when a stop kept the row scale from being built.
    fun strictRow(margin: BigFraction, scale: ToleranceRowScale?): EncoderDecline? {
        if (scale == null) return EncoderDecline.RESOURCE
        val row = (factor as Linear).marginRow(strictRowMargin(margin, scale, sourceFactorIndex))
        polynomial(polynomialRow(row, { integer(SourceIntId(it)) }, { real(SourceRealId(it)) }, this::conditional))
        return null
    }

    fun attribution(): EncodingAttribution = EncodingAttribution(
        sourceFactorIndex, factor.boolVars.map(::SourceBoolId), factor.intVars.map(::SourceIntId),
        factor.variables.reals.map(::SourceRealId), integerMapping, realMapping, auxiliaries,
        conditions = conditions,
    )
}
