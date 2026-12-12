package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.PseudoBooleanTerms
import com.eignex.klause.factor.bool.internals.coalescePbTerms
import com.eignex.klause.factor.bool.internals.pseudoBooleanKey
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal class PseudoBooleanInterval private constructor(private val terms: PseudoBooleanTerms, val lower: BigInt) :
    Factor {
    constructor(weights: Array<BigInt>, literals: IntArray, lower: BigInt, upper: BigInt) :
        this(coalescePbTerms(literals, weights, upper), lower)

    val literals: IntArray get() = terms.literals
    val constants: IntegralConstants get() = terms.constants
    val sourceLiterals: IntArray get() = terms.sourceLiterals
    val sourceConstants: IntegralConstants get() = terms.sourceConstants
    val upper: BigInt get() = constants.exactBound
    override val variables = BoolVars(literals.sortedLitVars())
    val upperSide by lazy { comparison(PbOp.LE, upper) }
    val lowerSide by lazy { comparison(PbOp.GE, lower) }

    private fun comparison(op: PbOp, bound: BigInt): PseudoBoolean =
        PseudoBoolean(Array(sourceLiterals.size) { sourceConstants.exactCoeff(it) }, sourceLiterals, op, bound)

    private fun rows(literals: IntArray, constants: IntegralConstants): List<LinearRow> {
        val lowerConstants = when (constants) {
            is IntegerConstants -> if (lower.fitsLong()) {
                IntegerConstants(constants.coefficients, lower.toLongExact())
            } else {
                WideConstants(WideConsts(Array(literals.size) { constants.exactCoeff(it) }), lower)
            }
            is WideConstants -> WideConstants(constants.coefficients, lower)
        }
        return listOf(
            LinearRow.ofBools(literals, lowerConstants, LinearOp.GE, LinearRow.ALWAYS),
            LinearRow.ofBools(literals, constants, LinearOp.LE, LinearRow.ALWAYS),
        )
    }

    override val linearForm: LinearForm.Conjunction = if (terms.sourceLiterals === literals) {
        LinearForm.Conjunction(rows(literals, constants))
    } else {
        val source = lazy { rows(terms.sourceLiterals, terms.sourceConstants) }
        LinearForm.Conjunction(rows(literals, constants)) { source.value }
    }

    private fun mapped(mapping: VarRemap) = terms.remap(mapping, (constants as? IntegerConstants)?.coeffs)

    override fun remap(mapping: VarRemap): PseudoBooleanInterval = PseudoBooleanInterval(mapped(mapping), lower)

    private val lowerDigits: IntArray by lazy { lower.toString().map(Char::code).toIntArray() }

    private fun emit(sink: KeySink, source: PseudoBooleanTerms) {
        sink.constInts(lowerDigits)
        pseudoBooleanKey(sink, source.constants, source.literals, PbOp.LE)
    }

    override fun structuralKey() = materializeKey(FactorKind.PSEUDO_BOOLEAN_INTERVAL) { emit(it, terms) }

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.PSEUDO_BOOLEAN_INTERVAL, mapping) { emit(it, mapped(mapping)) }
}
