package com.eignex.klause.theory.smt

import com.eignex.klause.ir.Term
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchValueKey
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.util.ExactRealValue
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.times

internal data class VarKey(val varId: Int, val isReal: Boolean) {
    constructor(ref: Int) : this(Term.payload(ref), Term.isReal(ref))

    val ref: Int get() = if (isReal) Term.ofRealVar(varId) else Term.ofIntVar(varId)
    val source: SearchValueKey get() = if (isReal) SearchRealValue(varId) else SearchIntValue(varId)
}

internal class AffineForm(
    val terms: Map<VarKey, BigFraction>,
    val constant: BigFraction,
    val isReal: Boolean,
) {
    operator fun plus(other: AffineForm): AffineForm {
        val merged = LinkedHashMap<VarKey, BigFraction>(terms.size + other.terms.size)
        for ((k, v) in terms) merged[k] = v
        for ((k, v) in other.terms) merged.addTerm(k, v)
        return AffineForm(merged, constant + other.constant, isReal || other.isReal)
    }

    operator fun minus(other: AffineForm): AffineForm = plus(other.scale(BigFraction.MINUS_ONE))

    fun scale(factor: BigFraction): AffineForm {
        if (factor == BigFraction.ZERO) return constant(BigFraction.ZERO, isReal)
        if (factor == BigFraction.ONE) return this
        val scaled = LinkedHashMap<VarKey, BigFraction>(terms.size)
        for ((k, v) in terms) {
            val prod = v * factor
            if (prod != BigFraction.ZERO) scaled[k] = prod
        }
        return AffineForm(scaled, constant * factor, isReal)
    }

    fun asReal(): AffineForm = AffineForm(terms, constant, isReal = true)

    fun toBoundTerms(): List<SourceBoundTerm> = terms.entries.map { (key, coeff) ->
        SourceBoundTerm(key.source, coeff)
    }

    fun columns(): IntArray {
        val columns = IntArray(terms.size)
        var next = 0
        for (key in terms.keys) {
            columns[next++] = key.ref
        }
        return columns
    }

    fun coefficients(): List<BigFraction> = terms.values.toList()

    fun evaluate(intValues: Array<BigInt>, realValues: Array<BigFraction>): BigFraction {
        var acc = constant
        for ((key, coeff) in terms) {
            val value = if (key.isReal) {
                realValues.getOrNull(key.varId) ?: BigFraction.ZERO
            } else {
                BigFraction.ofInteger(intValues.getOrNull(key.varId) ?: BIG_ZERO)
            }
            acc += coeff * value
        }
        return acc
    }

    fun evaluate(integers: Array<BigInt>, reals: SmtModelReals): SmtModelReal {
        var rational = constant
        val irrational = ArrayList<Pair<BigFraction, ExactRealValue>>()
        for ((key, coeff) in terms) {
            if (!key.isReal) {
                rational += coeff * BigFraction.ofInteger(integers[key.varId])
                continue
            }
            val value = reals.column(key.varId) ?: continue
            val point = value.rational
            if (point == null) irrational.add(coeff to value) else rational += coeff * point
        }
        return reals.sum(rational, irrational)
    }

    companion object {
        fun constant(value: BigFraction, isReal: Boolean): AffineForm = AffineForm(emptyMap(), value, isReal)
        fun single(key: VarKey): AffineForm = AffineForm(mapOf(key to BigFraction.ONE), BigFraction.ZERO, key.isReal)
        fun singleInt(varId: Int): AffineForm = single(VarKey(varId, isReal = false))
        fun singleReal(varId: Int): AffineForm = single(VarKey(varId, isReal = true))
    }
}

internal fun MutableMap<VarKey, BigFraction>.addTerm(key: VarKey, coefficient: BigFraction) {
    val sum = (this[key] ?: BigFraction.ZERO) + coefficient
    if (sum == BigFraction.ZERO) remove(key) else this[key] = sum
}
