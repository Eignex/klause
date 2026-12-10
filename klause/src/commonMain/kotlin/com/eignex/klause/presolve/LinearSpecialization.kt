package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Replacement kernels require the whole factor, rather than one of its implied rows.
internal fun Factor.equivalentLinear(visit: () -> Unit = {}): Linear? {
    val row = (linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull() ?: return null
    if (row.activator != LinearRow.ALWAYS) return null
    return row.specializeLinear(true, emptyMap(), visit)
}

internal fun Factor.equivalentPseudoBoolean(): PseudoBoolean? {
    val row = (linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull() ?: return null
    if (!row.isLongUnconditional || (0 until row.size).any { !Term.isBool(row.ref(it)) }) return null
    val op = when (row.relation) {
        LinearOp.LE -> PbOp.LE
        LinearOp.GE -> PbOp.GE
        LinearOp.EQ -> PbOp.EQ
        LinearOp.NE -> return null
    }
    val constants = row.constants as? IntegerConstants ?: return null
    if (!permitsLongPseudoBoolean(constants)) return null
    if (this is PseudoBoolean) return this
    return PseudoBoolean(
        LongArray(row.size) { row.coeff(it) },
        IntArray(row.size) { Term.lit(row.ref(it)) },
        op,
        row.bound,
    )
}

internal fun LinearRow.specializeLinear(truth: Boolean, fixed: Map<Int, Boolean>, visit: () -> Unit = {}): Linear? {
    val op = if (truth) relation else relation.complemented()
    if (truth && this is Linear) return this
    if (fixed.isEmpty() && (0 until size).any {
            visit()
            Term.isBool(ref(it))
        }) return null
    val isStrict = if (truth) strict else !strict
    val variables = ArrayList<Int>()
    return when (val c = constants) {
        is IntegralConstants -> {
            var rhs = c.exactBound
            val coefficients = ArrayList<BigInt>()
            for (k in 0 until size) {
                visit()
                val reference = ref(k)
                if (Term.isBool(reference)) {
                    val literal = Term.lit(reference)
                    val value = fixed[Lit.variable(literal)] ?: return null
                    if (value == Lit.isPositive(literal)) rhs -= c.exactCoeff(k)
                } else {
                    if (!Term.isInt(reference)) return null
                    variables.add(Term.intVar(reference))
                    coefficients.add(c.exactCoeff(k))
                }
            }
            if (variables.isEmpty()) return null
            if (isStrict && op == LinearOp.LE) rhs -= BIG_ONE
            if (isStrict && op == LinearOp.GE) rhs += BIG_ONE
            integralLinear(variables.toIntArray(), coefficients.toTypedArray(), op, rhs, visit)
        }

        is RealConstants -> {
            val intCoefficients = ArrayList<Double>()
            val reals = ArrayList<Int>()
            val realCoefficients = ArrayList<Double>()
            var exactRhs = BigFraction.ofDouble(c.bound) ?: return null
            for (k in 0 until size) {
                visit()
                val reference = ref(k)
                val coefficients = c.coefficientsAt(k)
                val term = c.localIndex(k)
                val start = coefficients.sourceStart(term)
                val end = coefficients.sourceStart(term + 1)
                when {
                    Term.isBool(reference) -> {
                        val literal = Term.lit(reference)
                        val value = fixed[Lit.variable(literal)] ?: return null
                        if (value == Lit.isPositive(literal)) {
                            exactRhs -= c.exactCoeff(k) ?: return null
                        }
                    }

                    Term.isInt(reference) -> {
                        for (position in start until end) {
                            if (position != start) visit()
                            variables.add(Term.intVar(reference))
                            intCoefficients.add(coefficients.sourceAt(position))
                        }
                    }

                    else -> {
                        for (position in start until end) {
                            if (position != start) visit()
                            reals.add(Term.realVar(reference))
                            realCoefficients.add(coefficients.sourceAt(position))
                        }
                    }
                }
            }
            if (reals.isEmpty()) return null
            val rhs = exactRhs.toDouble()
            if (BigFraction.ofDouble(rhs) != exactRhs) return null
            Linear(
                variables.toIntArray(),
                intCoefficients.toDoubleArray(),
                reals.toIntArray(),
                realCoefficients.toDoubleArray(),
                op,
                rhs,
                isStrict,
            )
        }
    }
}

internal fun integralLinear(
    vars: IntArray,
    coefficients: Array<BigInt>,
    op: LinearOp,
    bound: BigInt,
    visit: () -> Unit = {},
): Linear {
    val terms = LinkedHashMap<Int, BigInt>()
    for (k in vars.indices) {
        visit()
        terms[vars[k]] = (terms[vars[k]] ?: BIG_ZERO) + coefficients[k]
    }
    val negate = op == LinearOp.GE
    val normalized = terms.values.map {
        visit()
        if (negate) -it else it
    }.toTypedArray()
    val rhs = if (negate) -bound else bound
    val relation = if (negate) LinearOp.LE else op
    val variables = terms.keys.toIntArray()
    return if (rhs.fitsLong() && normalized.all {
            visit()
            it.fitsLong()
        }) {
        Linear(LongArray(normalized.size) {
            visit()
            normalized[it].toLongExact()
        }, variables, relation, rhs.toLongExact())
    } else {
        Linear(variables, normalized, relation, rhs)
    }
}
