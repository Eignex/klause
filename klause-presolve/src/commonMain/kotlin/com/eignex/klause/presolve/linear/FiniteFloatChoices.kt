package com.eignex.klause.presolve.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ProductChoices
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

// Infers finite real choices from constant real selections, exact integer-to-real images, and
// disjunctions of reified real equalities, then annotates real products under the caller's stop
// control. Intersections run in O(n log n) over sorted arrays without modifying the source problem.
// A choice names a nominal member, and a product scales whatever slack separates its operand from that member. Under a
// positive feasibility tolerance the substituted model can therefore lose source points. Only a witness-only engine may
// ask for [nominalOperands], and the finite pipeline withholds every refutation and bound drawn from that view.
@InternalKlauseApi
fun Problem.withFiniteFloatChoices(
    control: ExecutionControl,
    choiceLimit: Int = DEFAULT_FLOAT_CHOICE_LIMIT,
    nominalOperands: Boolean = false,
): Problem? {
    if (numRealVars == 0 || semantics.effective.format != SourceFormat.FLATZINC ||
        (semantics.relaxesFeasibility && !nominalOperands) || control()
    ) return null
    return ScanMeter(control).use { scan ->
        try {
            FiniteFloatChoices(this, scan, choiceLimit).infer()?.takeIf { scan.check() }
        } catch (_: FiniteFloatChoiceInterrupted) {
            null
        }
    }
}

private class FiniteFloatChoiceInterrupted : RuntimeException()

// Whether this private view multiplies nominal members in place of authored operands that carry slack.
@InternalKlauseApi
fun Problem.hasNominalFloatOperands(): Boolean = semantics.relaxesFeasibility &&
    semantics.effective.format == SourceFormat.FLATZINC &&
    factors.any { it is Product && (it.isMixed || it.finiteChoices != null) }

@Suppress("TooManyFunctions")
private class FiniteFloatChoices(
    private val source: Problem,
    private val scan: ScanMeter,
    private val choiceLimit: Int,
) {
    private val relaxesFeasibility = source.semantics.relaxesFeasibility
    private val choices = HashMap<Int, DoubleArray>()
    private val existingDomains = HashMap<Int, MutableList<RealFiniteDomain>>()
    private val productChoices = HashMap<Int, ProductChoices>()
    private val integerFloatSources = HashMap<Int, Int>()
    private val lowerImplied = HashMap<Int, Pair<Int, Double>>()
    private val upperImplied = HashMap<Int, Pair<Int, Double>>()
    private val directEqImplied = HashMap<Int, Pair<Int, Double>>()
    private val impliedBy = MutableIntObjectMap<IntArrayList>()
    private val implies = MutableIntObjectMap<IntArrayList>()

    private fun visit(units: Long = 1L) {
        if (!scan.visit(units)) throw FiniteFloatChoiceInterrupted()
    }

    private fun checkBudget(units: Long) {
        if (!scan.visit(maxOf(1L, units)) || !scan.check()) throw FiniteFloatChoiceInterrupted()
    }

    fun infer(): Problem? {
        collectPrimarySources()
        collectDisjunctiveChoices()
        return materialize()
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun collectPrimarySources() {
        for (factor in source.factors) {
            visit()
            when (factor) {
                is RealFiniteDomain -> {
                    val values = factor.values
                    existingDomains.getOrPut(factor.variable) { ArrayList(2) }.add(factor)
                    recordChoices(factor.variable, values)
                }

                is Element -> if (factor.isReal && !factor.arrIsVars) {
                    val values = factor.realConstants
                    if (values.isNotEmpty()) recordChoices(factor.result, values)
                }

                is Linear -> inspectLinear(factor)

                is Clause -> if (factor.literals.size == 2) {
                    val a = factor.literals[0]
                    val b = factor.literals[1]
                    recordImplication(Lit.negate(a), b)
                    recordImplication(Lit.negate(b), a)
                }
            }
        }
    }

    private fun recordImplication(from: Int, to: Int) {
        impliedBy.getOrPut(to) { IntArrayList(2) }.add(from)
        implies.getOrPut(from) { IntArrayList(2) }.add(to)
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun inspectLinear(factor: Linear) {
        val constants = factor.realConstants ?: return
        if (factor.boolLits.isNotEmpty() || factor.realVars.size != 1 || factor.strict) return
        val realVar = factor.realVars[0]
        val realCoeff = constants.realCoefficients.exactAt(0) ?: return
        if (factor.isUnconditional && factor.vars.size == 1 && factor.singleOp == LinearOp.EQ) {
            val intCoeff = constants.intCoefficients.exactAt(0) ?: return
            if (constants.bound == 0.0 && !intCoeff.isZero && (intCoeff + realCoeff).isZero) {
                val isDirectFlatZincInt2Float = source.semantics.effective.format == SourceFormat.FLATZINC &&
                    intCoeff == BigFraction.ONE && realCoeff == BigFraction.MINUS_ONE
                recordIntToFloat(factor.vars[0], realVar, isDirectFlatZincInt2Float)
            }
            return
        }
        if (factor.vars.isNotEmpty() || factor.isUnconditional) return
        val bound = constants.bound
        val positiveUnit = realCoeff == BigFraction.ONE
        val negativeUnit = realCoeff == BigFraction.MINUS_ONE
        if (!bound.isFinite() || (!positiveUnit && !negativeUnit)) return
        val value = canonicalDouble(if (positiveUnit) bound else -bound)
        val lit = factor.activatorLit
        when (factor.singleOp) {
            LinearOp.EQ -> directEqImplied[lit] = realVar to value
            LinearOp.LE -> if (positiveUnit) {
                upperImplied[lit] = realVar to value
            } else {
                lowerImplied[lit] = realVar to value
            }
            LinearOp.GE -> if (positiveUnit) {
                lowerImplied[lit] = realVar to value
            } else {
                upperImplied[lit] = realVar to value
            }
            else -> Unit
        }
    }

    private fun recordIntToFloat(intVar: Int, realVar: Int, isDirectFlatZincInt2Float: Boolean) {
        if (relaxesFeasibility) {
            // Only direct FlatZinc int2float conversions substitute an integer operand under positive slack;
            // general scaled rows (e.g. 1e-8 * (n - x) = 0) admit slack scaled by their coefficients.
            if (isDirectFlatZincInt2Float) integerFloatSources[realVar] = intVar
            return
        }
        if (!source.intBounds.hasLower(intVar) || !source.intBounds.hasUpper(intVar)) return
        val domain = source.finiteIntDomain(intVar)
        if (domain.min < -MAX_EXACT_INTEGER || domain.max > MAX_EXACT_INTEGER) return
        val values = domain.spanOrNull(choiceLimit.toLong()) ?: return
        val image = DoubleArray(values.size) { index ->
            visit()
            values.valueAt(index).toDouble()
        }
        recordChoices(realVar, image)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun collectDisjunctiveChoices() {
        if (directEqImplied.isEmpty() && (lowerImplied.isEmpty() || upperImplied.isEmpty())) return
        val litImpliesEq = HashMap<Int, Pair<Int, Double>>()
        val queue = IntArrayList()
        for ((lit, target) in directEqImplied) {
            visit()
            if (litImpliesEq.put(lit, target) == null) queue.add(lit)
        }
        // A Tseitin conjunction `eq -> le` and `eq -> ge` on the same `(realVar, value)` proves `eq -> x == value`.
        if (lowerImplied.isNotEmpty() && upperImplied.isNotEmpty()) {
            implies.forEach { lit, targets ->
                visit()
                if (lit in litImpliesEq) return@forEach
                var lowTarget: Pair<Int, Double>? = null
                for (i in 0 until targets.size) {
                    visit()
                    val t = targets[i]
                    val lo = lowerImplied[t]
                    if (lo != null) lowTarget = lo
                }
                val match = lowTarget ?: return@forEach
                for (i in 0 until targets.size) {
                    visit()
                    val hi = upperImplied[targets[i]]
                    if (hi != null && hi.first == match.first && hi.second == match.second) {
                        litImpliesEq[lit] = match
                        queue.add(lit)
                        break
                    }
                }
            }
        }
        if (queue.isEmpty()) return
        var head = 0
        while (head < queue.size) {
            visit()
            val cur = queue[head++]
            val target = litImpliesEq.getValue(cur)
            val parents = impliedBy[cur] ?: continue
            for (i in 0 until parents.size) {
                visit()
                val parent = parents[i]
                if (parent !in litImpliesEq) {
                    litImpliesEq[parent] = target
                    queue.add(parent)
                }
            }
        }
        for (factor in source.factors) {
            visit()
            if (factor !is Clause || factor.literals.isEmpty()) continue
            val first = litImpliesEq[factor.literals[0]] ?: continue
            val variable = first.first
            var allSame = true
            val values = DoubleArray(factor.literals.size)
            values[0] = first.second
            for (i in 1 until factor.literals.size) {
                visit()
                val entry = litImpliesEq[factor.literals[i]]
                if (entry == null || entry.first != variable) {
                    allSame = false
                    break
                }
                values[i] = entry.second
            }
            if (allSame) recordChoices(variable, values)
        }
    }

    private fun recordChoices(variable: Int, rawValues: DoubleArray) {
        val sorted = sortedDistinct(rawValues)
        val existing = choices[variable]
        choices[variable] = when {
            existing == null -> sorted
            // Under positive feasibility tolerance, distinct nominal sets can still overlap within tolerance bands.
            // Keep the smaller source set without intersecting away tolerance-feasible points.
            relaxesFeasibility -> if (sorted.size < existing.size) sorted else existing
            else -> intersectSorted(existing, sorted)
        }
    }

    private fun sortedDistinct(values: DoubleArray): DoubleArray {
        if (values.isEmpty()) return DoubleArray(0)
        checkBudget(values.size.toLong())
        val copy = DoubleArray(values.size) { canonicalDouble(values[it]) }
        copy.sort()
        var unique = 1
        for (i in 1 until copy.size) {
            visit()
            if (copy[i] != copy[unique - 1]) copy[unique++] = copy[i]
        }
        return if (unique == copy.size) copy else copy.copyOf(unique)
    }

    private fun intersectSorted(left: DoubleArray, right: DoubleArray): DoubleArray {
        val out = DoubleArray(minOf(left.size, right.size))
        var i = 0
        var j = 0
        var k = 0
        while (i < left.size && j < right.size) {
            visit()
            val a = left[i]
            val b = right[j]
            when {
                a < b -> i++
                a > b -> j++
                else -> {
                    out[k++] = a
                    i++
                    j++
                }
            }
        }
        return if (k == out.size) out else out.copyOf(k)
    }

    private fun operandChoices(variable: Int): DoubleArray? {
        val lo = source.realLower[variable]
        val hi = source.realUpper[variable]
        if (lo.isFinite() && lo == hi) return doubleArrayOf(canonicalDouble(lo))
        return choices[variable]
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun materialize(): Problem? {
        val factors = ArrayList<Factor>(source.numFactors + choices.size)
        val implied = IntArrayList()
        var changed = false
        for ((index, factor) in source.factors.withIndex()) {
            visit()
            val before = factors.size
            val replacement = if (factor is Product && factor.isReal && factor.finiteChoices == null) {
                upgradeProduct(factor)
            } else {
                factor
            }
            if (replacement !== factor) changed = true
            factors.add(replacement)
            if (source.impliedFactorMask?.get(index) == true) {
                for (id in before until factors.size) implied.add(id)
            }
        }
        for ((variable, values) in choices) {
            visit()
            val priors = existingDomains[variable]
            if (priors != null && priors.any { prior -> sameValues(prior, values) }) continue
            checkBudget(values.size.toLong())
            factors.add(RealFiniteDomain(variable, values))
            implied.add(factors.size - 1)
            changed = true
        }
        if (!changed) return null
        val mask = if (implied.isEmpty()) null else BooleanArray(factors.size).also { flags ->
            implied.forEach { flags[it] = true }
        }
        return source.withFactors(factors.toTypedArray(), mask)
    }

    private fun sameValues(prior: RealFiniteDomain, values: DoubleArray): Boolean {
        if (prior.size != values.size) return false
        for (index in values.indices) {
            visit()
            if (prior.valueAt(index) != values[index]) return false
        }
        return true
    }

    private fun upgradeProduct(factor: Product): Product {
        if (relaxesFeasibility) {
            val first = integerFloatSources[factor.a]
            val integer = first ?: if (factor.quotientTolerance) null else integerFloatSources[factor.b]
            if (integer != null) {
                val real = if (first != null) factor.b else factor.a
                return Product.mixed(integer, real, factor.result)
            }
        }
        val aValues = operandChoices(factor.a)
        val bValues = operandChoices(factor.b)
        val selectA = aValues != null && (bValues == null || aValues.size <= bValues.size)
        val values = if (selectA) aValues else bValues ?: return factor
        val selected = if (selectA) factor.a else factor.b
        val cached = productChoices[selected]
        if (cached != null) return Product.real(factor.a, factor.b, factor.result, cached, factor.quotientTolerance)
        checkBudget(values.size.toLong())
        val created = ProductChoices.fromSortedDistinct(selected, values)
        productChoices[selected] = created
        return Product.real(factor.a, factor.b, factor.result, created, factor.quotientTolerance)
    }

    private fun canonicalDouble(value: Double): Double = if (value == 0.0) 0.0 else value
}
