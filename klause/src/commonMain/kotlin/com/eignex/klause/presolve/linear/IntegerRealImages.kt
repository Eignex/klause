package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.withStorage
import com.eignex.klause.lowering.productBounds
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.siftHeapDown
import com.eignex.klause.util.siftHeapUp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Only exact definitions place their real output on an integer lattice. With slack, products of
// the associated integers can guide local search but never constrain a real coordinate.
internal fun Problem.withIntegerRealImages(control: ExecutionControl): Problem? {
    if (numIntVars == 0 || numRealVars == 0 || control()) return null
    return ScanMeter(control).use { scan ->
        // An unrelated finite component must not change ownership of a purely real formula.
        val linked = factors.any {
            if (!scan.visit(1)) return null
            it is Linear && it.definesRealImage() && it.vars.isNotEmpty() && it.realVars.isNotEmpty()
        }
        if (!linked) return null
        if (semantics.relaxesFeasibility && factors.none {
                if (!scan.visit(1)) return null
                it is Product && !it.isInteger
            }
        ) return null
        for (i in 0 until numIntVars) {
            if (!scan.visit(1) || !intBounds.hasLower(i) || !intBounds.hasUpper(i)) return null
        }
        try {
            IntegerRealImages(this, scan).project()?.takeIf { scan.check() }
        } catch (_: ImageInterrupted) {
            null
        }
    }
}

private fun Linear.definesRealImage(): Boolean =
    singleOp == LinearOp.EQ && isUnconditional && boolLits.isEmpty() && realConstants != null

private class ImageInterrupted : RuntimeException()

private class IntegerRealImages(private val source: Problem, private val scan: ScanMeter) {
    private class Image(val terms: Map<Int, BigFraction>, val constant: BigFraction = BigFraction.ZERO) {
        val singleTerm get() = if (constant.isZero) terms.entries.singleOrNull() else null
    }

    private val topoRank = IntArray(source.numRealVars) { -1 }
    private var nextRank = 0
    private val fixedValues = arrayOfNulls<BigFraction>(source.numRealVars)
    private val definingLinearFactor = IntArray(source.numRealVars) { -1 }
    private val definingUnknownPos = IntArray(source.numRealVars) { -1 }
    private val productDefImages = arrayOfNulls<Image>(source.numRealVars)
    private val isDefiningRow = BooleanArray(source.numFactors)
    private val waiting = arrayOfNulls<IntArrayList>(source.numRealVars)
    private val remaining = IntArray(source.numFactors)
    private val ready = IntArrayList()
    private val productImages = HashMap<Int, Image>()
    private val products = HashMap<Int, Product>()
    private val memberships = HashMap<Int, RealFiniteDomain>()
    private val domains = ArrayList<IntDomain>()
    private var extraReals = 0

    private fun isDefined(id: Int): Boolean = topoRank[id] >= 0

    private fun visit(units: Long = 1) {
        if (!scan.visit(units)) throw ImageInterrupted()
    }

    fun project(): Problem? {
        for (id in 0 until source.numRealVars) {
            visit()
            if (source.realLower[id] == source.realUpper[id]) {
                BigFraction.ofDouble(source.realLower[id])?.let {
                    fixedValues[id] = it
                    topoRank[id] = nextRank++
                }
            }
        }
        for ((index, factor) in source.factors.withIndex()) {
            visit()
            when {
                factor is RealFiniteDomain -> memberships[factor.variable] = factor
                factor is Linear && factor.definesRealImage() -> {
                    for (id in factor.realVars) await(index, id)
                    if (remaining[index] == 1) ready.add(index)
                }
                factor is Product && (factor.isReal || (factor.isMixed && source.semantics.relaxesFeasibility)) -> {
                    if (factor.isReal) await(index, factor.a)
                    await(index, factor.b)
                    if (remaining[index] == 0) ready.add(index)
                }
            }
        }
        var cursor = 0
        while (cursor < ready.size) {
            visit()
            val index = ready[cursor++]
            when (val factor = source.factors[index]) {
                is Linear -> {
                    var unknownPos = -1
                    for (i in factor.realVars.indices) {
                        visit()
                        if (!isDefined(factor.realVars[i])) {
                            unknownPos = i
                            break
                        }
                    }
                    if (unknownPos < 0 || !canDefineLinear(factor, unknownPos)) continue
                    val id = factor.realVars[unknownPos]
                    definingLinearFactor[id] = index
                    definingUnknownPos[id] = unknownPos
                    isDefiningRow[index] = true
                    record(id)
                }
                is Product -> {
                    val image = multiply(index, factor) ?: continue
                    productImages[index] = image
                    if (!isDefined(factor.result)) {
                        productDefImages[factor.result] = image
                        record(factor.result)
                    }
                }
            }
        }
        if (source.semantics.relaxesFeasibility && products.isEmpty()) return null
        return materialize()
    }

    private fun await(index: Int, id: Int) {
        visit()
        if (isDefined(id)) return
        (waiting[id] ?: IntArrayList().also { waiting[id] = it }).add(index)
        remaining[index]++
    }

    private fun record(id: Int) {
        topoRank[id] = nextRank++
        waiting[id]?.forEach { index ->
            visit()
            val needed = if (source.factors[index] is Linear) 1 else 0
            if (--remaining[index] == needed) ready.add(index)
        }
    }

    private fun canDefineLinear(row: Linear, unknownPos: Int): Boolean {
        val values = row.realConstants ?: return false
        if (row.boolLits.isNotEmpty() || row.realVars.isEmpty()) return false
        visit(values.sourceSize.toLong())
        if (BigFraction.ofDouble(values.bound) == null) return false
        for (i in row.vars.indices) {
            visit()
            if (values.intCoefficients.exactAt(i) == null) return false
        }
        for (i in row.realVars.indices) {
            visit()
            val coefficient = values.realCoefficients.exactAt(i) ?: return false
            if (i == unknownPos) {
                if (coefficient.isZero) return false
            } else if (!coefficient.isZero && !isDefined(row.realVars[i])) {
                return false
            }
        }
        return true
    }

    // Form the integer residual of a whole comparison by backward accumulation on the definition DAG,
    // so shared prefixes and chains expand on demand in linear time instead of quadratically per prefix.
    private fun substitute(row: Linear): Image? {
        val values = row.realConstants ?: return null
        if (row.boolLits.isNotEmpty() || row.realVars.isEmpty()) return null
        visit(values.sourceSize.toLong())
        val intTerms = linkedMapOf<Int, BigFraction>()
        val realTerms = hashMapOf<Int, BigFraction>()
        val constant = BigFraction.ofDouble(values.bound)?.negated() ?: return null
        for (i in row.vars.indices) {
            visit()
            val coefficient = values.intCoefficients.exactAt(i) ?: return null
            if (!coefficient.isZero) intTerms[row.vars[i]] = (intTerms[row.vars[i]] ?: BigFraction.ZERO) + coefficient
        }
        for (i in row.realVars.indices) {
            visit()
            val id = row.realVars[i]
            val coefficient = values.realCoefficients.exactAt(i) ?: return null
            if (!coefficient.isZero) {
                if (!isDefined(id)) return null
                realTerms[id] = (realTerms[id] ?: BigFraction.ZERO) + coefficient
            }
        }
        return expand(intTerms, realTerms, constant)
    }

    private fun expandReal(id: Int): Image? {
        if (!isDefined(id)) return null
        fixedValues[id]?.let { return Image(emptyMap(), it) }
        productDefImages[id]?.let { return it }
        return expand(linkedMapOf(), hashMapOf(id to BigFraction.ONE), BigFraction.ZERO)
    }

    private fun expand(
        intTerms: LinkedHashMap<Int, BigFraction>,
        realTerms: MutableMap<Int, BigFraction>,
        initialConstant: BigFraction,
    ): Image? {
        var constant = initialConstant
        val heap = IntArrayList(realTerms.size)
        for ((id, coefficient) in realTerms) {
            visit()
            if (coefficient.isZero) continue
            if (!isDefined(id)) return null
            pushMaxRank(heap, id)
        }
        while (heap.size > 0) {
            visit()
            val id = popMaxRank(heap)
            val alpha = realTerms.remove(id) ?: continue
            if (alpha.isZero) continue
            val delta = accumulateDefinition(id, alpha, intTerms, realTerms, heap) ?: return null
            constant += delta
        }
        val terms = linkedMapOf<Int, BigFraction>()
        for ((v, c) in intTerms) {
            visit()
            if (!c.isZero) terms[v] = c
        }
        return Image(terms, constant)
    }

    private fun accumulateDefinition(
        id: Int,
        alpha: BigFraction,
        intTerms: LinkedHashMap<Int, BigFraction>,
        realTerms: MutableMap<Int, BigFraction>,
        heap: IntArrayList,
    ): BigFraction? {
        fixedValues[id]?.let { return alpha * it }
        productDefImages[id]?.let { prodImage ->
            for ((v, c) in prodImage.terms) {
                visit()
                intTerms[v] = (intTerms[v] ?: BigFraction.ZERO) + alpha * c
            }
            return alpha * prodImage.constant
        }
        val factorIndex = definingLinearFactor[id]
        if (factorIndex < 0) return null
        val row = source.factors[factorIndex] as Linear
        val values = row.realConstants ?: return null
        val unknownPos = definingUnknownPos[id]
        val pivotCoeff = values.realCoefficients.exactAt(unknownPos) ?: return null
        if (pivotCoeff.isZero) return null
        val bound = BigFraction.ofDouble(values.bound) ?: return null
        val ratio = alpha * pivotCoeff.reciprocal()
        val negRatio = ratio.negated()
        for (i in row.vars.indices) {
            visit()
            val c = values.intCoefficients.exactAt(i) ?: return null
            if (!c.isZero) intTerms[row.vars[i]] = (intTerms[row.vars[i]] ?: BigFraction.ZERO) + negRatio * c
        }
        for (i in row.realVars.indices) {
            if (i == unknownPos) continue
            visit()
            val c = values.realCoefficients.exactAt(i) ?: return null
            if (c.isZero) continue
            val other = row.realVars[i]
            if (!isDefined(other)) return null
            val prev = realTerms[other]
            if (prev == null) {
                realTerms[other] = negRatio * c
                pushMaxRank(heap, other)
            } else {
                realTerms[other] = prev + negRatio * c
            }
        }
        return ratio * bound
    }

    private fun pushMaxRank(heap: IntArrayList, id: Int) {
        val pos = heap.size
        heap.add(id)
        siftHeapUp(
            pos,
            precedes = { a, b -> topoRank[heap[a]] > topoRank[heap[b]] },
            swap = { a, b ->
                val t = heap[a]
                heap[a] = heap[b]
                heap[b] = t
            },
        )
    }

    private fun popMaxRank(heap: IntArrayList): Int {
        val top = heap[0]
        val last = heap.size - 1
        heap[0] = heap[last]
        heap.truncateTo(last)
        if (last > 0) {
            siftHeapDown(
                0,
                last,
                precedes = { a, b -> topoRank[heap[a]] > topoRank[heap[b]] },
                swap = { a, b ->
                    val t = heap[a]
                    heap[a] = heap[b]
                    heap[b] = t
                },
            )
        }
        return top
    }

    private fun scaled(image: Image, scale: BigFraction): Image {
        val terms = linkedMapOf<Int, BigFraction>()
        for ((id, coefficient) in image.terms) {
            visit()
            if (!coefficient.isZero && !scale.isZero) terms[id] = coefficient * scale
        }
        return Image(terms, image.constant * scale)
    }

    private fun domain(id: Int): IntDomain? =
        if (id < source.numIntVars) {
            source.declaredIntDomains.boundedFiniteDomain(id)?.withStorage(source.settings.storage)
        } else {
            domains[id - source.numIntVars]
        }

    private fun multiply(index: Int, product: Product): Image? {
        val left = if (product.isMixed) Image(mapOf(product.intOperand to BigFraction.ONE))
        else expandReal(product.a) ?: return null
        val right = expandReal(product.b) ?: return null
        if (left.terms.isEmpty()) return scaled(right, left.constant)
        if (right.terms.isEmpty()) return scaled(left, right.constant)
        val a = left.singleTerm ?: return null
        val b = right.singleTerm ?: return null
        val leftDomain = domain(a.key) ?: return null
        val rightDomain = domain(b.key) ?: return null
        val bounds = productBounds(leftDomain, rightDomain) ?: return null
        val id = source.numIntVars + domains.size
        domains.add(bounds)
        products[index] = Product(a.key, b.key, id)
        return Image(mapOf(id to a.value * b.value))
    }

    private fun materialize(): Problem? {
        val factors = ArrayList<Factor>(source.numFactors)
        val implied = IntArrayList()
        var changed = false
        for ((index, factor) in source.factors.withIndex()) {
            visit()
            val before = factors.size
            when {
                source.semantics.relaxesFeasibility -> {
                    products[index]?.let(factors::add)
                    factors.add(factor)
                }
                factor is Linear -> projectRow(index, factor, factors)
                factor is Product && factor.isReal -> projectProduct(index, factor, factors)
                else -> factors.add(factor)
            }
            if (before + 1 != factors.size || factors[before] !== factor) changed = true
            if (source.impliedFactorMask?.get(index) == true) {
                for (id in before until factors.size) implied.add(id)
            }
        }
        if (!changed) return null
        val mask = if (implied.isEmpty()) null else BooleanArray(factors.size).also { m ->
            implied.forEach { m[it] = true }
        }
        if (domains.isEmpty() && extraReals == 0) return source.withFactors(factors.toTypedArray(), mask)
        visit(source.numIntVars.toLong() + source.numRealVars)
        val existingDomains = Array(source.numIntVars) { id ->
            source.declaredIntDomains.boundedFiniteDomain(id)?.withStorage(source.settings.storage) ?: return null
        }
        return Problem(
            source.numBoolVars, source.numIntVars + domains.size, existingDomains + domains,
            factors.toTypedArray(), mask, source.hasSymmetryBreaking, source.numRealVars + extraReals,
            source.realLower + DoubleArray(extraReals) { Double.NEGATIVE_INFINITY },
            source.realUpper + DoubleArray(extraReals) { Double.POSITIVE_INFINITY },
            settings = source.settings, semantics = source.semantics,
        )
    }

    private fun projectRow(index: Int, row: Linear, factors: MutableList<Factor>) {
        if (isDefiningRow[index]) {
            factors.add(row)
            return
        }
        val residual = substitute(row)
        // The equalities used as premises must keep defining their original real coordinates.
        if (residual == null || (row.isUnconditional && row.op == LinearOp.EQ)) factors.add(row)
        if (residual == null || (row.isUnconditional && row.op == LinearOp.EQ &&
                residual.terms.isEmpty() && residual.constant.isZero)
        ) return
        visit(residual.terms.size.toLong())
        factors.add(
            Linear.exact(
                residual.terms.keys.map { Term.ofIntVar(it) }.toIntArray(), residual.terms.values.toList(),
                row.op, residual.constant.negated(), row.strict, row.reification, row.activatorLit,
            ),
        )
    }

    private fun projectProduct(index: Int, factor: Product, factors: MutableList<Factor>) {
        products[index]?.let(factors::add)
        val image = productImages[index]
        // A second definition of the result can constrain the product's integer arguments directly.
        if (image != null && productDefImages[factor.result] !== image) {
            val result = checkNotNull(expandReal(factor.result))
            visit(image.terms.size.toLong())
            val terms = image.terms.toMutableMap()
            for ((id, value) in result.terms) {
                visit()
                terms[id] = (terms[id] ?: BigFraction.ZERO) - value
            }
            factors.add(
                Linear.exact(
                    terms.keys.map { Term.ofIntVar(it) }.toIntArray(), terms.values.toList(),
                    LinearOp.EQ, result.constant - image.constant,
                ),
            )
        }
        val choices = factor.finiteChoices
        val before = factors.size
        when {
            choices?.hasGuards == true -> factors.add(factor)
            image != null -> {
                visit(image.terms.size.toLong())
                factors.add(
                    Linear.exact(
                        image.terms.keys.map { Term.ofIntVar(it) }.toIntArray() + Term.ofRealVar(factor.result),
                        image.terms.values + BigFraction.MINUS_ONE, LinearOp.EQ, image.constant.negated(),
                    ),
                )
            }
            else -> projectMixed(factor, factors)
        }
        // A product can state a membership by itself. Keep that condition when replacing its equation.
        if (choices != null && factors[before] !== factor) {
            val membership = memberships[choices.operand]
            visit(choices.size.toLong())
            if (membership == null || membership.size != choices.size ||
                (0 until choices.size).any { membership.valueAt(it) != choices.valueAt(it) }
            ) {
                factors.add(RealFiniteDomain(choices.operand, DoubleArray(choices.size, choices::valueAt)))
            }
        }
    }

    private fun projectMixed(factor: Product, factors: MutableList<Factor>) {
        val left = if (isDefined(factor.a)) expandReal(factor.a)?.singleTerm else null
        val term = left ?: if (isDefined(factor.b)) expandReal(factor.b)?.singleTerm else null
        if (term == null) {
            factors.add(factor)
            return
        }
        val real = if (left != null) factor.b else factor.a
        val result = if (term.value == BigFraction.ONE) factor.result else source.numRealVars + extraReals++
        factors.add(Product.mixed(term.key, real, result))
        if (result != factor.result) {
            factors.add(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(result), Term.ofRealVar(factor.result)),
                    listOf(term.value, BigFraction.MINUS_ONE), LinearOp.EQ, BigFraction.ZERO,
                ),
            )
        }
    }
}
