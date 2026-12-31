package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.definedOrNull
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.IdentityKey
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.graph.postOrder
import com.eignex.util.numbers.BigFraction

// Makes the equalities of a [formula] exact at a proposed point.
//
// A relaxed point is rational, so it misses every row over the result of a function. Each equality is solved for one
// coordinate that no equality solved after it reads, so that a later step leaves the earlier ones exact.
//
// Equalities that each share all their coordinates with others form a cycle, which has no such order. They keep the
// values of the proposal, which are exact where the cycle is linear with a rational solution. A coordinate can also
// leave its bounds. Neither is repaired here: the caller checks the point against the whole source, so the cost is
// one candidate and never a wrong one.
internal class TranscendentalEqualityOrder(
    private val formula: TranscendentalFormula,
    private val arithmetic: ExactRealArithmetic,
) {
    private class Step(val equality: TranscendentalFormula.Atom, val id: Int)

    // The coordinates an expression reads: those it is linear in, with their factors, and those it reads otherwise.
    private class CoordinateUse(val factors: Map<Int, BigFraction>, val others: Set<Int>) {
        val ids: Set<Int> get() = factors.keys + others
        fun factorOf(id: Int): BigFraction? = if (id in others) null else factors[id]
    }

    private val step = { arithmetic.transcendental.step() }
    private val expressionUses = HashMap<IdentityKey, CoordinateUse>()
    private val equalityUses = HashMap<IdentityKey, CoordinateUse>()

    // Whether [repairTranscendentalCandidate] cannot solve some equality, being a row or under a condition.
    private val holdsRows: Boolean by lazy(LazyThreadSafetyMode.NONE) {
        val required = formula.requiredEqualities(step).mapTo(HashSet()) { IdentityKey(it) }
        var found = false
        visitTranscendental(formula, step) { node ->
            if (node is TranscendentalFormula.Atom && node.relation == PolynomialRelation.EQ) {
                val isRepaired = IdentityKey(node) in required && (node.left.isAssigned() || node.right.isAssigned())
                found = found || !isRepaired
            }
        }
        found
    }

    private class Bounds(val lower: Map<Int, BigFraction>, val upper: Map<Int, BigFraction>)

    private val bounds: Bounds by lazy(LazyThreadSafetyMode.NONE) { readBounds() }

    // The point with its equalities solved under the values [bools], or null when none can be.
    fun solve(
        proposal: List<ExactRealValue>,
        bools: BooleanArray,
        integers: Set<Int>,
        pins: PolynomialCondition,
    ): List<ExactRealValue>? {
        if (!holdsRows) return null
        val order = orderOf(equalitiesUnder(bools), integers, pins, proposal)
        if (order.isEmpty()) return null
        val values = proposal.toMutableList()
        for (next in order.asReversed()) {
            values[next.id] = definedOrNull { solve(next, values, bools) } ?: return null
        }
        return values
    }

    // The equalities that the formula needs to be true beside [bools].
    private fun equalitiesUnder(bools: BooleanArray): List<TranscendentalFormula.Atom> {
        val equalities = ArrayList<TranscendentalFormula.Atom>()
        val pending = ArrayDeque<TranscendentalFormula>()
        val visited = HashSet<IdentityKey>()
        pending.addLast(formula)
        while (pending.isNotEmpty()) {
            step()
            val node = pending.removeLast()
            if (!visited.add(IdentityKey(node))) continue
            when (node) {
                is TranscendentalFormula.Atom -> if (node.relation == PolynomialRelation.EQ) equalities.add(node)
                is TranscendentalFormula.And -> pending.addAll(node.operands)
                is TranscendentalFormula.Or -> {
                    val open = node.operands.filter { truthOf(it, bools) != false }
                    if (open.size == 1) pending.addLast(open.single())
                }
                is TranscendentalFormula.Conditional -> when (truthOf(node.condition, bools)) {
                    true -> pending.addLast(node.whenTrue)
                    false -> pending.addLast(node.whenFalse)
                    null -> Unit
                }
                else -> Unit
            }
        }
        return equalities
    }

    // The truth of a Boolean literal or constant, and null for any other formula.
    private fun truthOf(formula: TranscendentalFormula, bools: BooleanArray): Boolean? {
        var node = formula
        var isNegated = false
        while (node is TranscendentalFormula.Not) {
            node = node.operand
            isNegated = !isNegated
        }
        val truth = when (node) {
            is TranscendentalFormula.Constant -> node.value
            is TranscendentalFormula.BooleanVariable -> bools[node.id.index]
            else -> return null
        }
        return truth != isNegated
    }

    // The steps from the last to the first. Taking an equality away with a coordinate that no other open one reads can
    // leave another such coordinate behind.
    private fun orderOf(
        equalities: List<TranscendentalFormula.Atom>,
        integers: Set<Int>,
        pins: PolynomialCondition,
        proposal: List<ExactRealValue>,
    ): List<Step> {
        val readers = LinkedHashMap<Int, LinkedHashSet<Int>>()
        for ((equality, atom) in equalities.withIndex()) {
            for (id in useOf(atom).ids) readers.getOrPut(id) { LinkedHashSet() }.add(equality)
        }
        val queues = List(QUEUES) { IntArrayDeque() }

        // A value on a bound is often one that the solve needs there, as at an optimum, so it is given up last. A
        // coordinate with a single value, or one that must be an integer, is never solved for.
        fun enqueue(id: Int) {
            if (id in integers) return
            val lower = pins.lower[id].tighter(bounds.lower[id], isLower = true)
            val upper = pins.upper[id].tighter(bounds.upper[id], isLower = false)
            if (lower != null && lower == upper) return
            val value = proposal[id].rational
            val isOnBound = value != null && (value == lower || value == upper)
            queues[if (isOnBound) ON_BOUND else 0].addLast(id)
        }
        for ((id, open) in readers) if (open.size == 1) enqueue(id)
        val steps = ArrayList<Step>()
        while (true) {
            step()
            val queue = queues.indexOfFirst { it.isNotEmpty() }
            if (queue < 0) break
            val id = queues[queue].removeFirst()
            val equality = readers.getValue(id).singleOrNull() ?: continue
            val atom = equalities[equality]
            if (useOf(atom).factorOf(id) == null) {
                if (inverted(atom, id) == null) continue
                // The argument of a function is solved for when no result or other linear coordinate is left.
                if (queue % ON_BOUND != INVERTED) {
                    queues[queue + INVERTED].addLast(id)
                    continue
                }
            }
            steps.add(Step(atom, id))
            for (other in useOf(atom).ids) {
                val open = readers.getValue(other)
                open.remove(equality)
                if (open.size == 1) enqueue(other)
            }
        }
        return steps
    }

    private fun solve(next: Step, values: MutableList<ExactRealValue>, bools: BooleanArray): ExactRealValue? {
        val equality = next.equality
        val factor = useOf(equality).factorOf(next.id)
        if (factor != null) return rootOf(equality.left, equality.right, next.id, factor, values, bools)
        val (application, result) = inverted(equality, next.id) ?: return null
        val desired = TranscendentalSourceCheck(arithmetic, values, bools).evaluate(result)
        val argument = inverse(application.function, desired, arithmetic) ?: return null
        val argumentFactor = useOf(application.argument).factorOf(next.id) ?: return null
        val solved = TranscendentalExpression.ExactValue(argument)
        return rootOf(application.argument, solved, next.id, argumentFactor, values, bools)
    }

    // Where `left - right`, with the given factor on the coordinate, is zero.
    private fun rootOf(
        left: TranscendentalExpression,
        right: TranscendentalExpression,
        id: Int,
        factor: BigFraction,
        values: MutableList<ExactRealValue>,
        bools: BooleanArray,
    ): ExactRealValue {
        values[id] = arithmetic.rational(BigFraction.ZERO)
        val check = TranscendentalSourceCheck(arithmetic, values, bools)
        val rest = arithmetic.add(listOf(check.evaluate(right), arithmetic.negate(check.evaluate(left))))
        return arithmetic.multiply(listOf(rest, arithmetic.rational(factor.reciprocal())))
    }

    // The side of the equality that is a function of a term linear in the coordinate, and the side free of it.
    private fun inverted(
        equality: TranscendentalFormula.Atom,
        id: Int,
    ): Pair<TranscendentalExpression.Function, TranscendentalExpression>? {
        val sides = listOf(equality.left to equality.right, equality.right to equality.left)
        for ((side, result) in sides) {
            val application = side as? TranscendentalExpression.Function ?: continue
            if (useOf(application.argument).factorOf(id) != null && id !in useOf(result).ids) {
                return application to result
            }
        }
        return null
    }

    private fun useOf(equality: TranscendentalFormula.Atom): CoordinateUse =
        equalityUses.getOrPut(IdentityKey(equality)) {
            sum(listOf(useOf(equality.left), scaled(useOf(equality.right), BigFraction.MINUS_ONE)))
        }

    private fun useOf(root: TranscendentalExpression): CoordinateUse =
        expressionUses.postOrder(root, { IdentityKey(it) }, step, { node ->
            when (node) {
                is TranscendentalExpression.Sum -> node.operands
                is TranscendentalExpression.Product -> node.operands
                else -> emptyList()
            }
        }) { node, operands ->
            when (node) {
                is TranscendentalExpression.Variable ->
                    CoordinateUse(mapOf(node.id.index to BigFraction.ONE), emptySet())
                is TranscendentalExpression.Sum -> sum(operands)
                is TranscendentalExpression.Product -> product(node, operands)
                else -> CoordinateUse(emptyMap(), readCoordinates(node))
            }
        }

    private fun product(node: TranscendentalExpression.Product, operands: List<CoordinateUse>): CoordinateUse {
        var factor = BigFraction.ONE
        var scaledUse: CoordinateUse? = null
        var isLinear = true
        for ((index, operand) in node.operands.withIndex()) {
            if (operand is TranscendentalExpression.Constant) {
                factor = arithmetic.transcendental.multiply(factor, operand.value.fraction())
            } else {
                isLinear = isLinear && scaledUse == null
                scaledUse = operands[index]
            }
        }
        if (isLinear) return scaledUse?.let { scaled(it, factor) } ?: CoordinateUse(emptyMap(), emptySet())
        return CoordinateUse(emptyMap(), operands.flatMapTo(LinkedHashSet()) { it.ids })
    }

    private fun sum(operands: List<CoordinateUse>): CoordinateUse {
        if (operands.size == 1) return operands.single()
        val factors = LinkedHashMap<Int, BigFraction>()
        val others = LinkedHashSet<Int>()
        for (operand in operands) {
            others.addAll(operand.others)
            for ((id, factor) in operand.factors) {
                step()
                val total = arithmetic.transcendental.add(factors[id] ?: BigFraction.ZERO, factor)
                if (total.isZero) factors.remove(id) else factors[id] = total
            }
        }
        return CoordinateUse(factors, others)
    }

    private fun scaled(use: CoordinateUse, factor: BigFraction): CoordinateUse = when {
        factor == BigFraction.ONE -> use
        factor.isZero -> CoordinateUse(emptyMap(), emptySet())
        else -> CoordinateUse(
            use.factors.mapValues { (_, value) -> arithmetic.transcendental.multiply(value, factor) }, use.others,
        )
    }

    private fun readCoordinates(root: TranscendentalExpression): Set<Int> = buildSet {
        visitTranscendental(root, step) { node ->
            if (node is TranscendentalExpression.Variable) add(node.id.index)
        }
    }

    private fun readBounds(): Bounds {
        val lower = HashMap<Int, BigFraction>()
        val upper = HashMap<Int, BigFraction>()
        val atoms = formula.requiredAtoms(step) {
            it.relation == PolynomialRelation.LE || it.relation == PolynomialRelation.GE
        }
        for (bound in atoms) {
            val isLeft = bound.left is TranscendentalExpression.Variable
            val variable = (if (isLeft) bound.left else bound.right) as? TranscendentalExpression.Variable ?: continue
            val constant = (if (isLeft) bound.right else bound.left) as? TranscendentalExpression.Constant ?: continue
            val isLower = (bound.relation == PolynomialRelation.GE) == isLeft
            val held = if (isLower) lower else upper
            val id = variable.id.index
            held[id] = checkNotNull(held[id].tighter(constant.value.fraction(), isLower))
        }
        return Bounds(lower, upper)
    }

    private fun BigFraction?.tighter(other: BigFraction?, isLower: Boolean): BigFraction? = when {
        this == null -> other
        other == null -> this
        else -> if (isLower == (this >= other)) this else other
    }

    // Whether [repairTranscendentalCandidate] can set a coordinate to make this side of an equality true.
    private fun TranscendentalExpression.isAssigned(): Boolean = this is TranscendentalExpression.Variable ||
        (this is TranscendentalExpression.Function && argument is TranscendentalExpression.Variable)

    private companion object {
        // The queues are, from first to last: linear, inverted, linear on a bound, inverted on a bound.
        const val INVERTED = 1
        const val ON_BOUND = 2
        const val QUEUES = 4
    }
}
