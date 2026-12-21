package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun Problem.withAffineRealLinks(control: ExecutionControl): Problem? {
    if (numBoolVars < 2 || numRealVars < 3 || semantics.relaxesFeasibility || control()) return null
    val links = try {
        AffineRealTables(control).fromFactors(factors)
    } catch (_: PolynomialSourceInterrupted) {
        return null
    }
    if (links.isEmpty()) return null
    control.charge(numFactors.toLong() + links.size)
    if (control()) return null
    val mask = BooleanArray(numFactors + links.size) { it >= numFactors || impliedFactorMask?.get(it) == true }
    return withFactors(factors + links, mask)
}

internal class AffineRealTables(cancellation: ExecutionControl, entryLimit: Int = 65_536) {
    private class Scalar(val variable: Int, val value: Long)
    private class Case(val cube: List<Int>, val value: Long)
    private class Table(val variable: Int, val inputs: IntArray, val values: LongArray)
    private class Channel(val variable: Int, val negative: Long, val positive: Long)
    private class Limit : RuntimeException()

    private val work = Work(cancellation, entryLimit.toLong())
    private var enabled = true
    private val declared = HashSet<Int>()
    private val conjunctions = HashMap<Int, List<Int>>()
    private val scalars = HashMap<Int, MutableList<Scalar>>()
    private val cases = LinkedHashMap<Int, MutableList<Case>>()

    init {
        require(entryLimit >= 0)
    }

    fun fromFactors(factors: Array<Factor>): List<Factor> {
        val predicates = HashMap<Int, Linear>()
        val inputs = HashSet<Int>()
        val definitions = HashMap<Int, List<Int>>()
        capture {
            for ((index, factor) in factors.withIndex()) {
                work.spend()
                when (factor) {
                    is Linear -> if (factor.isEquivalent) predicates[factor.activatorLit] = factor
                    is Clause -> {
                        val lits = factor.literals
                        work.spend(lits.size.toLong())
                        for (lit in lits) inputs.add(Lit.variable(lit))
                        if (isConjunction(factors, index, lits)) {
                            definitions[index] = List(lits.lastIndex) { Lit.negate(lits[it]) }
                        }
                    }
                }
            }
            for (predicate in predicates.keys) {
                work.spend()
                inputs.remove(Lit.variable(predicate))
            }
            for (index in definitions.keys) {
                work.spend()
                inputs.remove(Lit.variable((factors[index] as Clause).literals.last()))
            }
        }
        if (!enabled || predicates.isEmpty() || inputs.size < 2) return emptyList()
        declarations(inputs)
        for ((index, factor) in factors.withIndex()) {
            capture { work.spend() }
            if (!enabled) return emptyList()
            if (factor !is Clause) continue
            val lits = factor.literals
            val operands = definitions[index]
            if (operands != null) {
                val result = lits.last()
                conjunction(result, operands, Lit.NONE)
                if (operands.size == 2) {
                    val first = predicates[operands[0]]
                    val second = predicates[operands[1]]
                    if (first != null && second != null) equalityFromBounds(result, first, second)
                }
            }
            if (lits.last() in scalars) {
                val terms = IntArray(lits.size) { if (it == lits.lastIndex) lits[it] else Lit.negate(lits[it]) }
                implication(terms, Lit.NONE)
            }
        }
        return infer()
    }

    // The final clause proves the reverse implication. Each binary premise must also be present.
    private fun isConjunction(factors: Array<Factor>, index: Int, lits: IntArray): Boolean {
        if (lits.size < 3 || lits.lastIndex > index) return false
        for (i in 0 until lits.lastIndex) {
            val clause = factors[index - lits.lastIndex + i] as? Clause ?: return false
            val pair = clause.literals
            if (pair.size != 2 || pair[0] != Lit.negate(lits.last()) || pair[1] != Lit.negate(lits[i])) return false
        }
        return true
    }

    private fun equalityFromBounds(result: Int, first: Linear, second: Linear) {
        if (first.singleOp != LinearOp.LE || second.singleOp != LinearOp.LE || first.strict || second.strict ||
            first.size != 1 || second.size != 1 || first.realVars.size != 1 ||
            second.realVars.singleOrNull() != first.realVars[0]
        ) return
        val left = first.integralConstants ?: return
        val right = second.integralConstants ?: return
        val coefficient = left.exactCoeff(0)
        val bound = left.exactBound
        if (coefficient.magnitudeBitLength() > Long.SIZE_BITS || bound.magnitudeBitLength() > Long.SIZE_BITS ||
            right.exactCoeff(0) != -coefficient || right.exactBound != -bound
        ) return
        equality(result, first.realVars[0], coefficient, bound)
    }

    fun declarations(variables: Collection<Int>) = capture {
        work.spend(variables.size.toLong() + 1L)
        declared.addAll(variables)
    }

    fun conjunction(result: Int, operands: List<Int>, trueLiteral: Int) = capture {
        work.spend()
        if (Lit.variable(result) in declared || result == trueLiteral ||
            (trueLiteral >= 0 && result == Lit.negate(trueLiteral)) || result in conjunctions
        )
            return@capture
        val cube = cube(operands, operands.size, trueLiteral) ?: return@capture
        work.spend(cube.size.toLong() + 1L)
        conjunctions[result] = cube
    }

    fun equality(literal: Int, variable: Int, coefficient: BigInt, bound: BigInt) = capture {
        work.spend()
        if (coefficient == BIG_ZERO || coefficient.magnitudeBitLength() > Long.SIZE_BITS ||
            bound.magnitudeBitLength() > Long.SIZE_BITS
        ) return@capture
        val value = if (coefficient == BIG_ONE || coefficient == -BIG_ONE) {
            work.spend(2)
            if (coefficient == BIG_ONE) bound else -bound
        } else {
            work.spend(64)
            if (bound.remainderOf(coefficient) != BIG_ZERO) return@capture
            bound / coefficient
        }
        if (!value.fitsLong()) return@capture
        work.spend(2)
        scalars.getOrPut(literal) { ArrayList() }.add(Scalar(variable, value.toLongExact()))
    }

    fun implication(literals: IntArray, trueLiteral: Int) = capture {
        work.spend()
        val values = scalars[literals.last()] ?: return@capture
        val cube = cube(literals.asList(), literals.size - 1, trueLiteral) ?: return@capture
        for (value in values) {
            work.spend(3)
            cases.getOrPut(value.variable) { ArrayList() }.add(Case(cube, value.value))
        }
    }

    fun infer(): List<Factor> {
        work.poll()
        val completed = ArrayList<Factor>()
        if (!enabled) return completed
        try {
            val singles = HashSet<Int>()
            val channels = HashMap<Int, Channel>()
            for ((variable, entries) in cases) {
                work.spend()
                if (!singleInput(entries)) continue
                work.spend()
                singles.add(variable)
                val table = table(variable, entries) ?: continue
                if (table.inputs.size == 1 && table.values[0] != table.values[1]) {
                    work.spend(4)
                    channels.getOrPut(table.inputs[0]) { Channel(variable, table.values[0], table.values[1]) }
                }
            }
            for ((variable, entries) in cases) {
                work.spend()
                if (variable in singles) continue
                val table = table(variable, entries, channels) ?: continue
                val weights = affineWeights(table) ?: continue
                val selected = ArrayList<Channel>(table.inputs.size)
                for (input in table.inputs) {
                    work.spend()
                    val channel = channels[input] ?: break
                    selected.add(channel)
                }
                if (selected.size != table.inputs.size) continue
                val link = link(table, weights, selected)
                work.spend()
                completed.add(link)
            }
        } catch (_: Limit) {
            enabled = false
        }
        work.poll()
        return completed
    }

    private inline fun capture(action: () -> Unit) {
        work.poll()
        if (!enabled) return
        try {
            action()
        } catch (_: Limit) {
            enabled = false
        }
    }

    private fun cube(literals: List<Int>, count: Int, trueLiteral: Int): List<Int>? {
        val kept = LinkedHashSet<Int>()
        for (index in 0 until count) {
            work.spend()
            val literal = literals[index]
            if (trueLiteral >= 0 && literal == trueLiteral) continue
            if (trueLiteral >= 0 && literal == Lit.negate(trueLiteral)) return null
            val parts = if (Lit.variable(literal) in declared)
                listOf(literal)
            else
                conjunctions[literal] ?: return null
            for (part in parts) {
                work.spend()
                if (Lit.negate(part) in kept) return null
                kept.add(part)
                if (kept.size > MAX_INPUTS) return null
            }
        }
        work.spend(kept.size.toLong() + 1L)
        return kept.toList()
    }

    private fun singleInput(entries: List<Case>): Boolean {
        var input = -1
        for (entry in entries) {
            for (literal in entry.cube) {
                work.spend()
                val variable = Lit.variable(literal)
                if (input >= 0 && input != variable) return false
                input = variable
            }
        }
        return true
    }

    private fun table(variable: Int, entries: List<Case>, channels: Map<Int, Channel>? = null): Table? {
        val support = HashSet<Int>()
        for (entry in entries) {
            for (literal in entry.cube) {
                work.spend()
                support.add(Lit.variable(literal))
                if (support.size > MAX_INPUTS) return null
            }
        }
        if (channels != null)
            for (input in support) {
                work.spend()
                if (input !in channels) return null
            }
        work.spend(support.size.toLong() * (MAX_INPUTS + 2L) + 1L)
        val inputs = support.sorted().toIntArray()
        val bitOfInput = HashMap<Int, Int>()
        for (index in inputs.indices) bitOfInput[inputs[index]] = 1 shl index
        val size = 1 shl inputs.size
        work.spend(2L * size)
        val values = LongArray(size)
        val seen = BooleanArray(size)
        for (entry in entries) {
            var mask = 0
            var bits = 0
            for (literal in entry.cube) {
                work.spend()
                val bit = bitOfInput.getValue(Lit.variable(literal))
                mask = mask or bit
                if (Lit.isPositive(literal)) bits = bits or bit
            }
            val free = (size - 1) xor mask
            var subset = free
            while (true) {
                work.spend()
                val assignment = bits or subset
                if (seen[assignment] && values[assignment] != entry.value) return null
                seen[assignment] = true
                values[assignment] = entry.value
                if (subset == 0) break
                subset = (subset - 1) and free
            }
        }
        work.spend(size.toLong())
        return if (seen.all { it }) Table(variable, inputs, values) else null
    }

    private fun affineWeights(table: Table): List<BigInt>? {
        work.spend(table.inputs.size.toLong() + 1L)
        val base = bigIntOf(table.values[0])
        val weights = table.inputs.indices.map { work.subtract(bigIntOf(table.values[1 shl it]), base) }
        for (assignment in table.values.indices) {
            work.spend()
            var expected = base
            for (index in weights.indices) {
                work.spend()
                if ((assignment and (1 shl index)) != 0) expected = work.add(expected, weights[index])
            }
            if (expected != bigIntOf(table.values[assignment])) return null
        }
        return weights
    }

    private fun link(table: Table, weights: List<BigInt>, channels: List<Channel>): Linear {
        work.spend(channels.size.toLong() + 1L)
        val deltas = channels.map { work.subtract(bigIntOf(it.positive), bigIntOf(it.negative)) }
        var scale = BIG_ONE
        for (delta in deltas) scale = work.multiply(scale, delta)
        val coefficients = ArrayList<BigInt>(channels.size + 1)
        coefficients.add(scale)
        var rhs = work.multiply(scale, bigIntOf(table.values[0]))
        for (index in channels.indices) {
            var multiplier = weights[index]
            for (other in deltas.indices) if (other != index) multiplier = work.multiply(multiplier, deltas[other])
            coefficients.add(work.negate(multiplier))
            rhs = work.subtract(rhs, work.multiply(multiplier, bigIntOf(channels[index].negative)))
        }
        work.spend(8L * coefficients.size + 1L)
        return Linear.exact(
            intArrayOf(Term.ofRealVar(table.variable)) + channels.map { Term.ofRealVar(it.variable) }.toIntArray(),
            coefficients.map { BigFraction.of(it, BIG_ONE) }, LinearOp.EQ, BigFraction.of(rhs, BIG_ONE),
        )
    }

    private class Work(val cancellation: ExecutionControl, private var remaining: Long) {
        fun poll() {
            if (cancellation()) throw PolynomialSourceInterrupted()
        }

        fun spend(units: Long = 1) {
            if (units > remaining) {
                poll()
                throw Limit()
            }
            remaining -= units
            cancellation.polynomialSourceCheckpoint(units)
        }

        fun add(first: BigInt, second: BigInt): BigInt {
            admit(first.magnitudeBitLength().coerceAtLeast(second.magnitudeBitLength()) + 1)
            spend(words(first) + words(second))
            return first + second
        }

        fun negate(value: BigInt): BigInt {
            spend(words(value))
            return -value
        }

        fun subtract(first: BigInt, second: BigInt): BigInt = add(first, negate(second))

        fun multiply(first: BigInt, second: BigInt): BigInt {
            admit(first.magnitudeBitLength() + second.magnitudeBitLength())
            spend(words(first) * words(second))
            return first * second
        }

        private fun admit(bits: Int) {
            if (bits > MAX_BITS) throw Limit()
        }

        private fun words(value: BigInt): Long = (value.magnitudeBitLength().toLong() / Long.SIZE_BITS + 1L)
    }

    private companion object {
        const val MAX_INPUTS = 8
        const val MAX_BITS = 1024
    }
}
