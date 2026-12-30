package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong
import kotlin.coroutines.cancellation.CancellationException

internal fun SmtDatatypes.modelPoint(sort: SmtSort, second: Boolean, values: SmtModelValues): SmtValue? {
    val registry = snapshot(values.cancellation, values::checkpoint)
    if (registry.instance(sort) == null) return null
    val count = if (second) 2 else 1
    return SmtDatatypeTermGenerator(registry, count, values).values(sort).getOrNull(count - 1)
}

internal fun SmtDatatypes.cardinality(sort: SmtSort, cap: Int, cancellation: ExecutionControl): Int? {
    fun checkpoint(units: Long = 1) {
        cancellation.charge(units)
        if (cancellation()) throw CancellationException("datatype cardinality check interrupted")
    }
    val current = snapshot(cancellation, ::checkpoint)
    if (current.instance(sort) == null) return null
    val count = SmtDatatypeCardinalities(current, parseBigInt(cap.toString()), { checkpoint() }).of(sort) ?: return cap
    return minOf(cap, count.toLong().toInt())
}

internal fun smtUnobservedSelectorInterpretation(registry: SmtDatatypes, name: String, argumentSort: SmtSort,
    resultSort: SmtSort, values: SmtModelValues): SmtValue.Function? {
    val current = registry.snapshot(values.cancellation, values::checkpoint)
    val operator = current.resolve(smtSymbol(name), listOf(argumentSort), resultSort) ?: return null
    if (operator.selector == null) return null
    val default = SmtDatatypeTermGenerator(current, 1, values).values(resultSort).first()
    return SmtValue.Function(listOf(argumentSort), emptyList(), default)
}

internal class SmtDatatypeCardinalities(private val registry: SmtDatatypes, limit: BigInt? = null,
    private val step: () -> Unit) {
    private val limit = limit?.let { if (it < parseBigInt("2")) parseBigInt("2") else it }
    private val cache = HashMap<SmtSort, BigInt?>()
    fun of(sort: SmtSort): BigInt? {
        val pending = ArrayDeque<Pair<SmtSort, Boolean>>()
        pending.addLast(sort to false)
        while (pending.isNotEmpty()) {
            step()
            val (current, finish) = pending.removeLast()
            current.checkpointStructure(step)
            if (current in cache) continue
            val instance = registry.instance(current)
            if (!finish) {
                when (current) {
                    SmtSort.Bool -> cache[current] = cap(parseBigInt("2"))
                    SmtSort.Int, SmtSort.Real -> cache[current] = null
                    is SmtSort.BitVector -> cache[current] = power(parseBigInt("2"),
                        parseBigInt(current.width.toString()))
                    is SmtSort.Array -> {
                        pending.addLast(current to true)
                        pending.addLast(current.index to false)
                        pending.addLast(current.element to false)
                    }
                    is SmtSort.Uninterpreted -> if (instance == null || registry.recursive(current)) {
                        cache[current] = null
                    } else {
                        pending.addLast(current to true)
                        for (constructor in instance.constructors) {
                            for (field in constructor.fields) {
                                pending.addLast(field.sort to false)
                            }
                        }
                    }
                }
            } else cache[current] = when (current) {
                is SmtSort.Array -> {
                    val element = cache[current.element]
                    val index = cache[current.index]
                    if (element == BIG_ONE) BIG_ONE
                    else if (element == null || index == null) null else power(element, index)
                }
                is SmtSort.Uninterpreted -> {
                    var sum = BIG_ZERO
                    var infinite = false
                    for (constructor in checkNotNull(instance).constructors) {
                        var product = BIG_ONE
                        for (field in constructor.fields) {
                            val fieldCount = cache[field.sort]
                            if (fieldCount == null) {
                                infinite = true
                                break
                            }
                            step()
                            product = multiply(product, fieldCount)
                        }
                        if (infinite) break
                        sum = cap(sum + product)
                    }
                    if (infinite) null else sum
                }
                else -> error("a scalar cardinality is computed without dependencies")
            }
        }
        return cache[sort]
    }

    private fun power(base: BigInt, exponent: BigInt): BigInt {
        var result = BIG_ONE
        var factor = base
        var remaining = exponent
        val two = parseBigInt("2")
        while (remaining > BIG_ZERO) {
            step()
            if (remaining % two != BIG_ZERO) result = multiply(result, factor)
            remaining /= two
            if (remaining > BIG_ZERO) factor = multiply(factor, factor)
        }
        return result
    }

    private fun cap(value: BigInt): BigInt = if (limit != null && value >= limit) limit else value

    private fun multiply(left: BigInt, right: BigInt): BigInt {
        step()
        if (limit != null && right > BIG_ZERO && left > limit / right) return limit
        return cap(left * right)
    }
}

internal class SmtDatatypeTermGenerator(private val registry: SmtDatatypes, private val limit: Int,
    private val values: SmtModelValues) {
    private val cache = HashMap<Pair<SmtSort, Int>, List<SmtValue>>()
    private val depths = HashMap<IdentityKey, Int>()

    fun values(sort: SmtSort): List<SmtValue> {
        var depth = 0
        val finite = SmtDatatypeCardinalities(registry, parseBigInt(limit.toString())) { values.checkpoint() }.of(sort)
        while (true) {
            values.checkpoint()
            val terms = atDepth(sort, depth)
            if (terms.size >= limit || (finite != null && parseBigInt(terms.size.toString()) == finite)) return terms
            depth++
            if (depth == Int.MAX_VALUE) throw SmtSourceCheckingUnavailable()
        }
    }

    private fun atDepth(sort: SmtSort, depth: Int): List<SmtValue> {
        val root = sort to depth
        val pending = ArrayDeque<Pair<Pair<SmtSort, Int>, Boolean>>()
        pending.addLast(root to false)
        while (pending.isNotEmpty()) {
            values.checkpoint()
            val (key, finish) = pending.removeLast()
            key.first.checkpointStructure { values.checkpoint() }
            if (key in cache) continue
            val (current, level) = key
            val instance = registry.instance(current)
            if (!finish) {
                when (current) {
                    SmtSort.Bool -> cache[key] = listOf(SmtValue.Boolean(false), SmtValue.Boolean(true)).take(limit)
                    SmtSort.Int -> cache[key] = List(limit) { SmtValue.Integer(it.toString()) }
                    SmtSort.Real -> cache[key] = List(limit) { SmtValue.Real("$it.0") }
                    is SmtSort.BitVector -> {
                        val result = ArrayList<SmtValue>()
                        var bits = "0".repeat(current.width)
                        while (result.size < limit) {
                            values.checkpoint()
                            result += SmtValue.BitVector(bits)
                            val lastZero = bits.lastIndexOf('0')
                            if (lastZero < 0) break
                            bits = bits.take(lastZero) + '1' + "0".repeat(bits.length - lastZero - 1)
                        }
                        cache[key] = result
                    }
                    is SmtSort.Array -> {
                        pending.addLast(key to true)
                        pending.addLast((current.index to level) to false)
                        pending.addLast((current.element to level) to false)
                    }
                    is SmtSort.Uninterpreted -> when {
                        instance == null -> cache[key] = List(limit) {
                            SmtValue.Uninterpreted(current, "@klause.adt.free.$it")
                        }
                        level == 0 -> cache[key] = emptyList()
                        else -> {
                            pending.addLast(key to true)
                            for (constructor in instance.constructors) {
                                for (field in constructor.fields) {
                                    pending.addLast((field.sort to level - 1) to false)
                                }
                            }
                        }
                    }
                }
            } else cache[key] = when (current) {
                is SmtSort.Array -> arrays(current, cache.getValue(current.element to level),
                    cache.getValue(current.index to level))
                is SmtSort.Uninterpreted -> {
                    val result = ArrayList<SmtValue>()
                    for ((index, constructor) in checkNotNull(instance).constructors.withIndex()) {
                        values.checkpoint()
                        val arguments = constructor.fields.map { cache.getValue(it.sort to level - 1) }
                        for (tuple in tuples(arguments)) {
                            val term = SmtValue.Application(registry.constructorName(instance, index), tuple)
                            if (result.none { values.equivalent(it, term) }) result += term
                        }
                    }
                    result.sortedBy { termDepth(it) }.take(limit)
                }
                else -> error("a scalar term domain is computed without dependencies")
            }
        }
        return cache.getValue(root)
    }

    private fun arrays(sort: SmtSort.Array, elements: List<SmtValue>, indices: List<SmtValue>): List<SmtValue> {
        if (elements.isEmpty() || indices.isEmpty()) return emptyList()
        val default = elements.first()
        val domains = indices.map { index ->
            elements.sortedBy { element ->
                if (values.equivalent(element, default)) 0 else maxOf(termDepth(index), termDepth(element))
            }
        }
        return tuples(domains) { position, value ->
            if (values.equivalent(value, default)) 0 else maxOf(termDepth(indices[position]), termDepth(value))
        }.map { tuple ->
            values.checkpoint()
            SmtValue.Array(sort, default, indices.indices.mapNotNull { index ->
                if (values.equivalent(tuple[index], default)) null else indices[index] to tuple[index]
            })
        }
    }

    private fun tuples(domains: List<List<SmtValue>>, cost: (Int, SmtValue) -> Int = { _, value ->
        termDepth(value)
    }): List<List<SmtValue>> {
        if (domains.any { it.isEmpty() }) return emptyList()
        val result = ArrayList<List<SmtValue>>()
        val frontier = ArrayList<List<Int>>()
        val seen = HashSet<List<Int>>()
        val initial = List(domains.size) { 0 }
        frontier += initial
        seen += initial
        fun depth(indices: List<Int>): Int = indices.indices.maxOfOrNull {
            cost(it, domains[it][indices[it]])
        } ?: 0
        while (frontier.isNotEmpty() && result.size < limit) {
            values.checkpoint()
            val next = frontier.indices.minBy { depth(frontier[it]) }
            val indices = frontier.removeAt(next)
            result += indices.indices.map { domains[it][indices[it]] }
            for (position in indices.indices) {
                values.checkpoint()
                if (indices[position] + 1 == domains[position].size) continue
                val neighbor = indices.toMutableList()
                neighbor[position]++
                if (seen.add(neighbor)) frontier += neighbor
            }
        }
        return result
    }

    private fun termDepth(value: SmtValue): Int = datatypeValueDepth(value, depths) { values.checkpoint() }
}

internal fun datatypeValueDepth(
    root: SmtValue,
    depths: MutableMap<IdentityKey, Int> = HashMap(),
    step: () -> Unit,
): Int {
    val work = ArrayDeque<SmtValue>()
    work.addLast(root)
    while (work.isNotEmpty()) {
        step()
        val node = work.last()
        val key = IdentityKey(node)
        if (key in depths) {
            work.removeLast()
            continue
        }
        val children = if (node is SmtValue.Application || node is SmtValue.Array) node.parts() else emptyList()
        var missing = false
        for (child in children) {
            if (IdentityKey(child) !in depths) {
                work.addLast(child)
                missing = true
            }
        }
        if (missing) continue
        work.removeLast()
        val inside = children.maxOfOrNull { depths.getValue(IdentityKey(it)) } ?: 0
        if (node is SmtValue.Application && inside == Int.MAX_VALUE) throw SmtSourceCheckingUnavailable()
        depths[key] = if (node is SmtValue.Application) inside + 1 else inside
    }
    return depths.getValue(IdentityKey(root))
}

internal fun SmtModelValues.equivalent(left: SmtValue, right: SmtValue): Boolean =
    equal(left, right) ?: throw SmtSourceCheckingUnavailable()
