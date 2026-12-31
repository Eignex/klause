package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.MutableLongIntMap

// States Boolean gates as clauses: allocate answers the output literal of a gate, emit takes its clauses.
@InternalKlauseApi
class GateClauses(private val allocate: () -> Int, private val emit: (IntArray) -> Unit) {
    fun and(a: Int, b: Int): Int {
        val g = allocate()
        emit(intArrayOf(g xor 1, a))
        emit(intArrayOf(g xor 1, b))
        emit(intArrayOf(g, a xor 1, b xor 1))
        return g
    }

    fun or(a: Int, b: Int): Int {
        val g = allocate()
        emit(intArrayOf(g, a xor 1))
        emit(intArrayOf(g, b xor 1))
        emit(intArrayOf(g xor 1, a, b))
        return g
    }

    fun xor(a: Int, b: Int): Int {
        val g = allocate()
        emit(intArrayOf(g xor 1, a, b))
        emit(intArrayOf(g xor 1, a xor 1, b xor 1))
        emit(intArrayOf(g, a xor 1, b))
        emit(intArrayOf(g, a, b xor 1))
        return g
    }

    fun ite(condition: Int, yes: Int, no: Int): Int {
        val g = allocate()
        emit(intArrayOf(condition xor 1, yes xor 1, g))
        emit(intArrayOf(condition xor 1, yes, g xor 1))
        emit(intArrayOf(condition, no xor 1, g))
        emit(intArrayOf(condition, no, g xor 1))
        return g
    }

    // The gate of a condition that is not constant, where [one] is the true literal and a constant or repeated branch
    // needs a smaller gate or none.
    fun foldedIte(one: Int, condition: Int, yes: Int, no: Int): Int {
        val zero = one xor 1
        return when {
            yes == no -> yes
            yes == one && no == zero -> condition
            yes == zero && no == one -> condition xor 1
            yes == one -> or(condition, no)
            yes == zero -> and(condition xor 1, no)
            no == one -> or(condition xor 1, yes)
            no == zero -> and(condition, yes)
            else -> ite(condition, yes, no)
        }
    }
}

// Keeps at most about [maxEntries] recent entries: a full generation replaces the one before it, so entries keep being
// shared after the first generation fills.
@InternalKlauseApi
class GenerationalCache<K, V>(maxEntries: Int) {
    private val generationLimit = maxOf(1, maxEntries / 2)
    private var current = HashMap<K, V>()
    private var previous = HashMap<K, V>()

    operator fun get(key: K): V? = current[key] ?: previous[key]

    operator fun set(key: K, value: V) {
        if (current.size >= generationLimit) {
            val recycled = previous
            recycled.clear()
            previous = current
            current = recycled
        }
        current[key] = value
    }

    fun clear() {
        current.clear()
        previous.clear()
    }
}

// A [GenerationalCache] of literals by primitive key. A missing key reads as [MISSING].
private class GenerationalLiteralCache(maxEntries: Int) {
    private val generationLimit = maxOf(1, maxEntries / 2)
    private var current = MutableLongIntMap()
    private var previous = MutableLongIntMap()

    operator fun get(key: Long): Int {
        val hit = current.getOrDefault(key, MISSING)
        return if (hit != MISSING) hit else previous.getOrDefault(key, MISSING)
    }

    operator fun set(key: Long, value: Int) {
        if (current.size >= generationLimit) {
            val recycled = previous
            recycled.clear()
            previous = current
            current = recycled
        }
        current.put(key, value)
    }

    fun clear() {
        current.clear()
        previous.clear()
    }

    companion object {
        const val MISSING = -1
    }
}

// Gates over literals that fold constants and share equal binary gates, among the most recent [maxCached] of each
// operator.
@InternalKlauseApi
abstract class LiteralGates(
    protected val clauses: GateClauses,
    maxCached: Int = Int.MAX_VALUE,
) : BitVectorGates<Int> {
    private val andCache = GenerationalLiteralCache(maxCached)
    private val orCache = GenerationalLiteralCache(maxCached)
    private val xorCache = GenerationalLiteralCache(maxCached)

    final override val zero: Int get() = one xor 1

    // Whether the clauses are refuted already, so that no gate is needed.
    protected open val refuted: Boolean get() = false

    // The literal to build on in place of an operand, which may have become a constant.
    protected open fun resolve(literal: Int): Int = literal

    protected open fun iteGate(condition: Int, yes: Int, no: Int): Int = clauses.ite(condition, yes, no)

    open fun clear() {
        andCache.clear()
        orCache.clear()
        xorCache.clear()
    }

    final override fun not(value: Int): Int {
        step()
        return resolve(value) xor 1
    }

    final override fun and(left: Int, right: Int): Int {
        step()
        if (refuted) return zero
        val l = resolve(left)
        val r = resolve(right)
        return when {
            l == zero || r == zero || l == (r xor 1) -> zero
            l == one -> r
            r == one || l == r -> l
            else -> cached(andCache, l, r, clauses::and)
        }
    }

    final override fun or(left: Int, right: Int): Int {
        step()
        if (refuted) return zero
        val l = resolve(left)
        val r = resolve(right)
        return when {
            l == one || r == one || l == (r xor 1) -> one
            l == zero -> r
            r == zero || l == r -> l
            else -> cached(orCache, l, r, clauses::or)
        }
    }

    final override fun xor(left: Int, right: Int): Int {
        step()
        if (refuted) return zero
        val l = resolve(left)
        val r = resolve(right)
        return when {
            l == r -> zero
            l == (r xor 1) -> one
            l == zero -> r
            r == zero -> l
            l == one -> r xor 1
            r == one -> l xor 1
            else -> cached(xorCache, l and 1.inv(), r and 1.inv(), clauses::xor) xor ((l xor r) and 1)
        }
    }

    final override fun ite(condition: Int, yes: Int, no: Int): Int {
        step()
        if (refuted) return zero
        val c = resolve(condition)
        val y = resolve(yes)
        val n = resolve(no)
        return when {
            c == one -> y
            c == zero -> n
            y == n -> y
            y == one && n == zero -> c
            y == zero && n == one -> c xor 1
            y == one -> or(c, n)
            y == zero -> and(c xor 1, n)
            n == one -> or(c xor 1, y)
            n == zero -> and(c, y)
            else -> iteGate(c, y, n)
        }
    }

    private inline fun cached(cache: GenerationalLiteralCache, left: Int, right: Int, build: (Int, Int) -> Int): Int {
        val lo = minOf(left, right)
        val hi = maxOf(left, right)
        val key = (lo.toLong() shl Int.SIZE_BITS) or (hi.toLong() and LOW_INT_MASK)
        val existing = cache[key]
        if (existing != GenerationalLiteralCache.MISSING) return existing
        val gate = build(lo, hi)
        cache[key] = gate
        return gate
    }

    private companion object {
        const val LOW_INT_MASK = 0xFFFF_FFFFL
    }
}
