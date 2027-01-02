package com.eignex.klause.propagation.factor.global

import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factor.global.internals.fixedHallReason
import com.eignex.klause.propagation.factor.global.internals.fixedOwnerReason
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.checkedSub
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

private val NO_FIXED_REASON = IntArray(0)

// The queue and the owner index use operand positions. Translated operands may share a source variable.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun PropagationState.filterFixedDistinct(
    vars: IntArray,
    singles: IntArrayList,
    except: LongHashSet? = null,
    premises: IntArray = emptyIntArray(),
    offsets: List<BigInt>? = null,
    shifts: LongArray? = null,
): IntArray? {
    val initialCount = singles.size
    val batch = initialCount > 1
    val wide = if (batch && offsets != null && shifts == null) HashMap<BigInt, Int>() else null
    val owners = when {
        !batch || wide != null -> null
        offsets == null -> MutableLongIntMap(initialCount)
        else -> {
            affineFixedOwners?.also { it.clear() } ?: MutableLongIntMap().also { affineFixedOwners = it }
        }
    }

    fun conflict(owner: Int, row: Int): IntArray =
        if (offsets == null) intArrayOf(vars[owner], vars[row]) else intArrayOf(owner, row)

    fun ownerOf(row: Int, value: Long): Int {
        if (wide != null) return wide[bigIntOf(value) + checkNotNull(offsets)[row]] ?: -1
        val key = if (shifts == null) value else value + shifts[row]
        return checkNotNull(owners).getOrDefault(key, -1)
    }

    fun record(row: Int, value: Long): IntArray? {
        if (except != null && value in except) return null
        val other = if (wide != null) {
            wide.put(bigIntOf(value) + checkNotNull(offsets)[row], row) ?: -1
        } else {
            val key = if (shifts == null) value else value + shifts[row]
            val previous = checkNotNull(owners).getOrDefault(key, -1)
            owners.put(key, row)
            previous
        }
        return if (other < 0) null else conflict(other, row)
    }

    fun enqueueFixed(row: Int): IntArray? {
        val domain = intDomains[vars[row]]
        if (!domain.isFixed) return null
        if (batch) record(row, domain.min)?.let { return it }
        singles.add(row)
        return null
    }

    // Shared reason arrays let Hall explanations collapse holes made by the same owner.
    // A cascade visits each owner once. Only a batch needs the same reason across multiple targets.
    val reasons = if (batch && initialCount < vars.size) arrayOfNulls<IntArray>(vars.size) else null
    fun reason(owner: Int): IntArray? {
        if (offsets != null && currentLevel == 0) return null
        val variable = vars[owner]
        val cached = reasons?.get(owner)
        if (cached != null) return if (cached === NO_FIXED_REASON) null else cached
        val built = if (offsets == null) {
            fixedOwnerReason(variable, premises)
        } else {
            fixedHallReason(variable, intDomains[variable].min, undo.size, currentLevel).takeIf { it.isNotEmpty() }
        }
        reasons?.set(owner, built ?: NO_FIXED_REASON)
        return built
    }

    fun filterBatch(): IntArray? {
        for (i in vars.indices) {
            finiteWork.check()
            val domain = intDomains[vars[i]]
            if (domain.isFixed) record(i, domain.min)?.let { return it }
        }
        if (initialCount == vars.size) return null
        for (i in vars.indices) {
            val target = vars[i]
            val domain = intDomains[target]
            if (domain.isFixed) continue
            val span = domain.spanOrNull(initialCount.toLong())
            if (span != null) {
                span.forEachValue { value ->
                    finiteWork.check()
                    val owner = ownerOf(i, value)
                    if (owner >= 0) {
                        val why = reason(owner)
                        if ((offsets != null && intDomains[target].isFixed) || !excludeIntValue(target, value, why)) {
                            return conflict(owner, i)
                        }
                    }
                }
            } else {
                for (k in 0 until initialCount) {
                    finiteWork.check()
                    val owner = singles[k]
                    if (i == owner) continue
                    val raw = intDomains[vars[owner]].min
                    if (except != null && raw in except) continue
                    val value = translated(raw, owner, i, offsets, shifts) { continue }
                    val current = intDomains[target]
                    if (value !in current) continue
                    val fixed = current.isFixed
                    if (offsets == null && fixed) return conflict(owner, i)
                    val why = reason(owner)
                    if (fixed || !excludeIntValue(target, value, why)) return conflict(owner, i)
                }
            }
            enqueueFixed(i)?.let { return it }
        }
        return null
    }

    if (batch) filterBatch()?.let { return it }
    var head = if (batch) initialCount else 0
    while (head < singles.size) {
        val owner = singles[head++]
        val raw = intDomains[vars[owner]].min
        if (except != null && raw in except) continue
        val why = reason(owner)
        for (i in vars.indices) {
            checkFiniteWork()
            if (i == owner) continue
            val target = vars[i]
            val value = translated(raw, owner, i, offsets, shifts) { continue }
            val domain = intDomains[target]
            if (value !in domain) continue
            if (domain.isFixed || !excludeIntValue(target, value, why)) return conflict(owner, i)
            enqueueFixed(i)?.let { return it }
        }
    }
    return null
}

private inline fun translated(
    raw: Long,
    owner: Int,
    target: Int,
    offsets: List<BigInt>?,
    shifts: LongArray?,
    outside: () -> Nothing,
): Long {
    if (offsets == null) return raw
    if (shifts != null) return checkedSub(raw + shifts[owner], shifts[target], outside)
    return translateWide(raw, offsets[owner], offsets[target]) ?: outside()
}

private fun translateWide(raw: Long, from: BigInt, to: BigInt): Long? {
    val value = bigIntOf(raw) + from - to
    return if (value.fitsLong()) value.toLongExact() else null
}
