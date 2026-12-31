package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
interface BitVectorGates<T> {
    val zero: T
    val one: T
    fun step() {}
    fun not(value: T): T
    fun and(left: T, right: T): T
    fun or(left: T, right: T): T
    fun xor(left: T, right: T): T
    fun ite(condition: T, yes: T, no: T): T
}

@InternalKlauseApi
class BitVectorCircuit<T>(private val gates: BitVectorGates<T>) {
    private val zero get() = gates.zero
    private val one get() = gates.one

    fun not(value: List<T>): List<T> = value.map(gates::not)

    fun and(left: List<T>, right: List<T>): List<T> = zip(left, right, gates::and)

    fun or(left: List<T>, right: List<T>): List<T> = zip(left, right, gates::or)

    fun xor(left: List<T>, right: List<T>): List<T> = zip(left, right, gates::xor)

    fun ite(condition: T, yes: List<T>, no: List<T>): List<T> {
        requireSameWidth(yes, no)
        if (condition == one) return settled(yes)
        if (condition == zero) return settled(no)
        return zip(yes, no) { a, b -> gates.ite(condition, a, b) }
    }

    fun equal(left: List<T>, right: List<T>): T {
        requireSameWidth(left, right)
        for (i in left.indices) {
            gates.step()
            if ((left[i] == zero && right[i] == one) || (left[i] == one && right[i] == zero)) return zero
        }
        var acc = one
        for (i in left.indices) {
            val diff = gates.xor(left[i], right[i])
            if (diff == one) return zero
            acc = gates.and(acc, gates.not(diff))
        }
        return acc
    }

    fun anyBit(value: List<T>): T = value.fold(zero, gates::or)

    fun allBits(value: List<T>): T = value.fold(one, gates::and)

    fun unsignedLess(left: List<T>, right: List<T>): T {
        requireSameWidth(left, right)
        var less = zero
        for (i in left.indices) {
            less = gates.ite(gates.xor(left[i], right[i]), right[i], less)
        }
        return less
    }

    fun signedLess(left: List<T>, right: List<T>): T {
        requireSameWidth(left, right)
        return gates.ite(gates.xor(left.last(), right.last()), left.last(), unsignedLess(left, right))
    }

    fun add(left: List<T>, right: List<T>): List<T> = addWithCarry(left, right, needCarryOut = false).first

    fun negate(value: List<T>): List<T> =
        addWithCarry(not(value), List(value.size) { zero }, one, needCarryOut = false).first

    fun subtract(left: List<T>, right: List<T>): List<T> =
        addWithCarry(left, not(right), one, needCarryOut = false).first

    fun multiply(left: List<T>, right: List<T>): List<T> {
        requireSameWidth(left, right)
        val width = left.size
        val leftNonZero = left.count { settled(it) != zero }
        val rightNonZero = right.count { settled(it) != zero }
        if (leftNonZero == 0 || rightNonZero == 0) return List(width) { zero }
        val multiplicand: List<T>
        val multiplier: List<T>
        if (leftNonZero < rightNonZero) {
            multiplicand = right
            multiplier = left
        } else {
            multiplicand = left
            multiplier = right
        }
        val firstMultiplicandBit = multiplicand.indexOfFirst { it != zero }
        val lastMultiplicandBit = multiplicand.indexOfLast { it != zero }
        val result = MutableList(width) { zero }
        var hasResult = false
        for (i in multiplier.indices) {
            val multiplierBit = multiplier[i]
            if (multiplierBit == zero) {
                gates.step()
                continue
            }
            val start = i + firstMultiplicandBit
            if (start >= width) break
            val rowEnd = minOf(width - 1, i + lastMultiplicandBit)
            if (!hasResult) {
                for (j in start..rowEnd) {
                    result[j] = andBit(multiplicand[j - i], multiplierBit)
                }
                hasResult = true
                continue
            }
            var carry = zero
            for (j in start until width) {
                val rowBit = if (j <= rowEnd) andBit(multiplicand[j - i], multiplierBit) else zero
                if (rowBit == zero && carry == zero) {
                    if (j > rowEnd) break
                    gates.step()
                    continue
                }
                val needCarry = j < width - 1
                result[j] = addBit(result[j], rowBit, carry, needCarry) { carry = it }
            }
        }
        return result
    }

    fun unsignedDivRem(left: List<T>, right: List<T>): Pair<List<T>, List<T>> {
        requireSameWidth(left, right)
        val width = left.size
        if (right.all { settled(it) == zero }) {
            return List(width) { one } to left
        }
        var oneBit = -1
        var allConstRight = true
        for (i in 0 until width) {
            val bit = right[i]
            if (bit == one) {
                if (oneBit == -1) oneBit = i else oneBit = -2
            } else if (bit != zero) {
                allConstRight = false
            }
        }
        if (allConstRight && oneBit >= 0) {
            val quotient = List(width) { i -> if (i + oneBit < width) left[i + oneBit] else zero }
            val remainder = List(width) { i -> if (i < oneBit) left[i] else zero }
            return quotient to remainder
        }
        var trailingZeros = 0
        if (oneBit != -1) {
            // Right has at least one constant `1` bit, so it cannot be zero at runtime.
            while (trailingZeros < width && right[trailingZeros] == zero) trailingZeros++
        }
        if (trailingZeros > 0) {
            val (qHigh, rHigh) = unsignedDivRem(left.drop(trailingZeros), right.drop(trailingZeros))
            val quotient = List(width) { i -> if (i < qHigh.size) qHigh[i] else zero }
            val remainder = List(width) { i -> if (i < trailingZeros) left[i] else rHigh[i - trailingZeros] }
            return quotient to remainder
        }
        val notDivisor = List(width + 1) { i -> if (i < width) notBit(right[i]) else one }
        val divisorSuffixOr = MutableList(width + 2) { zero }
        for (i in width - 1 downTo 0) {
            divisorSuffixOr[i] = orBit(right[i], divisorSuffixOr[i + 1])
        }
        val remainder = MutableList(width) { zero }
        var remHigh = -1
        val quotient = MutableList(width) { zero }
        for (i in width - 1 downTo 0) {
            val bitIn = left[i]
            val shiftedHigh = when {
                remHigh >= 0 -> remHigh + 1
                bitIn != zero -> 0
                else -> -1
            }
            if (shiftedHigh < 0) {
                quotient[i] = notBit(divisorSuffixOr[0])
                continue
            }
            val activeLen = shiftedHigh + 1
            val upperDivNonZero = divisorSuffixOr[activeLen]
            if (upperDivNonZero == one) {
                quotient[i] = zero
                val nextHigh = minOf(shiftedHigh, width - 1)
                for (j in nextHigh downTo 1) remainder[j] = remainder[j - 1]
                remainder[0] = bitIn
                remHigh = nextHigh
                gates.step()
                continue
            }
            val shiftedSlice = List(activeLen) { j -> if (j == 0) bitIn else remainder[j - 1] }
            val (diff, carryOut) = addWithCarry(
                shiftedSlice,
                notDivisor.subList(0, activeLen),
                initialCarry = one,
                needCarryOut = true,
            )
            val take = andBit(notBit(upperDivNonZero), carryOut)
            quotient[i] = take
            val keepLen = minOf(activeLen, width)
            var nextHigh = -1
            for (j in 0 until keepLen) {
                val updated = iteBit(take, diff[j], shiftedSlice[j])
                remainder[j] = updated
                if (updated != zero) nextHigh = j
            }
            for (j in keepLen until width) remainder[j] = zero
            remHigh = nextHigh
        }
        return quotient to remainder
    }

    fun signedDivide(left: List<T>, right: List<T>): List<T> {
        val quotient = unsignedDivRem(magnitude(left), magnitude(right)).first
        return ite(gates.xor(left.last(), right.last()), negate(quotient), quotient)
    }

    fun signedRemainder(left: List<T>, right: List<T>): List<T> {
        val remainder = unsignedDivRem(magnitude(left), magnitude(right)).second
        return ite(left.last(), negate(remainder), remainder)
    }

    fun signedModulo(left: List<T>, right: List<T>): List<T> {
        val remainder = signedRemainder(left, right)
        val nonzero = gates.not(equal(remainder, List(remainder.size) { zero }))
        val differentSigns = gates.xor(left.last(), right.last())
        return ite(gates.and(nonzero, differentSigns), add(remainder, right), remainder)
    }

    fun shiftLeft(value: List<T>, amount: List<T>): List<T> = shift(value, amount, false, false)

    fun logicalShiftRight(value: List<T>, amount: List<T>): List<T> = shift(value, amount, true, false)

    fun arithmeticShiftRight(value: List<T>, amount: List<T>): List<T> = shift(value, amount, true, true)

    fun concat(high: List<T>, low: List<T>): List<T> = BitVectorSlice.concat(high, low, gates::step)

    fun concat(parts: List<List<T>>): List<T> = BitVectorSlice.concatAll(parts, gates::step)

    fun extract(value: List<T>, high: Int, low: Int): List<T> =
        BitVectorSlice.extract(value, high, low, gates::step)

    // Batcher's iterative odd-even mergesort over unsigned words of equal width.
    fun sort(words: List<List<T>>): List<List<T>> {
        val n = words.size
        if (n <= 1) return words
        val width = words[0].size
        require(width > 0)
        for (i in 1 until n) require(words[i].size == width)
        val sorted = ArrayList<List<T>>(n)
        for (word in words) sorted.add(word)
        var p = 1
        var pShift = 0
        while (p < n) {
            var k = p
            while (k >= 1) {
                oddEvenMergeStage(sorted, n, p, pShift, k)
                k = k ushr 1
            }
            p = p shl 1
            pShift++
        }
        return sorted
    }

    private fun oddEvenMergeStage(sorted: MutableList<List<T>>, n: Int, p: Int, pShift: Int, k: Int) {
        var j = k % p
        while (j <= n - 1 - k) {
            val limit = minOf(k, n - j - k)
            for (i in 0 until limit) {
                val a = i + j
                val b = a + k
                if ((a.toLong() ushr (pShift + 1)) == (b.toLong() ushr (pShift + 1))) {
                    val left = sorted[a]
                    val right = sorted[b]
                    val swap = unsignedLess(right, left)
                    sorted[a] = ite(swap, right, left)
                    sorted[b] = ite(swap, left, right)
                }
            }
            j += 2 * k
        }
    }

    // Exact pairwise distinctness via sorting and adjacent neighbor comparison, preserving both branches.
    fun distinct(words: List<List<T>>): T {
        val n = words.size
        if (n <= 1) return settled(one)
        val width = words[0].size
        require(width > 0)
        for (i in 1 until n) require(words[i].size == width)
        if (width < Int.SIZE_BITS - 1 && n > (1 shl width)) return settled(zero)
        val sorted = sort(words)
        var acc = one
        for (i in 0 until n - 1) {
            val neq = gates.not(equal(sorted[i], sorted[i + 1]))
            if (neq == zero) return zero
            acc = gates.and(acc, neq)
        }
        return acc
    }

    fun extend(value: List<T>, count: Int, signed: Boolean): List<T> {
        require(value.isNotEmpty() && count >= 0 && count <= Int.MAX_VALUE - value.size)
        val fill = if (signed) value.last() else zero
        val result = ArrayList<T>(value.size)
        result.addAll(value)
        repeat(count) {
            gates.step()
            result.add(fill)
        }
        return result
    }

    fun repeat(value: List<T>, count: Int): List<T> {
        require(value.isNotEmpty() && count > 0 && count <= Int.MAX_VALUE / value.size)
        val result = ArrayList<T>(value.size)
        repeat(count) {
            for (bit in value) {
                gates.step()
                result.add(bit)
            }
        }
        return result
    }

    fun rotate(value: List<T>, amount: Int, right: Boolean): List<T> {
        require(value.isNotEmpty() && amount >= 0)
        val distance = amount % value.size
        return List(value.size) { i ->
            val source = if (right) (i.toLong() + distance) % value.size
            else (i.toLong() + value.size - distance) % value.size
            value[source.toInt()]
        }
    }

    fun negateOverflow(value: List<T>): T {
        require(value.isNotEmpty())
        return gates.and(value.last(), value.dropLast(1).fold(one) { acc, bit -> gates.and(acc, gates.not(bit)) })
    }

    fun unsignedAddOverflow(left: List<T>, right: List<T>): T = addWithCarry(left, right).second

    fun signedAddOverflow(left: List<T>, right: List<T>): T {
        val sum = add(left, right)
        return gates.and(gates.not(gates.xor(left.last(), right.last())), gates.xor(left.last(), sum.last()))
    }

    fun signedSubtractOverflow(left: List<T>, right: List<T>): T {
        val difference = subtract(left, right)
        return gates.and(gates.xor(left.last(), right.last()), gates.xor(left.last(), difference.last()))
    }

    fun signedDivideOverflow(left: List<T>, right: List<T>): T {
        requireSameWidth(left, right)
        return gates.and(negateOverflow(left), allBits(right))
    }

    fun unsignedMultiplyOverflow(left: List<T>, right: List<T>): T {
        requireSameWidth(left, right)
        val product = multiply(extend(left, left.size, false), extend(right, right.size, false))
        return anyBit(product.drop(left.size))
    }

    fun signedMultiplyOverflow(left: List<T>, right: List<T>): T {
        requireSameWidth(left, right)
        val product = multiply(extend(left, left.size, true), extend(right, right.size, true))
        return product.drop(left.size).fold(zero) { acc, bit -> gates.or(acc, gates.xor(bit, product[left.size - 1])) }
    }

    private fun magnitude(value: List<T>): List<T> = ite(value.last(), negate(value), value)

    private fun shift(value: List<T>, amount: List<T>, right: Boolean, signed: Boolean): List<T> {
        requireSameWidth(value, amount)
        var result = value
        var distance = 1
        var index = 0
        val fill = if (signed) value.last() else zero
        while (index < amount.size && distance < value.size) {
            val bit = amount[index++]
            val shifted = List(value.size) { i ->
                val source = if (right) i.toLong() + distance else i.toLong() - distance
                if (source in 0L until value.size.toLong()) result[source.toInt()] else fill
            }
            result = ite(bit, shifted, result)
            distance = minOf(value.size.toLong(), distance.toLong() * 2).toInt()
        }
        val oversized = anyBit(amount.drop(index))
        return ite(oversized, List(value.size) { fill }, result)
    }

    private fun addWithCarry(
        left: List<T>,
        right: List<T>,
        initialCarry: T = zero,
        needCarryOut: Boolean = true,
    ): Pair<List<T>, T> {
        requireSameWidth(left, right)
        var carry = initialCarry
        val lastIndex = left.lastIndex
        val sum = List(left.size) { i ->
            addBit(left[i], right[i], carry, needCarryOut || i < lastIndex) { carry = it }
        }
        return sum to carry
    }

    private inline fun addBit(left: T, right: T, carry: T, needCarry: Boolean, onCarry: (T) -> Unit): T {
        if (carry == zero) {
            if (left == zero) {
                onCarry(zero)
                return settled(right)
            }
            if (right == zero) {
                onCarry(zero)
                return settled(left)
            }
            val sum = xorBit(left, right)
            onCarry(if (needCarry) andBit(left, right) else zero)
            return sum
        }
        if (left == zero && right == zero) {
            onCarry(zero)
            return settled(carry)
        }
        if (left == zero) {
            val sum = xorBit(right, carry)
            onCarry(if (needCarry) andBit(right, carry) else zero)
            return sum
        }
        if (right == zero) {
            val sum = xorBit(left, carry)
            onCarry(if (needCarry) andBit(left, carry) else zero)
            return sum
        }
        val differing = xorBit(left, right)
        val bit = xorBit(differing, carry)
        onCarry(if (needCarry) orBit(andBit(left, right), andBit(differing, carry)) else zero)
        return bit
    }

    // A value that needs no gate still costs one step.
    private fun <V> settled(value: V): V {
        gates.step()
        return value
    }

    private fun notBit(value: T): T = when (value) {
        zero -> settled(one)
        one -> settled(zero)
        else -> gates.not(value)
    }

    private fun iteBit(condition: T, yes: T, no: T): T = when {
        condition == one -> settled(yes)
        condition == zero -> settled(no)
        yes == no -> settled(yes)
        else -> gates.ite(condition, yes, no)
    }

    private fun andBit(left: T, right: T): T = when {
        left == zero || right == zero -> settled(zero)
        left == one -> settled(right)
        right == one -> settled(left)
        else -> gates.and(left, right)
    }

    private fun orBit(left: T, right: T): T = when {
        left == one || right == one -> settled(one)
        left == zero -> settled(right)
        right == zero -> settled(left)
        else -> gates.or(left, right)
    }

    private fun xorBit(left: T, right: T): T = when {
        left == right -> settled(zero)
        left == zero -> settled(right)
        right == zero -> settled(left)
        left == one -> gates.not(right)
        right == one -> gates.not(left)
        else -> gates.xor(left, right)
    }

    private fun zip(left: List<T>, right: List<T>, operation: (T, T) -> T): List<T> {
        requireSameWidth(left, right)
        return List(left.size) { operation(left[it], right[it]) }
    }

    private fun requireSameWidth(left: List<T>, right: List<T>) {
        require(left.isNotEmpty() && left.size == right.size)
    }
}
