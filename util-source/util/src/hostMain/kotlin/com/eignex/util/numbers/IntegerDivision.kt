package com.eignex.util.numbers

/** The quotient of [a] and nonzero [b], rounded toward negative infinity. */
fun floorDiv(a: BigInt, b: BigInt): BigInt {
    if (a.isZero() || a.signum() == b.signum()) return a / b
    if (a.magnitudeBitLength() < b.magnitudeBitLength()) return -BIG_ONE
    return a.withQuotientAndRemainder(b) { quotient, remainder ->
        if (remainder.isZero()) quotient else quotient - BIG_ONE
    }
}

/** The quotient of [a] and nonzero [b], rounded toward positive infinity. */
fun ceilDiv(a: BigInt, b: BigInt): BigInt {
    if (a.signum() != b.signum()) return a / b
    if (a.magnitudeBitLength() < b.magnitudeBitLength()) return BIG_ONE
    return a.withQuotientAndRemainder(b) { quotient, remainder ->
        if (remainder.isZero()) quotient else quotient + BIG_ONE
    }
}
