package com.eignex.util.hash

/**
 * Deterministic SplitMix64 variant with project-specific constants. Not a cryptographic hash.
 * Keep the constants stable for reproducible random streams and [hash64] outputs.
 */
fun splitmix64(value: Long): Long {
    var z = value + -7046029254386353133L // 0x9E3779B97F4A7C13
    z = (z xor (z ushr 30)) * -4658895280553007687L // 0xBF58476D1CE4E5B9
    z = (z xor (z ushr 27)) * -6534734903238641935L // 0xA54FF53A5F1D36F1
    return z xor (z ushr 31)
}

/**
 * Deterministic 64-bit hash of [bytes], consistent across platforms.
 * Mixes the input length, little-endian 8-byte chunks and a final tail. Not a cryptographic hash.
 */
fun hash64(bytes: ByteArray): Long {
    var h = bytes.size.toLong()
    var i = 0
    while (i <= bytes.size - 8) {
        var chunk = 0L
        for (j in 0 until 8) {
            chunk = chunk or ((bytes[i + j].toLong() and 0xFF) shl (j * 8))
        }
        h = splitmix64(h xor chunk)
        i += 8
    }
    // Mix even an empty tail so aligned inputs receive the same finalization step.
    var tail = 0L
    var shift = 0
    while (i < bytes.size) {
        tail = tail or ((bytes[i].toLong() and 0xFF) shl shift)
        shift += 8
        i++
    }
    return splitmix64(h xor tail)
}

/** UTF-8 byte hash convenience over [hash64]. */
fun hash64(value: String): Long = hash64(value.encodeToByteArray())

/** Fibonacci multiplication with additional mixing of an Int key for power-of-two hash tables. */
fun fibonacciHash(value: Int): Int {
    // Fold high bits before multiplying so strided keys do not retain identical low bits.
    var h = (value xor (value ushr 16)) * -0x61c88647
    h = (h xor (h ushr 13)) * -0x3d4d51cb
    return h xor (h ushr 16)
}

/** Folded Fibonacci multiplicative mixing of a Long key into a 32-bit table hash. */
fun fibonacciHash(value: Long): Int {
    // A single multiply and fold leaves the low 16 bits constant for keys differing
    // only in their top 16 bits. Mix again before masking into a power-of-two table.
    val phi = -0x61c8864680b583ebL
    val product = value * phi
    val mixed = (product xor (product ushr 32)) * phi
    return (mixed xor (mixed ushr 32)).toInt()
}
