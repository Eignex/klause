package com.eignex.klause.util

// Standard FIPS 180-4 SHA-256 streaming digest over primitive inputs in commonMain.
internal class Sha256 {
    private val state = intArrayOf(
        0x6a09e667, 0xbb67ae85.toInt(), 0x3c6ef372, 0xa54ff53a.toInt(),
        0x510e527f, 0x9b05688c.toInt(), 0x1f83d9ab, 0x5be0cd19,
    )
    private val block = ByteArray(64)
    private val words = IntArray(64)
    private var blockLength = 0
    private var totalBytes = 0L

    fun updateByte(value: Int) {
        block[blockLength++] = value.toByte()
        totalBytes++
        if (blockLength == 64) {
            compress()
            blockLength = 0
        }
    }

    fun updateBytes(bytes: ByteArray, offset: Int = 0, length: Int = bytes.size - offset) {
        var index = offset
        val end = offset + length
        while (index < end) {
            val copy = minOf(64 - blockLength, end - index)
            bytes.copyInto(block, blockLength, index, index + copy)
            blockLength += copy
            totalBytes += copy
            index += copy
            if (blockLength == 64) {
                compress()
                blockLength = 0
            }
        }
    }

    fun updateBoolean(value: Boolean) = updateByte(if (value) 1 else 0)

    fun updateInt(value: Int) {
        updateByte(value ushr 24)
        updateByte(value ushr 16)
        updateByte(value ushr 8)
        updateByte(value)
    }

    fun updateLong(value: Long) {
        val offset = blockLength
        if (offset > block.size - Long.SIZE_BYTES) {
            updateInt((value ushr 32).toInt())
            updateInt(value.toInt())
            return
        }
        block[offset] = (value ushr 56).toByte()
        block[offset + 1] = (value ushr 48).toByte()
        block[offset + 2] = (value ushr 40).toByte()
        block[offset + 3] = (value ushr 32).toByte()
        block[offset + 4] = (value ushr 24).toByte()
        block[offset + 5] = (value ushr 16).toByte()
        block[offset + 6] = (value ushr 8).toByte()
        block[offset + 7] = value.toByte()
        totalBytes += Long.SIZE_BYTES
        blockLength = offset + Long.SIZE_BYTES
        if (blockLength == block.size) {
            compress()
            blockLength = 0
        }
    }

    fun updateDouble(value: Double) {
        val bits = if (value == 0.0) 0L else value.toBits()
        updateLong(bits)
    }

    fun updateString(value: String) {
        val bytes = value.encodeToByteArray()
        updateInt(bytes.size)
        updateBytes(bytes)
    }

    fun digestHex(): String {
        val bitLength = totalBytes * 8L
        updateByte(0x80)
        while (blockLength != 56) updateByte(0)
        updateLong(bitLength)
        val out = CharArray(64)
        for (i in 0 until 8) {
            val v = state[i]
            val base = i * 8
            for (nibble in 0 until 8) {
                out[base + nibble] = HEX[(v ushr ((7 - nibble) * 4)) and 0xf]
            }
        }
        return out.concatToString()
    }

    private fun compress() {
        for (i in 0 until 16) {
            val o = i * 4
            words[i] = ((block[o].toInt() and 0xff) shl 24) or
                ((block[o + 1].toInt() and 0xff) shl 16) or
                ((block[o + 2].toInt() and 0xff) shl 8) or
                (block[o + 3].toInt() and 0xff)
        }
        for (i in 16 until 64) {
            val w15 = words[i - 15]
            val s0 = w15.rotateRight(7) xor w15.rotateRight(18) xor (w15 ushr 3)
            val w2 = words[i - 2]
            val s1 = w2.rotateRight(17) xor w2.rotateRight(19) xor (w2 ushr 10)
            words[i] = words[i - 16] + s0 + words[i - 7] + s1
        }
        var a = state[0]
        var b = state[1]
        var c = state[2]
        var d = state[3]
        var e = state[4]
        var f = state[5]
        var g = state[6]
        var h = state[7]
        for (i in 0 until 64) {
            val s1 = e.rotateRight(6) xor e.rotateRight(11) xor e.rotateRight(25)
            val ch = (e and f) xor (e.inv() and g)
            val temp1 = h + s1 + ch + K[i] + words[i]
            val s0 = a.rotateRight(2) xor a.rotateRight(13) xor a.rotateRight(22)
            val maj = (a and b) xor (a and c) xor (b and c)
            val temp2 = s0 + maj
            h = g
            g = f
            f = e
            e = d + temp1
            d = c
            c = b
            b = a
            a = temp1 + temp2
        }
        state[0] += a
        state[1] += b
        state[2] += c
        state[3] += d
        state[4] += e
        state[5] += f
        state[6] += g
        state[7] += h
    }

    private companion object {
        val HEX = charArrayOf('0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f')
        val K = intArrayOf(
            0x428a2f98, 0x71374491, 0xb5c0fbcf.toInt(), 0xe9b5dba5.toInt(),
            0x3956c25b, 0x59f111f1, 0x923f82a4.toInt(), 0xab1c5ed5.toInt(),
            0xd807aa98.toInt(), 0x12835b01, 0x243185be, 0x550c7dc3,
            0x72be5d74, 0x80deb1fe.toInt(), 0x9bdc06a7.toInt(), 0xc19bf174.toInt(),
            0xe49b69c1.toInt(), 0xefbe4786.toInt(), 0x0fc19dc6, 0x240ca1cc,
            0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
            0x983e5152.toInt(), 0xa831c66d.toInt(), 0xb00327c8.toInt(), 0xbf597fc7.toInt(),
            0xc6e00bf3.toInt(), 0xd5a79147.toInt(), 0x06ca6351, 0x14292967,
            0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
            0x650a7354, 0x766a0abb, 0x81c2c92e.toInt(), 0x92722c85.toInt(),
            0xa2bfe8a1.toInt(), 0xa81a664b.toInt(), 0xc24b8b70.toInt(), 0xc76c51a3.toInt(),
            0xd192e819.toInt(), 0xd6990624.toInt(), 0xf40e3585.toInt(), 0x106aa070,
            0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
            0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814.toInt(), 0x8cc70208.toInt(),
            0x90befffa.toInt(), 0xa4506ceb.toInt(), 0xbef9a3f7.toInt(), 0xc67178f2.toInt(),
        )
    }
}
