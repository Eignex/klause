package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class Sha256Test {
    @Test
    fun `long updates should preserve big endian bytes at and across block boundaries`() {
        val bytes = byteArrayOf(-128, 1, 2, 3, 4, 5, 6, -1)
        val expected = Sha256()
        val actual = Sha256()
        for (prefix in listOf(56, 59)) {
            val padding = ByteArray(prefix) { it.toByte() }
            expected.updateBytes(padding)
            expected.updateBytes(bytes)
            actual.updateBytes(padding)
            actual.updateLong(0x80010203040506ffuL.toLong())
        }

        assertEquals(expected.digestHex(), actual.digestHex())
    }

    @Test
    fun `standard FIPS 180-4 vectors should match expected hex digests`() {
        val vectors = listOf(
            "" to "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "abc" to "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" to
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        )
        for ((input, expected) in vectors) {
            val hasher = Sha256()
            hasher.updateBytes(input.encodeToByteArray())
            assertEquals(expected, hasher.digestHex(), input)
        }
    }

    @Test
    fun `structured updates should distinguish field boundaries and primitive values`() {
        fun digest(block: Sha256.() -> Unit): String = Sha256().apply(block).digestHex()

        val splitA = digest {
            updateString("ab")
            updateString("c")
        }
        val splitB = digest {
            updateString("a")
            updateString("bc")
        }
        val intsA = digest {
            updateInt(1)
            updateLong(2L)
            updateBoolean(true)
        }
        val intsB = digest {
            updateInt(1)
            updateLong(2L)
            updateBoolean(false)
        }

        assertNotEquals(splitA, splitB)
        assertNotEquals(intsA, intsB)
    }
}
