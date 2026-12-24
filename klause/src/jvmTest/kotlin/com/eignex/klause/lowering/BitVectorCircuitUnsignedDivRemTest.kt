package com.eignex.klause.lowering

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class BitVectorCircuitUnsignedDivRemTest(private val dividend: Int, private val divisor: Int) {
    private val circuit = BitVectorCircuit(object : BitVectorGates<Boolean> {
        override val zero = false
        override val one = true
        override fun not(value: Boolean): Boolean = !value
        override fun and(left: Boolean, right: Boolean): Boolean = left && right
        override fun or(left: Boolean, right: Boolean): Boolean = left || right
        override fun xor(left: Boolean, right: Boolean): Boolean = left != right
        override fun ite(condition: Boolean, yes: Boolean, no: Boolean): Boolean = if (condition) yes else no
    })

    @Test
    fun `wide unsigned division should agree with integer quotient and remainder`() {
        val width = 16
        val (quotient, remainder) = circuit.unsignedDivRem(bits(dividend, width), bits(divisor, width))
        assertEquals(if (divisor == 0) 0xffff else dividend / divisor, value(quotient))
        assertEquals(if (divisor == 0) dividend else dividend % divisor, value(remainder))
    }

    private fun bits(value: Int, width: Int): List<Boolean> = List(width) { value and (1 shl it) != 0 }

    private fun value(bits: List<Boolean>): Int = bits.indices.sumOf { if (bits[it]) 1 shl it else 0 }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "dividend={0}, divisor={1}")
        fun parameters(): List<Array<Any>> = listOf(
            arrayOf(0xabcd, 1),
            arrayOf(0xabcd, 32),
            arrayOf(0xabcd, 256),
            arrayOf(0xabcd, 12),
            arrayOf(0xabcd, 40),
            arrayOf(0xabcd, 7),
            arrayOf(0xffff, 0xfffe),
            arrayOf(0xffff, 0xffff),
            arrayOf(0x0000, 0x0010),
            arrayOf(0x1234, 0),
        )
    }
}
