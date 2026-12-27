package com.eignex.klause.count

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits

// Channels integer variables to fresh Boolean bits so XOR-hash counting and sampling range over integer values
// without bit-blasting the problem. For `x` with endpoint span fitting in `MAX_WIDTH` bits, width
// `w = ceil(log2(max - min + 1))` adds 0/1 integers `c(i)` with a Linear `x = min + Σ 2^i·c(i)`, and bits
// `b(i) ↔ (c(i) == 1)` by reified Linear; the hashes range over the `b(i)`. A sparse domain whose endpoint
// distance exceeds `MAX_WIDTH` bits but whose present value count fits is indexed through a compact
// `Element(idx, x, values, indexOffset = 0)` and binary-channelled on `idx`. Either encoding is a bijection on
// in-domain values, so distinct bit patterns count distinct values while every original factor stays native.
internal object IntBitChannel {

    // A wider projection has more than 2^31 values, which is not countable.
    private const val MAX_WIDTH = 31
    private const val MAX_VALUES = 1L shl MAX_WIDTH

    class Result(
        val problem: BakedProblem,
        // Per requested int var, in input order, its bit ids least-significant first.
        val bitsPerVar: List<IntArray>,
    ) {
        fun allBits(): IntArray {
            val total = bitsPerVar.sumOf { it.size }
            val out = IntArray(total)
            var w = 0
            for (bits in bitsPerVar) for (b in bits) out[w++] = b
            return out
        }
    }

    fun channel(
        base: BakedProblem,
        intVars: IntArray,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): Result {
        if (intVars.isEmpty()) return Result(base, emptyList())

        var nextBool = base.numBoolVars
        var nextInt = base.numIntVars
        val extraDomains = ArrayList<IntDomain>()
        val extraFactors = ArrayList<Factor>()
        val bitsPerVar = ArrayList<IntArray>(intVars.size)

        fun encodeBinary(targetVar: Int, min: Long, width: Int): IntArray {
            // Linear: 1·target + Σ (-2^i)·c(i) == min  ⇔  target = min + Σ 2^i·c(i). Long bit weights: a wide
            // domain needs a channel past bit 30, where `1 shl i` overflows Int.
            val coeffs = LongArray(width + 1)
            val vars = IntArray(width + 1)
            coeffs[0] = 1
            vars[0] = targetVar
            val bits = IntArray(width)
            for (i in 0 until width) {
                val bit = nextBool++
                val channelInt = nextInt++
                extraDomains.add(IntDomain(0, 1))
                // bit ↔ (channelInt == 1), the bool2int bridge.
                extraFactors.add(
                    Linear.reified(
                        activatorLit = Lit.make(bit, true),
                        coeffs = intArrayOf(1),
                        vars = intArrayOf(channelInt),
                        op = LinearOp.EQ,
                        bound = 1,
                    ),
                )
                bits[i] = bit
                coeffs[i + 1] = -(1L shl i)
                vars[i + 1] = channelInt
            }
            extraFactors.add(Linear(coeffs, vars, LinearOp.EQ, min))
            return bits
        }

        for (x in intVars) {
            val dom = base.rootIntDomain(x)
            if (dom.isFixed) {
                // Singleton domain: the value is constant, so it contributes no bits to hash over.
                bitsPerVar.add(emptyIntArray())
                continue
            }
            val span = dom.max - dom.min
            if (span >= 0L && bitWidth(span) <= MAX_WIDTH) {
                bitsPerVar.add(encodeBinary(x, dom.min, bitWidth(span)))
                continue
            }
            // Endpoint distance exceeds 2^MAX_WIDTH - 1 (or wraps Long): index compact sparse domains by rank.
            val present = dom.spanOrNull(MAX_VALUES)
            require(present != null) {
                "IntBitChannel: int var $x has ${dom.valueCount} values; too wide to hash (max 2^$MAX_WIDTH)"
            }
            val values = LongArray(present.size)
            var w = 0
            present.forEachValue { values[w++] = it }
            val indexVar = nextInt++
            extraDomains.add(IntDomain(0L, (values.size - 1).toLong()))
            extraFactors.add(Element(idx = indexVar, result = x, arr = values, arrIsVars = false, indexOffset = 0))
            bitsPerVar.add(encodeBinary(indexVar, 0L, bitWidth((values.size - 1).toLong())))
        }

        // Every requested column was a singleton: rebuilding would pay a second root bake for the same model.
        if (extraFactors.isEmpty()) return Result(base, bitsPerVar)

        // The channel restates each base column's box with its invented-endpoint marks, so a side the source left
        // open stays open and no consumer reads the box as a declaration.
        val problem = Problem(
            settings = base.settings,
            semantics = base.semantics,
            numBoolVars = nextBool,
            numIntVars = nextInt,
            intDomains = base.rootIntDomains() + extraDomains.toTypedArray(),
            factors = base.factors + extraFactors.toTypedArray(),
            impliedFactorMask = base.impliedFactorMask?.let { it + BooleanArray(extraFactors.size) },
            hasSymmetryBreaking = base.hasSymmetryBreaking,
            numRealVars = base.numRealVars,
            realLower = base.realLower,
            realUpper = base.realUpper,
            packedOpenIntLo = widened(base.intBounds.openLowerBits, nextInt),
            packedOpenIntHi = widened(base.intBounds.openUpperBits, nextInt),
        )
        return Result(problem.bake(cancellation), bitsPerVar)
    }

    // The channel's appended columns stay closed.
    private fun widened(source: Bits?, size: Int): Bits? {
        if (source == null) return null
        val out = Bits(size)
        source.forEachSet { out.set(it) }
        return out
    }

    private fun bitWidth(span: Long): Int {
        var width = 0
        var v = span
        while (v > 0) {
            width++
            v = v shr 1
        }
        return width
    }
}
