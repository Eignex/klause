package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.math.acos
import kotlin.math.acosh
import kotlin.math.asin
import kotlin.math.asinh
import kotlin.math.atan
import kotlin.math.atan2
import kotlin.math.atanh
import kotlin.math.cos
import kotlin.math.cosh
import kotlin.math.exp
import kotlin.math.hypot
import kotlin.math.ln
import kotlin.math.pow
import kotlin.math.sign
import kotlin.math.sin
import kotlin.math.sinh
import kotlin.math.sqrt
import kotlin.math.tan
import kotlin.math.tanh
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NonlinearFunctionTableTest {

    private fun checkUnaryNumerical(
        op: NonlinearOperator,
        box: RealBox,
        samples: DoubleArray,
        evalTrue: (Double) -> Double,
    ) {
        val fwd = NonlinearFunctionTable.forwardNumerical(op, listOf(box))
        assertTrue(!fwd.isEmpty, "forward enclosure should be non-empty for $op on $box")
        for (x in samples) {
            val y = evalTrue(x)
            assertTrue(y in fwd, "forward $op on $box missed f($x)=$y in $fwd")
        }

        // Backward with tightened image around a middle sample must retain that sample.
        val mid = samples[samples.size / 2]
        val yMid = evalTrue(mid)
        val narrowImg = RealBox(yMid - 1e-3, yMid + 1e-3)
        val bwd = NonlinearFunctionTable.backwardNumerical(op, listOf(box), narrowImg)
        assertNotNull(bwd, "backward $op should stay consistent for $narrowImg")
        assertTrue(mid in bwd[0], "backward $op dropped valid x=$mid from ${bwd[0]}")

        // Every linear estimator cut must hold for all sample points (x, f(x)).
        val cuts = NonlinearFunctionTable.estimatorsNumerical(op, listOf(box), fwd, doubleArrayOf(mid))
        assertTrue(cuts.isNotEmpty(), "expected linear estimators for $op on $box")
        for (cut in cuts) {
            assertTrue(cut.isFinite(), "estimator cut must be finite for $op")
            for (x in samples) {
                val y = evalTrue(x)
                val v = cut.violation(doubleArrayOf(x), y)
                assertTrue(v <= 1e-9, "estimator cut violated for $op at x=$x y=$y violation=$v")
            }
        }
    }

    private fun checkUnaryExact(
        op: NonlinearOperator,
        box: ExactBox,
        samples: List<BigFraction>,
        arithmetic: TranscendentalArithmetic,
        terms: Int = 4,
    ) {
        val fwd = NonlinearFunctionTable.forwardExact(op, listOf(box), arithmetic, terms)
        assertTrue(!fwd.isEmpty, "exact forward should be non-empty for $op on $box")
        val sampleImgs = samples.map { x ->
            val ptImg = NonlinearFunctionTable.forwardExact(op, listOf(ExactBox.point(x)), arithmetic, terms)
            assertTrue(!ptImg.isEmpty, "exact point image empty for $op at $x")
            assertTrue(!fwd.intersect(ptImg).isEmpty, "exact forward $op on $box missed point image $ptImg at $x")
            ptImg
        }

        val midIdx = samples.size / 2
        val mid = samples[midIdx]
        val midImg = sampleImgs[midIdx]
        val bwd = NonlinearFunctionTable.backwardExact(op, listOf(box), midImg, arithmetic, terms)
        assertNotNull(bwd, "exact backward $op failed for valid point image $midImg")
        assertTrue(mid in bwd[0], "exact backward $op dropped valid point $mid from ${bwd[0]}")

        val cuts = NonlinearFunctionTable.estimatorsExact(op, listOf(box), fwd, listOf(mid), arithmetic, terms)
        assertTrue(cuts.isNotEmpty(), "expected exact linear estimators for $op on $box")
        for (cut in cuts) {
            for (i in samples.indices) {
                val x = samples[i]
                val ptImg = sampleImgs[i]
                val yLo = checkNotNull(ptImg.lower)
                val yHi = checkNotNull(ptImg.upper)
                val yWorst = if (cut.resultCoeff.signum() >= 0) yLo else yHi
                val res = cut.residual(listOf(x), yWorst)
                assertTrue(res.signum() <= 0, "exact cut violated for $op at x=$x res=$res")
            }
        }
    }

    @Test
    fun `polynomial and power unary operators satisfy numerical enclosures`() {
        checkUnaryNumerical(NonlinearOperator.Square, RealBox(-2.0, 3.0), doubleArrayOf(-2.0, -0.5, 0.0, 1.5, 3.0)) {
            it *
                it
        }
        checkUnaryNumerical(NonlinearOperator.Reciprocal, RealBox(0.5, 4.0), doubleArrayOf(0.5, 1.0, 2.0, 4.0)) {
            1.0 /
                it
        }
        checkUnaryNumerical(NonlinearOperator.Reciprocal, RealBox(-4.0, -0.5), doubleArrayOf(-4.0, -2.0, -1.0, -0.5)) {
            1.0 /
                it
        }
        val pts5 = doubleArrayOf(-2.0, -1.0, 0.0, 1.0, 2.0)
        checkUnaryNumerical(NonlinearOperator.IntPower(3), RealBox(-2.0, 2.0), pts5) {
            it *
                it *
                it
        }
        checkUnaryNumerical(NonlinearOperator.IntPower(4), RealBox(-2.0, 2.0), pts5) {
            it.pow(4)
        }
        checkUnaryNumerical(NonlinearOperator.IntPower(-2), RealBox(0.5, 2.0), doubleArrayOf(0.5, 1.0, 1.5, 2.0)) {
            it.pow(-2)
        }
        checkUnaryNumerical(NonlinearOperator.Sqrt, RealBox(0.0, 9.0), doubleArrayOf(0.0, 0.25, 1.0, 4.0, 9.0)) {
            sqrt(it)
        }
        checkUnaryNumerical(
            NonlinearOperator.RationalPower(BigFraction.of(bigIntOf(3L), bigIntOf(2L))),
            RealBox(0.25, 4.0),
            doubleArrayOf(0.25, 1.0, 2.0, 4.0),
        ) { it.pow(1.5) }
        checkUnaryNumerical(
            NonlinearOperator.RationalPower(BigFraction.of(bigIntOf(1L), bigIntOf(10L))),
            RealBox(1.5, 2.5),
            doubleArrayOf(1.5, 2.0, 2.5),
        ) { it.pow(0.1) }
        checkUnaryNumerical(
            NonlinearOperator.SignedPower(BigFraction.of(bigIntOf(3L), bigIntOf(2L))),
            RealBox(-2.0, 3.0),
            doubleArrayOf(-2.0, -0.5, 0.0, 1.0, 3.0),
        ) { sign(it) * abs(it).pow(1.5) }
        checkUnaryNumerical(NonlinearOperator.Abs, RealBox(-3.0, 2.0), doubleArrayOf(-3.0, -1.0, 0.0, 1.0, 2.0)) {
            abs(it)
        }
    }

    @Test
    fun `exponential logarithmic and logistic operators satisfy numerical enclosures`() {
        checkUnaryNumerical(NonlinearOperator.Exp, RealBox(-2.0, 2.0), doubleArrayOf(-2.0, -0.5, 0.0, 1.0, 2.0)) {
            exp(it)
        }
        checkUnaryNumerical(
            NonlinearOperator.ExpBase(BigFraction.ofLong(2L)),
            RealBox(-2.0, 3.0),
            doubleArrayOf(-2.0, 0.0, 1.5, 3.0),
        ) { 2.0.pow(it) }
        checkUnaryNumerical(NonlinearOperator.Log, RealBox(0.25, 4.0), doubleArrayOf(0.25, 0.5, 1.0, 2.0, 4.0)) {
            ln(it)
        }
        checkUnaryNumerical(
            NonlinearOperator.LogBase(BigFraction.ofLong(10L)),
            RealBox(0.1, 100.0),
            doubleArrayOf(0.1, 1.0, 10.0, 100.0),
        ) { ln(it) / ln(10.0) }
        checkUnaryNumerical(
            NonlinearOperator.LogBase(BigFraction.of(bigIntOf(1L), bigIntOf(2L))),
            RealBox(0.25, 4.0),
            doubleArrayOf(0.25, 1.0, 2.0, 4.0),
        ) { ln(it) / ln(0.5) }
        checkUnaryNumerical(
            NonlinearOperator.Logistic,
            RealBox(-3.0, 3.0),
            doubleArrayOf(-3.0, -1.0, 0.0, 1.0, 3.0),
        ) { 1.0 / (1.0 + exp(-it)) }
    }

    @Test
    fun `circular and inverse circular operators satisfy numerical enclosures`() {
        checkUnaryNumerical(NonlinearOperator.Sin, RealBox(-1.0, 1.0), doubleArrayOf(-1.0, -0.5, 0.0, 0.5, 1.0)) {
            sin(it)
        }
        checkUnaryNumerical(NonlinearOperator.Cos, RealBox(-1.0, 1.0), doubleArrayOf(-1.0, -0.5, 0.0, 0.5, 1.0)) {
            cos(it)
        }
        checkUnaryNumerical(NonlinearOperator.Tan, RealBox(-0.8, 0.8), doubleArrayOf(-0.8, -0.3, 0.0, 0.4, 0.8)) {
            tan(it)
        }
        checkUnaryNumerical(NonlinearOperator.Asin, RealBox(-0.8, 0.8), doubleArrayOf(-0.8, -0.3, 0.0, 0.4, 0.8)) {
            asin(it)
        }
        checkUnaryNumerical(NonlinearOperator.Acos, RealBox(-0.8, 0.8), doubleArrayOf(-0.8, -0.3, 0.0, 0.4, 0.8)) {
            acos(it)
        }
        checkUnaryNumerical(NonlinearOperator.Atan, RealBox(-2.0, 2.0), doubleArrayOf(-2.0, -0.5, 0.0, 0.5, 2.0)) {
            atan(it)
        }
    }

    @Test
    fun `hyperbolic and inverse hyperbolic operators satisfy numerical enclosures`() {
        checkUnaryNumerical(NonlinearOperator.Sinh, RealBox(-2.0, 2.0), doubleArrayOf(-2.0, -0.5, 0.0, 0.5, 2.0)) {
            sinh(it)
        }
        checkUnaryNumerical(NonlinearOperator.Cosh, RealBox(-2.0, 2.0), doubleArrayOf(-2.0, -0.5, 0.0, 0.5, 2.0)) {
            cosh(it)
        }
        checkUnaryNumerical(NonlinearOperator.Tanh, RealBox(-2.0, 2.0), doubleArrayOf(-2.0, -0.5, 0.0, 0.5, 2.0)) {
            tanh(it)
        }
        checkUnaryNumerical(NonlinearOperator.Asinh, RealBox(-2.0, 2.0), doubleArrayOf(-2.0, -0.5, 0.0, 0.5, 2.0)) {
            asinh(it)
        }
        checkUnaryNumerical(NonlinearOperator.Acosh, RealBox(1.1, 4.0), doubleArrayOf(1.1, 1.5, 2.5, 4.0)) { acosh(it) }
        checkUnaryNumerical(NonlinearOperator.Atanh, RealBox(-0.8, 0.8), doubleArrayOf(-0.8, -0.3, 0.0, 0.4, 0.8)) {
            atanh(it)
        }
    }

    @Test
    fun `product satisfies numerical enclosures`() {
        val pArgs = listOf(RealBox(-1.0, 2.0), RealBox(0.5, 3.0))
        val pFwd = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Product, pArgs)
        val pCuts = NonlinearFunctionTable.estimatorsNumerical(NonlinearOperator.Product, pArgs, pFwd)
        assertEquals(4, pCuts.size)
        for (x in doubleArrayOf(-1.0, 0.5, 2.0)) {
            for (z in doubleArrayOf(0.5, 1.5, 3.0)) {
                assertTrue(x * z in pFwd)
                for (c in pCuts) assertTrue(c.violation(doubleArrayOf(x, z), x * z) <= 1e-9)
            }
        }
    }

    @Test
    fun `quotient satisfies numerical enclosures`() {
        val qArgs = listOf(RealBox(-2.0, 4.0), RealBox(0.5, 2.0))
        val qFwd = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Quotient, qArgs)
        val qCuts = NonlinearFunctionTable.estimatorsNumerical(NonlinearOperator.Quotient, qArgs, qFwd)
        assertEquals(4, qCuts.size)
        for (u in doubleArrayOf(-2.0, 1.0, 4.0)) {
            for (v in doubleArrayOf(0.5, 1.0, 2.0)) {
                assertTrue(u / v in qFwd)
                for (c in qCuts) assertTrue(c.violation(doubleArrayOf(u, v), u / v) <= 1e-9)
            }
        }
    }

    @Test
    fun `variable power satisfies numerical enclosures`() {
        val vpArgs = listOf(RealBox(1.5, 3.0), RealBox(0.5, 2.0))
        val vpFwd = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, vpArgs)
        val vpCuts = NonlinearFunctionTable.estimatorsNumerical(
            NonlinearOperator.VariablePower, vpArgs, vpFwd, doubleArrayOf(2.0, 1.0),
        )
        assertTrue(vpCuts.isNotEmpty())
        for (x in doubleArrayOf(1.5, 2.0, 3.0)) {
            for (z in doubleArrayOf(0.5, 1.0, 2.0)) {
                val y = x.pow(z)
                assertTrue(y in vpFwd)
                for (c in vpCuts) assertTrue(c.violation(doubleArrayOf(x, z), y) <= 1e-9)
            }
        }
        val vpBwd = NonlinearFunctionTable.backwardNumerical(
            NonlinearOperator.VariablePower, vpArgs, RealBox(3.99, 4.01),
        )
        assertNotNull(vpBwd)
        assertTrue(2.0 in vpBwd[0] && 2.0 in vpBwd[1])
    }

    @Test
    fun `atan2 satisfies numerical enclosures`() {
        val a2Op = NonlinearOperator.Atan2()
        val a2Args = listOf(RealBox(0.5, 2.0), RealBox(0.5, 2.0))
        val a2Fwd = NonlinearFunctionTable.forwardNumerical(a2Op, a2Args)
        val a2Cuts = NonlinearFunctionTable.estimatorsNumerical(a2Op, a2Args, a2Fwd, doubleArrayOf(1.0, 1.0))
        assertTrue(a2Cuts.isNotEmpty())
        for (y in doubleArrayOf(0.5, 1.0, 2.0)) {
            for (x in doubleArrayOf(0.5, 1.0, 2.0)) {
                val ang = atan2(y, x)
                assertTrue(ang in a2Fwd)
                for (c in a2Cuts) assertTrue(c.violation(doubleArrayOf(y, x), ang) <= 1e-9)
            }
        }
    }

    @Test
    fun `euclidean norm satisfies numerical enclosures`() {
        val nOp = NonlinearOperator.EuclideanNorm(2)
        val nArgs = listOf(RealBox(-2.0, 3.0), RealBox(1.0, 4.0))
        val nFwd = NonlinearFunctionTable.forwardNumerical(nOp, nArgs)
        val nCuts = NonlinearFunctionTable.estimatorsNumerical(nOp, nArgs, nFwd, doubleArrayOf(1.0, 2.0))
        assertTrue(nCuts.size >= 5)
        for (x in doubleArrayOf(-2.0, 0.0, 3.0)) {
            for (z in doubleArrayOf(1.0, 2.0, 4.0)) {
                val r = hypot(x, z)
                assertTrue(r in nFwd)
                for (c in nCuts) assertTrue(c.violation(doubleArrayOf(x, z), r) <= 1e-9)
            }
        }
    }

    @Test
    fun `minimum satisfies numerical enclosures`() {
        val minOp = NonlinearOperator.Minimum(2)
        val minFwd = NonlinearFunctionTable.forwardNumerical(minOp, listOf(RealBox(1.0, 5.0), RealBox(2.0, 3.0)))
        assertEquals(RealBox(1.0, 3.0), minFwd)
        val minBwd = NonlinearFunctionTable.backwardNumerical(
            minOp,
            listOf(RealBox(4.0, 5.0), RealBox(1.0, 5.0)),
            RealBox(2.0, 2.5),
        )
        assertNotNull(minBwd)
        assertTrue(minBwd[1].upper <= 2.5)
    }

    @Test
    fun `maximum satisfies numerical enclosures`() {
        val maxOp = NonlinearOperator.Maximum(2)
        val maxFwd = NonlinearFunctionTable.forwardNumerical(maxOp, listOf(RealBox(1.0, 2.0), RealBox(0.0, 5.0)))
        assertEquals(RealBox(1.0, 5.0), maxFwd)
        val maxBwd = NonlinearFunctionTable.backwardNumerical(
            maxOp,
            listOf(RealBox(1.0, 2.0), RealBox(0.0, 5.0)),
            RealBox(3.0, 4.0),
        )
        assertNotNull(maxBwd)
        assertTrue(maxBwd[1].lower >= 3.0)
    }

    @Test
    fun `cosine at fixed 1e100 yields tight outward enclosure via Payne-Hanek`() {
        val fwd = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Cos, listOf(RealBox.point(1e100)))
        assertTrue(fwd.isBounded && fwd.width < 1e-12, "expected tight cos(1e100) enclosure, got $fwd")
        val ref = kotlin.math.cos(1e100)
        assertTrue(ref in fwd.lower - 1e-12..fwd.upper + 1e-12, "expected cos(1e100)=$ref in $fwd")
    }

    @Test
    fun `domain violations refute backward propagation cleanly`() {
        fun bwd(op: NonlinearOperator, arg: RealBox, img: RealBox) =
            NonlinearFunctionTable.backwardNumerical(op, listOf(arg), img)
        assertNull(bwd(NonlinearOperator.Log, RealBox(-2.0, 0.0), RealBox.ENTIRE))
        assertNull(bwd(NonlinearOperator.Sqrt, RealBox(-3.0, -1.0), RealBox.ENTIRE))
        assertNull(bwd(NonlinearOperator.Exp, RealBox.ENTIRE, RealBox(-5.0, 0.0)))
        assertNull(bwd(NonlinearOperator.Asin, RealBox(2.0, 3.0), RealBox.ENTIRE))
        assertNull(bwd(NonlinearOperator.Acosh, RealBox(0.0, 0.5), RealBox.ENTIRE))
        assertNull(bwd(NonlinearOperator.Atanh, RealBox(1.0, 2.0), RealBox.ENTIRE))
        assertNull(bwd(NonlinearOperator.Logistic, RealBox.ENTIRE, RealBox(1.0, 2.0)))
        assertNull(bwd(NonlinearOperator.Cosh, RealBox.ENTIRE, RealBox(0.0, 0.5)))
    }

    @Test
    fun `all operators satisfy exact certified enclosures and estimators`() {
        val arith = TranscendentalArithmetic()
        fun q(n: Long, d: Long = 1L) = BigFraction.of(bigIntOf(n), bigIntOf(d))
        val sym = listOf(q(-1, 2), q(0), q(1, 2))
        val symBox = ExactBox(q(-1, 2), q(1, 2))
        val pos = listOf(q(1, 2), q(1), q(2))
        val posBox = ExactBox(q(1, 2), q(2))

        checkUnaryExact(NonlinearOperator.Square, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Reciprocal, posBox, pos, arith)
        checkUnaryExact(NonlinearOperator.IntPower(3), symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Sqrt, posBox, pos, arith)
        checkUnaryExact(NonlinearOperator.RationalPower(q(3, 2)), posBox, pos, arith)
        checkUnaryExact(NonlinearOperator.SignedPower(q(3, 2)), symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Exp, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.ExpBase(q(2)), symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Log, posBox, pos, arith)
        checkUnaryExact(NonlinearOperator.LogBase(q(2)), posBox, pos, arith)
        checkUnaryExact(NonlinearOperator.Logistic, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Sin, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Cos, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Tan, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Asin, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Acos, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Atan, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Sinh, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Cosh, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Tanh, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Asinh, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Acosh, ExactBox(q(3, 2), q(3)), listOf(q(3, 2), q(2), q(3)), arith)
        checkUnaryExact(NonlinearOperator.Atanh, symBox, sym, arith)
        checkUnaryExact(NonlinearOperator.Abs, symBox, sym, arith)

        // Exact multivariate checks
        val pCuts = NonlinearFunctionTable.estimatorsExact(
            NonlinearOperator.Product, listOf(symBox, posBox), ExactBox(q(-1), q(1)), null, arith,
        )
        assertEquals(4, pCuts.size)
        val vpCuts = NonlinearFunctionTable.estimatorsExact(
            NonlinearOperator.VariablePower, listOf(ExactBox(q(3, 2), q(2)), ExactBox(q(1, 2), q(3, 2))),
            ExactBox(q(1), q(4)), listOf(q(7, 4), q(1)), arith,
        )
        assertTrue(vpCuts.isNotEmpty())
        val a2Cuts = NonlinearFunctionTable.estimatorsExact(
            NonlinearOperator.Atan2(), listOf(posBox, posBox), ExactBox(q(0), q(2)), listOf(q(1), q(1)), arith,
        )
        assertTrue(a2Cuts.isNotEmpty())
        val nCuts = NonlinearFunctionTable.estimatorsExact(
            NonlinearOperator.EuclideanNorm(2), listOf(posBox, posBox), ExactBox(q(0), q(4)), null, arith,
        )
        assertTrue(nCuts.size >= 5)
    }

    @Test
    fun `variable power preserves negative base with integer exponents in unfixed interval`() {
        val base = RealBox.point(-2.0)
        val exp = RealBox(2.0, 3.0)
        val numImg = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(base, exp))
        assertFalse(numImg.isEmpty)
        assertTrue(4.0 in numImg, "expected 4.0 in $numImg")
        assertTrue(-8.0 in numImg, "expected -8.0 in $numImg")

        val noInt = NonlinearFunctionTable.forwardNumerical(
            NonlinearOperator.VariablePower,
            listOf(base, RealBox(2.2, 2.8)),
        )
        assertTrue(noInt.isEmpty)

        val arith = TranscendentalArithmetic()
        fun q(n: Long) = BigFraction.of(bigIntOf(n), bigIntOf(1L))
        val exactImg = NonlinearFunctionTable.forwardExact(
            NonlinearOperator.VariablePower,
            listOf(ExactBox.point(q(-2)), ExactBox(q(2), q(3))),
            arith,
        )
        assertFalse(exactImg.isEmpty)
        assertTrue(q(4) in exactImg, "expected 4 in $exactImg")
        assertTrue(q(-8) in exactImg, "expected -8 in $exactImg")
    }

    @Test
    fun `exact backward powers find whole roots exactly`() {
        val operators = listOf(NonlinearOperator.Square to 9L, NonlinearOperator.IntPower(3) to 27L)

        val roots = operators.map { (op, power) ->
            NonlinearFunctionTable.backwardExact(
                op,
                listOf(ExactBox(BigFraction.ZERO, null)),
                ExactBox.point(BigFraction.ofLong(power)),
                TranscendentalArithmetic(),
            )
        }

        assertEquals(List(2) { listOf(ExactBox.point(BigFraction.ofLong(3))) }, roots)
    }

    @Test
    fun `exact backward product bounds a factor when the other takes both signs`() {
        val signed = ExactBox(BigFraction.ofLong(-2), BigFraction.ofLong(3))
        val operands = NonlinearFunctionTable.backwardExact(
            NonlinearOperator.Product,
            listOf(ExactBox(BigFraction.ZERO, BigFraction.ofLong(10)), signed),
            ExactBox.point(BigFraction.ofLong(6)),
            TranscendentalArithmetic(),
        )

        val expected = listOf(
            ExactBox(BigFraction.ofLong(2), BigFraction.ofLong(10)),
            ExactBox(BigFraction.of(3L, 5L), BigFraction.ofLong(3)),
        )
        assertEquals(expected, operands)
    }

    @Test
    fun `exact sqrt singleton zero and int min power estimators are sound`() {
        val arith = TranscendentalArithmetic()
        val zeroCuts = NonlinearFunctionTable.estimatorsExact(
            NonlinearOperator.Sqrt,
            listOf(ExactBox.point(BigFraction.ZERO)),
            ExactBox.point(BigFraction.ZERO),
            listOf(BigFraction.ZERO),
            arith,
        )
        assertTrue(zeroCuts.isEmpty())

        val numCuts = NonlinearFunctionTable.estimatorsNumerical(
            NonlinearOperator.IntPower(Int.MIN_VALUE),
            listOf(RealBox(1.0, 1.000000001)),
            RealBox(0.0, 2.0),
            doubleArrayOf(1.0000000005),
        )
        assertTrue(numCuts.isNotEmpty())
        for (cut in numCuts) {
            assertTrue(cut.violation(doubleArrayOf(1.0), 1.0) <= 1e-9, "Cut $cut violated at (1, 1)")
        }

        val largeOddCuts = NonlinearFunctionTable.estimatorsNumerical(
            NonlinearOperator.VariablePower,
            listOf(RealBox(-1.0, 1.0), RealBox.point(2147483649.0)),
            RealBox(-1.0, 1.0),
            doubleArrayOf(0.0, 2147483649.0),
        )
        for (cut in largeOddCuts) {
            assertTrue(
                cut.violation(doubleArrayOf(-1.0, 2147483649.0), -1.0) <= 1e-9,
                "Cut $cut excluded valid point (-1, -1)",
            )
        }
    }

    @Test
    fun `euclidean norm backward propagation tightens unbounded coordinate from finite peers`() {
        val mixed = assertNotNull(
            NonlinearFunctionTable.backwardNumerical(
                NonlinearOperator.EuclideanNorm(3),
                listOf(RealBox.ENTIRE, RealBox(3.0, 3.0), RealBox(0.0, 0.0)),
                RealBox(5.0, 5.0),
            ),
        )

        assertTrue(mixed[0].lower >= -4.0001 && mixed[0].upper <= 4.0001)
        assertTrue(4.0 in mixed[0] && -4.0 in mixed[0])
    }

    @Test
    fun `euclidean norm backward propagation honors cancellation through step callback`() {
        val wideArgs = List(10_000) { RealBox(0.0, 1.0) }
        var polls = 0
        val sentinel = IllegalStateException("stop")

        val caught = kotlin.runCatching {
            NonlinearFunctionTable.backwardNumerical(
                NonlinearOperator.EuclideanNorm(wideArgs.size),
                wideArgs,
                RealBox(0.0, 1.0),
            ) {
                if (++polls > 50) throw sentinel
            }
        }.exceptionOrNull()

        assertEquals(sentinel, caught)
    }
}
