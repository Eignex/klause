package com.eignex.klause.lp.engine

import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpScalingTest {

    @Test
    fun `the power of two view should map structural and logical coordinates`() {
        val model = mixedScaleModel()

        val view = LpScalingView.create(model)

        assertTrue(view.applied)
        assertTrue(view.metrics.afterMatrixRatio < view.metrics.beforeMatrixRatio)
        for (row in 0 until model.m) {
            assertEquals(-view.rowExponents[row], view.columnExponents[model.n + row])
        }
        for (column in 0 until model.n) {
            var k = view.colPtr[column]
            model.forEachInColumnD(column) { row, source ->
                val expected = source * 2.0.pow(view.rowExponents[row] + view.columnExponents[column])
                assertEquals(expected, view.colVal[k++], 0.0)
            }
        }
        val structural = 1.25
        assertEquals(
            structural * 2.0.pow(view.columnExponents[0]),
            view.sourceCoordinate(0, structural),
            0.0,
        )
        val scaledDual = -0.75
        assertEquals(scaledDual * 2.0.pow(view.rowExponents[0]), view.sourceDual(0, scaledDual), 0.0)
        val scaledDirection = DoubleArray(model.numVars) { it + 0.5 }
        for (column in scaledDirection.indices) {
            assertEquals(
                scaledDirection[column] * 2.0.pow(view.columnExponents[column]),
                view.sourceCoordinate(column, scaledDirection[column]),
                0.0,
            )
        }
    }

    @Test
    fun `logical costs and bounds should use the reciprocal row scale`() {
        val source = exactModel(
            listOf(exactColumn(0L, 8L), exactColumn(0L, 8L), exactColumn(0L, 16L)),
            matrix = listOf(listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1.0 / 1_048_576.0))), exactEntries(1_048_576L)),
            rhs = longArrayOf(4L),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(3L), ExactLpNumber.of(5L), ExactLpNumber.of(7L)),
                constant = ExactLpNumber.of(11L),
                scale = ExactLpNumber.of(2L),
                externalConstant = ExactLpNumber.of(13L),
            ),
        )
        val model = requireNotNull(LpExactState(source).toWorkingModel())

        val view = LpScalingView.create(model)
        val logical = model.n
        val factor = 2.0.pow(view.columnExponents[logical])

        assertTrue(view.applied)
        assertEquals(-view.rowExponents[0], view.columnExponents[logical])
        assertEquals(model.costD(logical) * factor, view.costD(logical), 0.0)
        assertEquals(model.upperD(logical) / factor, view.upperD(logical), 0.0)
        assertEquals(model.objConstantD, 11.0)
        assertEquals(model.objectiveD(model.objConstantD), 18.5)
    }

    @Test
    fun `free and upper only source bounds should map through structural scales`() {
        val builder = LpBuilder()
        val free = builder.addRealVar(null, null, cost = -2.0)
        val upperOnly = builder.addRealVar(null, 8.0, cost = 3.0)
        builder.addRealRow(
            intArrayOf(free, upperOnly),
            doubleArrayOf(1e-6, 1e6),
            Relation.LE,
            4.0,
        )
        val model = builder.build(Sense.MINIMIZE)

        val view = LpScalingView.create(model)

        assertTrue(view.applied)
        for (column in intArrayOf(free, upperOnly)) {
            val factor = 2.0.pow(view.columnExponents[column])
            assertEquals(model.lowerD(column) / factor, view.lowerD(column), 0.0)
            assertEquals(model.upperD(column) / factor, view.upperD(column), 0.0)
            assertEquals(model.costD(column) * factor, view.costD(column), 0.0)
        }
    }

    @Test
    fun `nonfinite matrix input should fall back atomically`() {
        val view = LpScalingView.create(singleRealRowLp(doubleArrayOf(Double.NaN, 1_000_000.0), Relation.LE, 1.0) {
            addRealVar(0.0, 1.0)
            addRealVar(0.0, 1.0)
        })

        assertFalse(view.applied)
        assertTrue(view.metrics.eligible)
        assertEquals(LpScalingDecline.NONFINITE_SOURCE, view.metrics.decline)
        assertTrue(view.rowExponents.all { it == 0 })
        assertTrue(view.columnExponents.all { it == 0 })
    }

    @Test
    fun `exact projection loss should not be reported as safe scaling`() {
        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2000))
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(exactEntries(1_000_000L)),
            listOf(tiny),
            listOf(exactColumn(0L, 1L), exactColumn(0L)),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero)),
        )
        val model = requireNotNull(LpExactState(source).toWorkingModel())

        val view = LpScalingView.create(model)
        val disabled = LpScalingView.create(model, LpScalingOptions(enabled = false))

        assertFalse(view.applied)
        assertEquals(LpScalingDecline.PROJECTION_LOSS, view.metrics.decline)
        assertEquals(LpScalingDecline.DISABLED, requireNotNull(disabled.refresh(model)).metrics.decline)
    }

    @Test
    fun `exact bound width should be formed before scaling`() {
        val source = exactModel(
            listOf(exactColumn(9007199254740992L, 9007199254740993L), exactColumn(0L, 1L), exactColumn(0L)),
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1e-6))), listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1e6))),
            ),
            rhs = longArrayOf(0L),
        )
        val view = LpScalingView.create(requireNotNull(LpExactState(source).toWorkingModel()))

        assertTrue(view.applied)
        assertEquals(2.0.pow(-view.columnExponents[0]), view.boundRangeD(0), 0.0)
    }

    @Test
    fun `retained bound scaling should visit only changed columns`() {
        for (enabled in listOf(false, true)) {
            val builder = LpBuilder()
            val columns = IntArray(32) { builder.addRealVar(0.0, 8.0, cost = 1.0) }
            builder.addRealRow(
                intArrayOf(columns.first(), columns.last()),
                doubleArrayOf(1.0 / 1_048_576.0, 1_048_576.0),
                Relation.GE,
                1.0,
            )
            val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            val original = assertNotNull(trail.state.ownerWorkingModel())
            val view = LpScalingView.create(original, LpScalingOptions(enabled = enabled))
            assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.of(3L)), 0L))

            val next = assertNotNull(view.refresh(assertNotNull(trail.state.ownerWorkingModel())))

            assertEquals(3.0 * 2.0.pow(-view.columnExponents[0]), next.upperD(0))
            assertEquals(8.0 * 2.0.pow(-view.columnExponents[0]), view.upperD(0))
            assertTrue(next.metrics.work <= original.numVars + 3L)
            for (column in 1 until original.numVars) assertEquals(view.upperD(column), next.upperD(column))
        }
    }

    @Test
    fun `retained objective scaling should update costs and source units without visiting bounds`() {
        for (enabled in listOf(false, true)) {
            val trail = LpBoundTrail(assertNotNull(mixedScaleModel().authoritativeModel()))
            val original = assertNotNull(trail.state.ownerWorkingModel())
            val view = LpScalingView.create(original, LpScalingOptions(enabled = enabled))
            val objective = ExactLpObjective(
                List(original.numVars) { if (it == 0) ExactLpNumber.of(4L) else trail.state.model.objective.cost(it) },
                constant = ExactLpNumber.of(19L),
            )
            assertTrue(trail.replaceObjective(objective))

            val next = assertNotNull(view.refresh(assertNotNull(trail.state.ownerWorkingModel())))

            assertEquals(4.0 * 2.0.pow(view.columnExponents[0]), next.costD(0))
            assertEquals(19.0, next.source.objConstantD)
            assertTrue(next.metrics.work <= original.numVars + 2L)
            for (column in 0 until original.numVars) {
                assertEquals(view.lowerD(column), next.lowerD(column))
                assertEquals(view.upperD(column), next.upperD(column))
            }
        }
    }

    @Test
    fun `retained scaling should decline a newly underflowed bound atomically`() {
        val trail = LpBoundTrail(assertNotNull(mixedScaleModel().authoritativeModel()))
        val view = LpScalingView.create(assertNotNull(trail.state.ownerWorkingModel()))
        assertTrue(view.applied)
        val before = listOf(view.rhsD(0), view.costD(0), view.lowerD(0), view.upperD(0))
        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2000))
        assertTrue(trail.assertBound(0, true, ExactLpSide(tiny), 0L))

        assertNull(view.refresh(assertNotNull(trail.state.ownerWorkingModel())))

        assertEquals(before, listOf(view.rhsD(0), view.costD(0), view.lowerD(0), view.upperD(0)))
    }

    @Test
    fun `scope and auxiliary refresh should bind their own exact source and active vectors`() {
        for (enabled in listOf(false, true)) {
            val trail = LpBoundTrail(assertNotNull(mixedScaleModel().authoritativeModel()))
            val original = assertNotNull(trail.state.toWorkingModel())
            val view = LpScalingView.create(original, LpScalingOptions(enabled = enabled))
            assertTrue(trail.push())
            val scoped = assertNotNull(trail.state.toWorkingModel())
            val pushed = assertNotNull(view.refresh(scoped))
            assertSame(scoped, pushed.source)
            assertSame(trail.state, pushed.source.exactState)
            val lower = ExactLpSide(ExactLpNumber.of(1L))
            val upper = ExactLpSide(ExactLpNumber.of(6L))
            val working = LpWorkingModel.overrides(
                trail.state,
                objective = ExactLpObjective(List(trail.state.model.numVars) { ExactLpNumber.of(4L) }),
                bounds = List(trail.state.model.numVars) { ExactLpBounds(lower, if (it == 1) null else upper) },
                rhs = listOf(ExactLpNumber.of(8L)),
            )
            val model = assertNotNull(working.state.toWorkingModel())

            val next = assertNotNull(pushed.refresh(model))

            assertSame(model, next.source)
            assertSame(working.state, next.source.exactState)
            assertEquals(8.0 * 2.0.pow(view.rowExponents[0]), next.rhsD(0))
            for (j in 0 until model.numVars) {
                assertEquals(4.0 * 2.0.pow(view.columnExponents[j]), next.costD(j))
                assertEquals(2.0.pow(-view.columnExponents[j]), next.lowerD(j))
                val expectedUpper = if (enabled && j == 1) 0.0 else model.upperD(j) * 2.0.pow(-view.columnExponents[j])
                assertEquals(expectedUpper, next.upperD(j))
                assertEquals(view.costD(j).toRawBits(), pushed.costD(j).toRawBits())
                assertEquals(view.lowerD(j).toRawBits(), pushed.lowerD(j).toRawBits())
                assertEquals(view.upperD(j).toRawBits(), pushed.upperD(j).toRawBits())
            }
            assertEquals(view.metrics.copy(work = next.metrics.work), next.metrics)
            assertTrue(next.metrics.work < view.metrics.work)
        }
    }

    @Test
    fun `numerical scaling view should read binary64 bound range and ignore exact projection loss`() {
        val wideBounds = exactModel(
            listOf(exactColumn(9007199254740992L, 9007199254740993L), exactColumn(0L, 1L), exactColumn(0L)),
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1e-6))),
                listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1e6))),
            ),
            rhs = longArrayOf(0L),
        )
        val wideView = LpScalingView.create(
            requireNotNull(LpExactState(wideBounds).toWorkingModel()),
            LpScalingOptions(numericalMode = true),
        )
        assertTrue(wideView.applied)
        assertEquals(0.0, wideView.boundRangeD(0), 0.0)

        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2000))
        val zero = ExactLpNumber.of(0L)
        val tinyRhs = ExactLpModel(
            listOf(exactEntries(1_000_000L)),
            listOf(tiny),
            listOf(exactColumn(0L, 1L), exactColumn(0L)),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero)),
        )
        val tinyView = LpScalingView.create(
            requireNotNull(LpExactState(tinyRhs).toWorkingModel()),
            LpScalingOptions(numericalMode = true),
        )
        assertTrue(tinyView.applied)
    }

    @Test
    fun `tracked scaling refreshes preserve snapshots and match fresh scaling across single-column updates`() {
        for (enabled in listOf(false, true)) {
            val columnCount = 300
            val builder = LpBuilder()
            val columns = IntArray(columnCount) { index ->
                if (index % 5 == 0) builder.addRealVar(null, null, cost = 1.0)
                else builder.addRealVar(0.0, 64.0, cost = 2.0)
            }
            builder.addRealRow(
                intArrayOf(columns.first(), columns.last()),
                doubleArrayOf(1.0 / 1_048_576.0, 1_048_576.0),
                Relation.GE,
                1.0,
            )
            val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            val rootModel = assertNotNull(trail.state.ownerWorkingModel())
            val rootView = LpScalingView.create(rootModel, LpScalingOptions(enabled = enabled))
            assertEquals(enabled, rootView.applied)

            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))
            val model1 = assertNotNull(trail.state.ownerWorkingModel())
            val view1 = assertNotNull(rootView.refresh(model1))

            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.of(16L)), 2L))
            assertTrue(trail.assertBound(270, false, ExactLpSide(ExactLpNumber.of(6L)), 3L))
            assertTrue(trail.assertBound(270, true, ExactLpSide(ExactLpNumber.of(24L)), 4L))
            val modelA = assertNotNull(trail.state.ownerWorkingModel())
            val viewA = assertNotNull(view1.refresh(modelA))

            assertTrue(trail.pop(1))
            val resetModel = assertNotNull(trail.state.ownerWorkingModel())
            val resetView = assertNotNull(viewA.refresh(resetModel))

            assertTrue(trail.push())
            assertTrue(trail.assertBound(299, true, ExactLpSide(ExactLpNumber.of(12L)), 5L))
            val modelB = assertNotNull(trail.state.ownerWorkingModel())
            val viewB = assertNotNull(resetView.refresh(modelB))

            assertTrue(rootView.sharesCostsWith(view1))
            assertTrue(rootView.sharesCostsWith(viewA))
            assertTrue(rootView.sharesCostsWith(resetView))
            assertTrue(rootView.sharesCostsWith(viewB))

            for ((model, view) in listOf(
                rootModel to rootView,
                model1 to view1,
                modelA to viewA,
                resetModel to resetView,
                modelB to viewB,
            )) {
                for (j in 0 until model.numVars) {
                    val scale = 2.0.pow(-view.columnExponents[j])
                    val expectedLower = if (model.hasFiniteLower(j)) model.lowerD(j) * scale else 0.0
                    val expectedUpper = if (model.hasFiniteUpper(j)) model.upperD(j) * scale else 0.0
                    assertEquals(expectedLower.toRawBits(), view.lowerD(j).toRawBits())
                    assertEquals(expectedUpper.toRawBits(), view.upperD(j).toRawBits())
                    assertEquals((model.costD(j) * 2.0.pow(view.columnExponents[j])).toRawBits(),
                        view.costD(j).toRawBits())
                }
            }
        }
    }

    @Test
    fun `repeated single-column scaling refreshes stay within sublinear work bounds`() {
        for (enabled in listOf(false, true)) {
            val columnCount = 512
            val builder = LpBuilder()
            val columns = IntArray(columnCount) { builder.addRealVar(0.0, 1024.0, cost = 1.0) }
            builder.addRealRow(
                intArrayOf(columns.first(), columns.last()),
                doubleArrayOf(1.0 / 1_048_576.0, 1_048_576.0),
                Relation.GE,
                1.0,
            )
            val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            val rootModel = assertNotNull(trail.state.ownerWorkingModel())
            val rootView = LpScalingView.create(rootModel, LpScalingOptions(enabled = enabled))
            var currentView = rootView
            var totalWork = 0L

            for (col in 0 until columnCount) {
                val upper = (col and 1) == 1
                val value = if (upper) 512L - (col % 64) else 2L + (col % 32)
                assertTrue(trail.assertBound(col, upper, ExactLpSide(ExactLpNumber.of(value)), col.toLong() + 1L))
                val nextModel = assertNotNull(trail.state.ownerWorkingModel())
                val bound = currentView.refreshWorkBound(nextModel)
                val nextView = assertNotNull(currentView.refresh(nextModel))
                assertTrue(nextView.metrics.work <= bound)
                assertTrue(rootView.sharesCostsWith(nextView))
                totalWork += nextView.metrics.work
                currentView = nextView
            }

            // Full-vector refresh across 512 single-column steps would exceed 512 * 513 (~262k) work.
            assertTrue(totalWork < columnCount.toLong() * 64L)
            for (col in 0 until columnCount) {
                val scale = 2.0.pow(-rootView.columnExponents[col])
                assertEquals(0.0, rootView.lowerD(col))
                assertEquals(1024.0 * scale, rootView.upperD(col))
                val upper = (col and 1) == 1
                val value = (if (upper) 512L - (col % 64) else 2L + (col % 32)).toDouble()
                if (upper) {
                    assertEquals(0.0, currentView.lowerD(col))
                    assertEquals(value * scale, currentView.upperD(col))
                } else {
                    assertEquals(value * scale, currentView.lowerD(col))
                    assertEquals(1024.0 * scale, currentView.upperD(col))
                }
            }
        }
    }

    @Test
    fun `widely ranged objective costs decline cost scaling so small reduced costs remain visible`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, null, cost = 1e15)
        val y = builder.addRealVar(0.0, null, cost = 1.0)
        val z = builder.addRealVar(0.0, null, cost = 2.0)
        builder.addRealRow(intArrayOf(x, y, z), doubleArrayOf(1.0, 1.0, 1.0), Relation.EQ, 1.0)
        val model = builder.build(Sense.MINIMIZE)

        val view = LpScalingView.create(model, LpScalingOptions(numericalMode = true))

        assertEquals(0, view.costExponent)
        val warm = Basis(
            intArrayOf(z),
            arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.FIXED),
        )
        val solved = assertNotNull(
            RevisedSimplex(
                model,
                scalingOptions = LpScalingOptions(numericalMode = true),
                numericalMode = true,
            ).use { it.solve(warm) },
        )
        assertTrue(solved.optimal)
        assertEquals(1.0, solved.primal[y], 1e-6)
        assertEquals(1.0, solved.objective, 1e-6)
    }

    @Test
    fun `scaling declines subnormal vector underflow in both numerical and exact modes`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(-Double.MIN_VALUE, 1.0, cost = 1.0)
        val y = builder.addRealVar(0.0, 1.0, cost = 1.0)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1e6, 1e6), Relation.LE, 2.0 * Double.MIN_VALUE)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.LE, 1.0)
        builder.addRealRow(intArrayOf(y), doubleArrayOf(1.0), Relation.LE, 1.0)
        val model = builder.build(Sense.MINIMIZE)

        val numerical = LpScalingView.create(model, LpScalingOptions(numericalMode = true))
        val exact = LpScalingView.create(model, LpScalingOptions(numericalMode = false))

        assertFalse(numerical.applied)
        assertEquals(LpScalingDecline.UNSAFE_TRANSFORM, numerical.metrics.decline)
        assertFalse(exact.applied)
        assertEquals(LpScalingDecline.UNSAFE_TRANSFORM, exact.metrics.decline)
    }

    @Test
    fun `the view after a failure should normalize only rows of extreme magnitude`() {
        val cleared = (1L shl 52).toDouble()
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 3.0, cost = 1.0)
            val y = addRealVar(0.0, 1.0, cost = 2.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(cleared, -2.0 * cleared), Relation.LE, 5.0 * cleared)
            addRealRow(intArrayOf(x), doubleArrayOf(1024.0), Relation.LE, 2048.0)
        }.build(Sense.MINIMIZE)
        val scaled = LpScalingView.create(model, LpScalingOptions(numericalMode = true))

        val view = LpScalingView.afterFallback(model, scaled.metrics, numericalMode = true)

        assertFalse(view.equilibrated)
        assertContentEquals(doubleArrayOf(0.5, 1024.0, -1.0), view.colVal)
        assertEquals(2.5, view.rhsD(0), 0.0)
        assertEquals(3.0, view.upperD(0), 0.0)
        assertEquals(1.0, view.sourceCoordinate(model.slackCol(0), view.scaleRowResidual(0, 1.0)), 0.0)
    }

    private fun mixedScaleModel(): LpModel =
        singleRealRowLp(doubleArrayOf(1.0 / 1_048_576.0, 1_048_576.0), Relation.GE, 2_097_157.0) {
            addRealVar(5.0, 15.0, cost = 3.0)
            addRealVar(0.0, 4.0, cost = 2.0)
        }
}
