package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IntegerTableauCutsTest {
    @Test
    fun `a combined cut should retain the two shifted input rows in source order`() {
        val builder = LpBuilder()
        val x = builder.addVar(1, 5)
        val y = builder.addVar(1, 5)
        val z = builder.addVar(0, 2)
        builder.addRow(mapOf(x to 1L, y to 1L), Relation.LE, 5)
        builder.addRow(mapOf(z to 1L), Relation.LE, 2)
        builder.addRow(mapOf(x to 1L, y to -1L), Relation.LE, 0)
        val model = builder.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(x, model.slackCol(1), y), Array(model.numVars) { VarStatus.AT_LOWER })

        val cuts = integerTableauCuts(model, basis, doubleArrayOf(2.5, 2.5, 0.0), TableauCutRequest(1, 0))

        val proof = assertNotNull(cuts.gomory.single().tableau)
        assertEquals(listOf(x, y), proof.columns.map { it.column })
        assertEquals(listOf(0, 2), proof.rows.map { it.index })
        assertEquals(listOf(BigFraction.ofLong(5), BigFraction.ZERO), proof.rows.map { it.rhs })
        assertEquals(listOf(listOf(1L, 1L), listOf(1L, -1L)), proof.rows.map { it.terms.copyCoefficients().toList() })
    }

    @Test
    fun `retained tableau cuts should match fresh cuts through nested lower bounds and rollback`() {
        for (ieee in listOf(false, true)) {
            val source = assertNotNull(
                LpBuilder().apply {
                    val x = addVar(3L, 9L, cost = -1L)
                    if (ieee) {
                        addRealRow(intArrayOf(x), doubleArrayOf(2.0), Relation.LE, 11.0)
                    } else {
                        addRow(intArrayOf(x), longArrayOf(2L), Relation.LE, 11L)
                    }
                }.build(Sense.MINIMIZE).authoritativeModel(),
            )
            val trail = LpBoundTrail(source)
            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(4L)), 7L))
            assertTrue(trail.push())
            assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(5L)), 8L))
            for ((depth, lower) in listOf(2 to 5L, 1 to 4L, 0 to 3L)) {
                assertTrue(trail.pop(depth))
                val model = assertNotNull(trail.state.toWorkingModel())
                val fresh = singleRowLp(longArrayOf(2L), Relation.LE, 11L) { addVar(lower, 9L, cost = -1L) }
                val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER))
                for (mir in listOf(false, true)) {
                    val request = TableauCutRequest(8, 8)
                    val cuts = integerTableauCuts(model, basis, doubleArrayOf(5.5), request).family(mir)
                    val expected = integerTableauCuts(fresh, basis, doubleArrayOf(5.5), request).family(mir)

                    assertTrue(cuts.isNotEmpty())
                    assertEquals(expected.map { it.key() }, cuts.map { it.key() })
                    assertEquals(BigFraction.ZERO, model.exactShift(0))
                    for (cut in cuts) {
                        val proof = assertNotNull(cut.tableau)
                        assertEquals(lower, proof.columns.single().lower)
                        assertEquals(BigFraction.ofLong(11L), proof.rows.single().rhs)
                        for (x in lower..5L) assertTrue(cut.coeffs.single() * x >= cut.rhs)
                        assertTrue(cut.coeffs.single() * 5.5 < cut.rhs)
                    }
                }
            }
        }
    }

    @Test
    fun `retained tableau cuts should exclude inactive rows from their rounding proof across pop`() {
        val source = assertNotNull(
            singleRowLp(longArrayOf(2L), Relation.LE, 3L) { addVar(0L, 5L) }.authoritativeModel(),
        )
        val trail = LpBoundTrail(source)
        assertTrue(trail.push())
        assertTrue(trail.suspend(setOf(0L)))
        assertTrue(
            trail.append(
                LpScopedRow(
                    1L,
                    listOf(0 to ExactLpNumber.of(2L)),
                    ExactLpNumber.of(5L),
                    exactColumn(0L),
                ),
                true,
            ),
        )
        for ((depth, row) in listOf(1 to 1, 0 to 0)) {
            assertTrue(trail.pop(depth))
            val model = assertNotNull(trail.state.toWorkingModel())
            val basis = Basis(
                if (row == 1) intArrayOf(model.slackCol(0), 0) else intArrayOf(0, model.slackCol(1)),
                Array(model.numVars) { VarStatus.AT_LOWER },
            )
            val primal = if (row == 1) 2.5 else 1.5

            val cuts = integerTableauCuts(model, basis, doubleArrayOf(primal), TableauCutRequest(8, 0)).gomory

            assertTrue(cuts.isNotEmpty())
            for (cut in cuts) {
                assertEquals(listOf(row), assertNotNull(cut.tableau).rows.map { it.index })
                for (x in 0L..primal.toLong()) assertTrue(cut.coeffs.single() * x >= cut.rhs)
                assertTrue(cut.coeffs.single() * primal < cut.rhs)
            }
        }
    }

    @Test
    fun `tableau candidates should decline a malformed basis and nonfinite primal values`() {
        val model = singleRowLp(longArrayOf(2L), Relation.LE, 3L) { addVar(0L, 5L) }
        for ((headings, primal) in listOf(
            intArrayOf() to 1.5,
            intArrayOf(-1) to 1.5,
            intArrayOf(2) to 1.5,
            intArrayOf(0) to Double.NaN,
            intArrayOf(0) to Double.POSITIVE_INFINITY,
        )) {
            val basis = Basis(headings, Array(model.numVars) { VarStatus.AT_LOWER })

            val cuts = integerTableauCuts(model, basis, doubleArrayOf(primal), TableauCutRequest(8, 0))

            assertTrue(cuts.gomory.isEmpty())
        }
    }

    @Test
    fun `permuted structural and slack slots should produce source valid separating cuts`() {
        val builder = LpBuilder()
        val x = builder.addVar(0, 5)
        val y = builder.addVar(0, 2)
        builder.addRow(mapOf(x to 2L), Relation.LE, 3)
        builder.addRow(mapOf(y to 1L), Relation.LE, 2)
        val model = builder.build(Sense.MINIMIZE)
        val primal = doubleArrayOf(1.5, 0.0)
        for (headings in listOf(intArrayOf(x, model.slackCol(1)), intArrayOf(model.slackCol(1), x))) {
            val basis = Basis(headings, Array(model.n + model.m) { VarStatus.AT_LOWER })
            for (mir in listOf(false, true)) {
                val cuts = integerTableauCuts(model, basis, primal, TableauCutRequest(8, 8)).family(mir)

                assertTrue(cuts.isNotEmpty())
                assertTrue(
                    cuts.any { cut -> cut.cols.indices.sumOf { cut.coeffs[it] * primal[cut.cols[it]] } < cut.rhs },
                )
                for (xi in 0L..1L) {
                    for (yi in 0L..2L) {
                        val point = longArrayOf(xi, yi)
                        for (cut in cuts) {
                            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * point[cut.cols[it]] }
                            assertTrue(lhs >= cut.rhs)
                        }
                    }
                }
            }
        }
    }

    @Test
    fun `a dependent candidate basis should decline without producing cuts`() {
        val builder = LpBuilder()
        val x = builder.addVar(0, 5)
        builder.addRow(mapOf(x to 2L), Relation.LE, 3)
        builder.addRow(mapOf(x to 1L), Relation.LE, 2)
        val model = builder.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(x, x), Array(3) { VarStatus.AT_LOWER })

        val cuts = integerTableauCuts(model, basis, doubleArrayOf(1.5), TableauCutRequest(8, 0)).gomory

        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `continuous and synthetic lower bounds should decline at the tableau entry point`() {
        for (continuous in listOf(false, true)) {
            val model = singleRowLp(longArrayOf(2L), Relation.LE, 3L) {
                if (continuous) addRealVar(0.0, 3.0) else addFreeVar(null, null)
            }

            val cuts = integerTableauCuts(
                model,
                Basis(intArrayOf(0), Array(2) { VarStatus.AT_LOWER }),
                doubleArrayOf(1.5),
                TableauCutRequest(1, 0),
            ).gomory

            assertTrue(cuts.isEmpty())
        }
    }

    @Test
    fun `a shared extraction should return the cuts of each family requested alone`() {
        val builder = LpBuilder()
        val x = builder.addVar(0, 5)
        val y = builder.addVar(0, 5)
        builder.addRow(mapOf(x to 2L), Relation.LE, 3)
        builder.addRow(mapOf(y to 2L), Relation.LE, 5)
        val model = builder.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(x, y), Array(model.numVars) { VarStatus.AT_LOWER })
        val primal = doubleArrayOf(1.5, 2.5)
        val gomory = integerTableauCuts(model, basis, primal, TableauCutRequest(1, 0)).gomory
        val mir = integerTableauCuts(model, basis, primal, TableauCutRequest(0, 8)).mir

        val shared = integerTableauCuts(model, basis, primal, TableauCutRequest(1, 8))

        assertEquals(1, shared.metrics.factorizations)
        assertEquals(gomory.map { it.key() }, shared.gomory.map { it.key() })
        assertEquals(mir.map { it.key() }, shared.mir.map { it.key() })
    }

    @Test
    fun `mixed integer gmi should separate continuous fractional models in numerical mode`() {
        assertMixedIntegerGmiSeparates(numerical = true)
    }

    @Test
    fun `mixed integer gmi should separate continuous fractional models in exact mode`() {
        assertMixedIntegerGmiSeparates(numerical = false)
    }

    private fun assertMixedIntegerGmiSeparates(numerical: Boolean) {
        // min x + 2*y s.t. x + y >= 1.5, x in [0, 5] integer, y in [0, 5] continuous.
        // LP optimum is x = 1.5, y = 0 (obj 1.5); integer feasible points include (1, 0.5) and (2, 0).
        val model = LpBuilder().apply {
            val x = addVar(0L, 5L, cost = 1L)
            val y = addRealVar(0.0, 5.0, cost = 2.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.GE, 1.5)
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model).use { simplex ->
            val sol = assertNotNull(simplex.solve())
            assertTrue(sol.optimal)
            val res = mixedIntegerTableauCuts(
                model = model,
                basis = sol.basis,
                primal = sol.primal,
                maxCuts = 4,
                numericalMode = numerical,
                globalBoundsOnly = true,
                live = simplex.liveTableauRowSource(sol.basis),
            )

            assertTrue(res.cuts.isNotEmpty())
            for (cut in res.cuts) {
                val lpLhs = cut.columns.indices.sumOf { cut.coefficients[it] * sol.primal[cut.columns[it]] }
                assertTrue(lpLhs > cut.rhs + 1e-6)
                for ((xi, yi) in listOf(1.0 to 0.5, 2.0 to 0.0, 0.0 to 1.5, 1.0 to 2.0)) {
                    val pt = doubleArrayOf(xi, yi)
                    val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * pt[cut.columns[it]] }
                    assertTrue(lhs <= cut.rhs + 1e-6)
                }
            }
        }
    }

    @Test
    fun `mixed integer gmi should separate an integer column with an open lower bound`() {
        // min -x s.t. 2*x <= 3, x in (-inf, 5] integer -> LP optimum x = 1.5, valid cut x <= 1.
        val model = LpBuilder().apply {
            val x = addFreeVar(null, 5L, cost = -1L)
            addRow(intArrayOf(x), longArrayOf(2L), Relation.LE, 3L)
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model).use { simplex ->
            val sol = assertNotNull(simplex.solve())
            val res = mixedIntegerTableauCuts(
                model = model,
                basis = sol.basis,
                primal = sol.primal,
                maxCuts = 4,
                numericalMode = true,
                globalBoundsOnly = true,
                live = simplex.liveTableauRowSource(sol.basis),
            )

            assertTrue(res.cuts.isNotEmpty())
            val cut = res.cuts.single()
            assertTrue(cut.coefficients.single() * 1.5 > cut.rhs + 1e-6)
            for (x in listOf(-10.0, -1.0, 0.0, 1.0)) {
                assertTrue(cut.coefficients.single() * x <= cut.rhs + 1e-6)
            }
        }
    }

    @Test
    fun `mixed integer gmi should separate numerical models with open-sided basic continuous columns`() {
        // Compact 3-player, 2-bin max-min ball distribution:
        // min -z s.t. z - x_i <= 0, 2*x_i - sum_j y_{i,j} = 0, sum_i y_{i,j} = 2,
        // with open-above continuous z, x_i in [0, +inf) and binary y_{i,j} in [0, 1].
        // LP optimum is z = x_i = 2/3; integer optimum is z = 1/2.
        val model = LpBuilder().apply {
            val z = addRealVar(0.0, null, cost = -1.0)
            val x = IntArray(3) { addRealVar(0.0, null, cost = 0.0) }
            val y = Array(3) { IntArray(2) { addVar(0L, 1L, cost = 0L) } }
            for (i in 0 until 3) {
                addRealRow(intArrayOf(z, x[i]), doubleArrayOf(1.0, -1.0), Relation.LE, 0.0)
                addRealRow(
                    intArrayOf(x[i], y[i][0], y[i][1]),
                    doubleArrayOf(2.0, -1.0, -1.0),
                    Relation.EQ,
                    0.0,
                )
            }
            for (j in 0 until 2) {
                addRow(intArrayOf(y[0][j], y[1][j], y[2][j]), longArrayOf(1L, 1L, 1L), Relation.EQ, 2L)
            }
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        val feasiblePoints = listOf(
            // Optimal integer solutions (z = 0.5) and a non-optimal one (z = 0.0).
            doubleArrayOf(0.5, 0.5, 0.5, 1.0, 1.0, 0.0, 0.0, 1.0, 1.0, 1.0),
            doubleArrayOf(0.5, 0.5, 1.0, 0.5, 1.0, 0.0, 1.0, 1.0, 0.0, 1.0),
            doubleArrayOf(0.5, 1.0, 0.5, 0.5, 1.0, 1.0, 1.0, 0.0, 0.0, 1.0),
            doubleArrayOf(0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0),
        )
        RevisedSimplex(model).use { simplex ->
            val sol = assertNotNull(simplex.solve())
            assertTrue(sol.optimal)
            for (live in listOf(simplex.liveTableauRowSource(sol.basis), null)) {
                val res = mixedIntegerTableauCuts(
                    model = model,
                    basis = sol.basis,
                    primal = sol.primal,
                    maxCuts = 8,
                    numericalMode = true,
                    globalBoundsOnly = true,
                    live = live,
                )

                assertTrue(res.cuts.isNotEmpty())
                for (cut in res.cuts) {
                    val lpLhs = cut.columns.indices.sumOf { cut.coefficients[it] * sol.primal[cut.columns[it]] }
                    assertTrue(lpLhs > cut.rhs + 1e-6)
                    for (pt in feasiblePoints) {
                        val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * pt[cut.columns[it]] }
                        assertTrue(lhs <= cut.rhs + 1e-6)
                    }
                }
            }
        }
    }

    @Test
    fun `tableau rounding should skip both families when extraction charge exhausts the budget`() {
        val n = 32
        val model = LpBuilder().apply {
            val cols = IntArray(n) { addVar(0L, 1L) }
            addRow(cols, LongArray(n) { (it + 2).toLong() }, Relation.LE, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), Array(model.numVars) { if (it == 0) VarStatus.BASIC else VarStatus.AT_LOWER })
        val primal = DoubleArray(n).also { it[0] = 0.5 }
        var spent = 0L

        val cuts = integerTableauCuts(
            model,
            basis,
            primal,
            TableauCutRequest(
                gomoryCuts = 1,
                mirCuts = 1,
                cancellation = ExecutionControl { spent >= 1L },
                charge = { spent += it },
            ),
        )

        assertTrue(cuts.gomory.isEmpty(), "expected no gomory cuts after budget expired")
        assertTrue(cuts.mir.isEmpty(), "expected no mir cuts after budget expired")
    }

    @Test
    fun `tableau rounding should stop scanning divisors once rounding work exhausts the budget`() {
        val n = 32
        val model = LpBuilder().apply {
            val cols = IntArray(n) { addVar(0L, 1L) }
            addRow(cols, LongArray(n) { (it + 2).toLong() }, Relation.LE, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), Array(model.numVars) { if (it == 0) VarStatus.BASIC else VarStatus.AT_LOWER })
        val primal = DoubleArray(n).also { it[0] = 0.5 }
        var fullWork = 0L
        val full = integerTableauCuts(
            model,
            basis,
            primal,
            TableauCutRequest(gomoryCuts = 1, mirCuts = 1, charge = { fullWork += it }),
        )
        val midBudget = full.metrics.extractionWork + 3L * model.n
        var midSpent = 0L

        integerTableauCuts(
            model,
            basis,
            primal,
            TableauCutRequest(
                gomoryCuts = 1,
                mirCuts = 1,
                cancellation = ExecutionControl { midSpent >= midBudget },
                charge = { midSpent += it },
            ),
        )

        assertTrue(fullWork > midBudget * 2, "expected full rounding work $fullWork >> $midBudget")
        assertTrue(midSpent < fullWork / 2, "expected mid-budget stop $midSpent < ${fullWork / 2}")
    }
}
