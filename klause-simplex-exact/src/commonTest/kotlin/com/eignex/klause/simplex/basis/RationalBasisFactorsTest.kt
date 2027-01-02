package com.eignex.klause.simplex.basis

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration

class RationalBasisFactorsTest {
    @Test
    fun `default factors should admit bases beyond 128 rows while explicit limits still decline`() {
        val size = 129
        val matrix = List(size) { row ->
            List(size) { column ->
                if (row == column) BigFraction.ONE else BigFraction.ZERO
            }
        }

        val declined = RationalBasisFactors.factor(matrix, limits = RationalBasisLimits(dimension = size - 1))
        val built = assertIs<RationalBasisBuild.Ready>(RationalBasisFactors.factor(matrix))
        val result = built.factors.solve(List(size) { BigFraction.ONE })

        assertEquals(RationalBasisDecline.DIMENSION, assertIs<RationalBasisBuild.Declined>(declined).reason)
        assertEquals(List(size) { BigFraction.ONE }, assertIs<RationalBasisSolve.Solved>(result).values)
    }

    @Test
    fun `nonsymmetric solves should preserve both source permutations`() {
        val matrix = matrix(listOf(3, 2, 1), listOf(1, 4, 3), listOf(2, 1, 5))
        val orders = listOf(intArrayOf(0, 1, 2), intArrayOf(2, 0, 1), intArrayOf(1, 2, 0))
        for (rows in orders) {
            for (columns in orders) {
                val built = ready(matrix, RationalBasisOrder(rows, columns))
                assertEquals(0, built.stats.fallbacks)
                assertContentEquals(rows, built.factors.ordering().rows)
                assertContentEquals(columns, built.factors.ordering().columns)
                checkSolves(matrix, built.factors)
            }
        }
    }

    @Test
    fun `zero proposed pivot should reorder from exact source support`() {
        for (matrix in listOf(
            matrix(listOf(0, 2), listOf(3, 1)),
            matrix(listOf(1, 1, 0), listOf(1, 1, 1), listOf(0, 1, 1)),
        )) {
            val hint = identityOrder(matrix.size)
            val built = ready(matrix, hint)
            checkSolves(matrix, built.factors)
            val standalone = ready(matrix)
            assertTrue(built.stats.work > standalone.stats.work)
            assertTrue(built.stats.allocationBytes > standalone.stats.allocationBytes)
            val limited = RationalBasisFactors.factor(matrix, hint, RationalBasisLimits(work = standalone.stats.work))
            assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(limited).reason)
        }
    }

    @Test
    fun `exact support should retain a nonzero that underflows floating point`() {
        val tiny = power(1100).reciprocal()
        assertEquals(0.0, tiny.toDouble())
        val matrix = listOf(listOf(BigFraction.ZERO, tiny), listOf(BigFraction.ONE, BigFraction.ONE))
        val built = ready(matrix, identityOrder(2))
        assertEquals(0, built.stats.restarts)
        checkSolves(matrix, built.factors)
    }

    @Test
    fun `completed exact rank should distinguish singular matrices`() {
        val cases = listOf(
            matrix(listOf(0, 0), listOf(0, 0)) to 0,
            matrix(listOf(1, 2), listOf(2, 4)) to 1,
            matrix(listOf(1, 0, 1), listOf(0, 1, 1), listOf(1, 1, 2)) to 2,
        )
        for ((matrix, rank) in cases) {
            for (hint in listOf(null, identityOrder(matrix.size))) {
                val result = assertIs<RationalBasisBuild.Singular>(RationalBasisFactors.factor(matrix, hint))
                assertEquals(rank, result.rank)
                val limited = RationalBasisFactors.factor(
                    matrix,
                    hint,
                    RationalBasisLimits(work = result.stats.work - 1),
                )
                assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(limited).reason)
            }
        }
    }

    @Test
    fun `wide elimination should factor directly in big fractions`() {
        val large = power(100)
        val matrix = listOf(listOf(large, BigFraction.ONE), listOf(BigFraction.ONE, large))
        val built = ready(matrix)
        assertEquals(0, built.stats.restarts)
        assertTrue(built.stats.maxBits > 128)
        checkSolves(matrix, built.factors)
        val limited = RationalBasisFactors.factor(matrix, limits = RationalBasisLimits(work = built.stats.work - 1))
        assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(limited).reason)
    }

    @Test
    fun `wide solves should preserve exact answers for each direction and rhs`() {
        val h = power(100).negated()
        val z = BigFraction.ZERO
        val o = BigFraction.ONE
        val matrix = listOf(listOf(o, h, z), listOf(z, o, h), listOf(z, z, o))
        val built = ready(matrix, identityOrder(3))
        assertEquals(0, built.stats.restarts)
        for (transpose in listOf(false, true)) {
            val rhs = if (transpose) listOf(o, z, z) else listOf(z, z, o)
            val solved = solved(built.factors, rhs, transpose)
            assertEquals(0, solved.stats.restarts)
            assertEquals(0, solved.stats.builds)
            checkAnswer(matrix, rhs, transpose, solved.values)
            val limited = built.factors.solve(rhs, transpose, RationalBasisLimits(work = solved.stats.work - 1))
            assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisSolve.Declined>(limited).reason)
        }
        val rhs = listOf(power(200), z, z)
        val wide = solved(built.factors, rhs)
        assertEquals(0, wide.stats.restarts)
        checkAnswer(matrix, rhs, false, wide.values)
    }

    @Test
    fun `build limit should decline without a rank claim`() {
        val matrix = matrix(listOf(2, 1), listOf(1, 3))
        for ((limits, reason) in decliningLimits) {
            val declined = assertIs<RationalBasisBuild.Declined>(RationalBasisFactors.factor(matrix, limits = limits))
            assertEquals(reason, declined.reason)
            assertTrue(declined.stats.work <= limits.work)
            assertTrue(declined.stats.allocationBytes <= limits.allocationBytes)
        }
    }

    @Test
    fun `solve limit should decline while factors remain reusable`() {
        val matrix = matrix(listOf(2, 1), listOf(1, 3))
        val factors = ready(matrix).factors
        val rhs = listOf(BigFraction.ONE, BigFraction.ONE)
        for ((limits, reason) in decliningLimits) {
            for (transpose in listOf(false, true)) {
                val declined = assertIs<RationalBasisSolve.Declined>(factors.solve(rhs, transpose, limits))
                assertEquals(reason, declined.reason)
                assertTrue(declined.stats.work <= limits.work)
                assertTrue(declined.stats.allocationBytes <= limits.allocationBytes)
            }
        }
        checkSolves(matrix, factors)
    }

    @Test
    fun `cancellation should interrupt construction and solves without partial publication`() {
        val matrix = matrix(listOf(3, 2, 1), listOf(1, 4, 2), listOf(2, 1, 5))
        for (after in listOf(0, 2)) {
            var polls = 0
            val result = RationalBasisFactors.factor(matrix, cancellation = ExecutionControl { polls++ >= after })
            assertEquals(RationalBasisDecline.CANCELLED, assertIs<RationalBasisBuild.Declined>(result).reason)
            if (after > 0) assertTrue(result.stats.work > 0)
        }
        val factors = ready(matrix).factors
        for (transpose in listOf(false, true)) {
            var polls = 0
            val result = factors.solve(
                List(3) { BigFraction.ONE },
                transpose,
                cancellation = ExecutionControl { polls++ >= 2 },
            )
            assertEquals(RationalBasisDecline.CANCELLED, assertIs<RationalBasisSolve.Declined>(result).reason)
            assertTrue(result.stats.work > 0)
        }
        checkSolves(matrix, factors)
    }

    @Test
    fun `wide singularity should require a completed exact rank scan`() {
        val h = power(100)
        val matrix = listOf(
            listOf(h, BigFraction.ONE, BigFraction.ZERO),
            listOf(BigFraction.ONE, h, BigFraction.ZERO),
            listOf(BigFraction.ONE, h, BigFraction.ZERO),
        )
        val result = assertIs<RationalBasisBuild.Singular>(RationalBasisFactors.factor(matrix))
        assertEquals(2, result.rank)
        assertEquals(0, result.stats.restarts)
        assertTrue(result.stats.maxBits > 128)
        val limited = RationalBasisFactors.factor(matrix, limits = RationalBasisLimits(work = result.stats.work - 1))
        assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(limited).reason)
    }

    @Test
    fun `row scaled factors should solve both directions in source order`() {
        val matrix = List(8) { j ->
            listOf(
                j to BigFraction.of(bigIntOf(j + 2), bigIntOf(j + 3)),
                (j + 1) % 8 to BigFraction.of(bigIntOf(-2), bigIntOf(j + 5)),
            )
        }
        val expected = List(8) { BigFraction.of(bigIntOf(it - 3), bigIntOf(it + 2)) }
        val factors = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix)).factors
        for (transpose in listOf(false, true)) {
            val rhs = MutableList(8) { BigFraction.ZERO }
            for ((column, entries) in matrix.withIndex()) {
                for ((row, value) in entries) {
                    val i = if (transpose) column else row
                    val j = if (transpose) row else column
                    rhs[i] += value * expected[j]
                }
            }

            val solved = assertIs<RationalBasisSolve.Solved>(factors.solve(rhs, transpose))

            assertEquals(expected, solved.values)
        }
    }

    @Test
    fun `exact cancellation during elimination should report rank`() {
        val matrix = List(8) { j ->
            if (j < 2) listOf(0 to BigFraction.ONE, 1 to BigFraction.ONE) else listOf(j to BigFraction.ONE)
        }

        val singular = assertIs<RationalBasisBuild.Singular>(factorRationalColumns(matrix))

        assertEquals(7, singular.rank)
    }

    @Test
    fun `a late zero hinted pivot should retain the cost of the abandoned build`() {
        val matrix = List(8) { j -> listOf(j to BigFraction.ONE) }
        val order = RationalBasisOrder(
            IntArray(8) { it },
            intArrayOf(0, 1, 2, 3, 4, 5, 7, 6),
        )
        val cold = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix))

        val rebuilt = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix, order))
        val limited = factorRationalColumns(matrix, order, RationalBasisLimits(work = cold.stats.work))

        assertTrue(rebuilt.stats.work > cold.stats.work)
        assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(limited).reason)
    }

    @Test
    fun `large independent denominators should not compound across singleton pivots`() {
        val coefficient = BigFraction.of(
            parseBigInt("100000000000000000000000000000000000000000000000003"),
            parseBigInt("100000000000000000000000000000000000000000000000007"),
        )
        val matrix = List(8) { j -> listOf(j to coefficient) }

        val build = assertIs<RationalBasisBuild.Ready>(
            factorRationalColumns(matrix, limits = RationalBasisLimits(bits = 200)),
        )

        assertEquals(0, build.stats.restarts)
    }

    @Test
    fun `common integer row factors should not grow through the Schur complement`() {
        val scales = List(8) { (BIG_ONE shl 170) + bigIntOf(it) }
        val matrix = List(8) { j ->
            val next = (j + 1) % 8
            listOf(j to BigFraction.ofInteger(scales[j] * bigIntOf(2)),
                next to BigFraction.ofInteger(scales[next]))
        }

        val built = assertIs<RationalBasisBuild.Ready>(
            factorRationalColumns(matrix, limits = RationalBasisLimits(bits = 220)),
        )

        assertEquals(0, built.stats.restarts)
    }

    @Test
    fun `right hand sides should solve within the source scalar allowance`() {
        val wide = parseBigInt("100000000000000000000000000000000000000000000000007")
        val matrix = List(8) { j ->
            listOf(j to BigFraction.ONE) + if (j == 1) listOf(0 to BigFraction.of(BIG_ONE, wide)) else emptyList()
        }
        val grant = RationalBasisLimits(bits = 200)
        val factors = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix, limits = grant)).factors
        for (transpose in listOf(false, true)) {
            val row = if (transpose) 1 else 0
            val rhs = List(8) { if (it == row) BigFraction.ofInteger(wide) else BigFraction.ZERO }

            val solved = assertIs<RationalBasisSolve.Solved>(factors.solve(rhs, transpose, grant))

            assertEquals(rhs, solved.values)
        }
    }

    @Test
    fun `a cancelled build should retain spent work and permit a fresh factorization`() {
        val matrix = List(32) { j ->
            listOf(j to BigFraction.ofLong(2L), (j + 1) % 32 to BigFraction.ONE)
        }
        var polls = 0

        val stopped = factorRationalColumns(matrix, cancellation = ExecutionControl { ++polls > 6 })
        val fresh = factorRationalColumns(matrix)

        assertEquals(RationalBasisDecline.CANCELLED, assertIs<RationalBasisBuild.Declined>(stopped).reason)
        assertTrue(stopped.stats.work > 0)
        assertIs<RationalBasisBuild.Ready>(fresh)
    }

    private fun checkSolves(matrix: List<List<BigFraction>>, factors: RationalBasisFactors) {
        for (transpose in listOf(false, true)) {
            for (offset in 0..1) {
                val rhs = List(matrix.size) { BigFraction.ofLong(it * 2L - offset) }
                checkAnswer(matrix, rhs, transpose, solved(factors, rhs, transpose).values)
            }
        }
    }

    private fun checkAnswer(
        matrix: List<List<BigFraction>>,
        rhs: List<BigFraction>,
        transpose: Boolean,
        answer: List<BigFraction>,
    ) {
        val source = if (transpose) List(matrix.size) { i -> List(matrix.size) { j -> matrix[j][i] } } else matrix
        assertEquals(reference(source, rhs), answer)
        for (i in source.indices) {
            val residual = source[i].indices.fold(BigFraction.ZERO) { sum, j -> sum + source[i][j] * answer[j] }
            assertEquals(rhs[i], residual)
        }
    }

    private fun reference(matrix: List<List<BigFraction>>, rhs: List<BigFraction>): List<BigFraction> {
        val n = matrix.size
        val augmented = Array(n) { i -> (matrix[i] + rhs[i]).toMutableList() }
        for (column in 0 until n) {
            val pivot = (column until n).first { !augmented[it][column].isZero }
            val row = augmented[column]
            augmented[column] = augmented[pivot]
            augmented[pivot] = row
            val inverse = augmented[column][column].reciprocal()
            for (j in column..n) augmented[column][j] = augmented[column][j] * inverse
            for (i in 0 until n) {
                if (i != column) {
                    val multiplier = augmented[i][column]
                    for (j in column..n) augmented[i][j] = augmented[i][j] - multiplier * augmented[column][j]
                }
            }
        }
        return List(n) { augmented[it][n] }
    }

    private fun ready(matrix: List<List<BigFraction>>, order: RationalBasisOrder? = null) =
        assertIs<RationalBasisBuild.Ready>(RationalBasisFactors.factor(matrix, order))

    private fun solved(factors: RationalBasisFactors, rhs: List<BigFraction>, transpose: Boolean = false) =
        assertIs<RationalBasisSolve.Solved>(factors.solve(rhs, transpose))

    private fun matrix(vararg rows: List<Int>): List<List<BigFraction>> =
        rows.map { row -> row.map { BigFraction.ofLong(it.toLong()) } }

    private fun identityOrder(n: Int) = RationalBasisOrder(IntArray(n) { it }, IntArray(n) { it })
    private fun power(bits: Int) = BigFraction.ofInteger(BIG_ONE shl bits)
}

private val decliningLimits = listOf(
    RationalBasisLimits(dimension = 1) to RationalBasisDecline.DIMENSION,
    RationalBasisLimits(work = 0) to RationalBasisDecline.WORK,
    RationalBasisLimits(allocationBytes = 0) to RationalBasisDecline.MEMORY,
    RationalBasisLimits(fill = 0) to RationalBasisDecline.FILL,
    RationalBasisLimits(bits = 0) to RationalBasisDecline.BITS,
    RationalBasisLimits(time = Duration.ZERO) to RationalBasisDecline.TIME,
)
