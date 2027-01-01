package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.real.RationalPolynomial
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtSemanticEqualityTest {
    @Test
    fun `native algebraic values compare across different defining polynomials`() {
        val arithmetic = AlgebraicArithmetic()
        val first = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val second = arithmetic.roots(RationalPolynomial.of(-4, 0, 0, 0, 1)).last()
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0, 2.0),
            algebraicReals = listOf(first, second))
        val parsed = admitSmt("(declare-const a Real) (declare-const b Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values -> values.equal("a", "b") == true }),
        )

        val model = parsed.reconstructModel(sample)

        assertTrue((model.values[0].second as SmtValue.Real).term != (model.values[1].second as SmtValue.Real).term)
    }

    @Test
    fun `equal real telemetry does not hide unequal native roots`() {
        val roots = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0, 0.0), algebraicReals = roots)
        val parsed = admitSmt("(declare-const a Real) (declare-const b Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values -> values.equal("a", "b") == false }),
        )

        val model = parsed.reconstructModel(OpenTheoryAssignment.Sampled(sample))

        assertEquals(2, model.values.size)
    }

    @Test
    fun `unavailable native authority does not imply different real values`() {
        val parsed = admitSmt("(declare-const a Real) (declare-const b Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values ->
                values.equal("a", "b") ?: throw SmtSourceCheckingUnavailable()
            }),
        )

        assertFailsWith<SmtSourceCheckingUnavailable> {
            parsed.reconstructModel({ false }, { "0" }, {
                if (it == 0) "(root-obj (+ (^ x 2) (- 2)) 2)"
                else "(root-obj (+ (^ x 4) (- 4)) 2)"
            })
        }
    }

    @Test
    fun `constructor field comparison uses native real semantics`() {
        val parsed = admitSmt("(declare-const a Real) (declare-const b Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values ->
                val left = SmtValue.Application("box", listOf(values.value("a")))
                val right = SmtValue.Application("box", listOf(values.value("b")))
                values.equal(left, right) == true
            }),
        )

        val model = parsed.reconstructModel({ false }, { "0" }, { if (it == 0) "0.25" else "(/ 1.0 4.0)" })

        assertEquals(2, model.values.size)
    }

    @Test
    fun `source comparison shares its cumulative witness allowance`() {
        var work = 0L
        val cancellation = ExecutionControl(Cancellation { work >= 100 }, WorkMeter { work += it })
        val parsed = admitSmt("(declare-const a Real) (declare-const b Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values ->
                repeat(100) { values.equal("a", "b") }
                true
            }),
        )

        assertFailsWith<CancellationException> {
            parsed.reconstructModel({ false }, { "0" }, { if (it == 0) "0.5" else "(/ 1.0 2.0)" }, cancellation)
        }
        assertTrue(work >= 100)
    }

    @Test
    fun `unavailable semantic checking withholds native witness authority`() {
        val parsed = admitSmt("(declare-const b Bool)").copy(
            sourceChecks = listOf(SmtSourceCheck { throw SmtSourceCheckingUnavailable() }),
        ).withSourceWitnessValidation()
        val sample = Sample(booleanArrayOf(true), longArrayOf())

        val checked = parsed.source.witnessValidators.single().validate(OpenTheoryAssignment.Sampled(sample),
            ExecutionControl.Never)

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
    }

    @Test
    fun `shared binary datatype dag compares equal within linear work`() {
        val left = sharedBinaryTree(depth = 28, leaf = SmtValue.Application("leaf", emptyList()))
        val right = sharedBinaryTree(depth = 28, leaf = SmtValue.Application("leaf", emptyList()))
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 5_000L }, WorkMeter { work += it })
        val values = SmtRetainedValues(emptyMap(), emptyMap(), null, control)

        assertEquals(true, values.equal(left, right))
        assertTrue(work < 5_000L)
    }

    @Test
    fun `shared binary datatype dag preserves indeterminate leaf comparison`() {
        val left = sharedBinaryTree(depth = 28, leaf = SmtValue.Real("(root-obj (+ (^ x 2) (- 2)) 2)"))
        val right = sharedBinaryTree(depth = 28, leaf = SmtValue.Real("(root-obj (+ (^ x 4) (- 4)) 2)"))
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 5_000L }, WorkMeter { work += it })
        val values = SmtRetainedValues(emptyMap(), emptyMap(), null, control)

        assertNull(values.equal(left, right))
        assertTrue(work < 5_000L)
    }

    @Test
    fun `shared binary datatype dag builds certified equality key within linear work`() {
        val tree = sharedBinaryTree(depth = 28, leaf = SmtValue.Real("0.5"))
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 5_000L }, WorkMeter { work += it })
        val values = SmtRetainedValues(emptyMap(), emptyMap(), null, control)

        val key = values.equalityKey(tree)

        assertNotNull(key)
        assertTrue(work < 5_000L)
    }

    @Test
    fun `certified application equality keys agree for equivalent leaves and differ on distinct leaves`() {
        val left = sharedBinaryTree(depth = 6, leaf = SmtValue.Real("0.5"))
        val right = sharedBinaryTree(depth = 6, leaf = SmtValue.Real("(/ 1.0 2.0)"))
        val different = sharedBinaryTree(depth = 6, leaf = SmtValue.Real("0.25"))
        val values = SmtRetainedValues(emptyMap(), emptyMap(), null, ExecutionControl.Never)

        val leftKey = values.equalityKey(left)
        val rightKey = values.equalityKey(right)
        val differentKey = values.equalityKey(different)

        assertEquals(leftKey, rightKey)
        assertEquals(leftKey.hashCode(), rightKey.hashCode())
        assertNotEquals(leftKey, differentKey)
    }

    @Test
    fun `shared binary datatype dag declines equality key for uncertified leaf`() {
        val uncertified = sharedBinaryTree(depth = 28, leaf = SmtValue.Real("(root-obj (+ (^ x 2) (- 2)) 2)"))
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 5_000L }, WorkMeter { work += it })
        val values = SmtRetainedValues(emptyMap(), emptyMap(), null, control)

        assertNull(values.equalityKey(uncertified))
        assertTrue(work < 5_000L)
    }

    @Test
    fun `shared binary datatype dag equals and hashCode agree with unshared tree`() {
        val shared = sharedBinaryTree(depth = 6, leaf = SmtValue.Application("leaf", emptyList()))
        val equalShared = sharedBinaryTree(depth = 6, leaf = SmtValue.Application("leaf", emptyList()))
        val unshared = unsharedBinaryTree(depth = 6)

        assertEquals(shared, equalShared)
        assertEquals(shared.hashCode(), equalShared.hashCode())
        assertEquals(shared, unshared)
        assertEquals(shared.hashCode(), unshared.hashCode())
    }

    @Test
    fun `shared binary datatype dag computes depth in linear steps`() {
        val tree = sharedBinaryTree(depth = 28, leaf = SmtValue.Application("leaf", emptyList()))
        var steps = 0

        val depth = datatypeValueDepth(tree) {
            steps++
            check(steps < 200) { "depth traversal exceeded linear step limit" }
        }

        assertEquals(29, depth)
    }

    private fun sharedBinaryTree(depth: Int, leaf: SmtValue): SmtValue.Application {
        var current = SmtValue.Application("node", listOf(leaf, leaf))
        repeat(depth - 1) {
            current = SmtValue.Application("node", listOf(current, current))
        }
        return current
    }

    private fun unsharedBinaryTree(depth: Int): SmtValue.Application {
        if (depth == 0) return SmtValue.Application("leaf", emptyList())
        return SmtValue.Application("node", listOf(unsharedBinaryTree(depth - 1), unsharedBinaryTree(depth - 1)))
    }
}
