package com.eignex.klause.formats.smtlib

import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class SmtSessionArmRestrictionTest {
    @Test
    fun `a restricted session should name the bits of a word by their place in the block`() {
        val problem = admitSmt(
            "(declare-const x (_ BitVec 2)) (declare-const y (_ BitVec 2)) (assert (= x #b01)) (assert (= y #b10))",
        )
        val (low, high) = problem.bitColumns("y")
        val completion = ScriptedCompletion(listOf(SourceCompletion.Withheld))

        assertNotNull(problem.armsOf(intArrayOf(high, low)).single()).decide(completion)

        assertEquals(mapOf(0 to true, 1 to false), completion.asked?.bools)
    }

    @Test
    fun `a word shared by two blocks should not keep its conjuncts from the block of another word`() {
        val problem = admitSmt(
            "(declare-const x (_ BitVec 2)) (declare-const y (_ BitVec 1)) (declare-const z (_ BitVec 1)) " +
                "(assert (= ((_ extract 0 0) x) y)) (assert (distinct ((_ extract 0 0) x) y)) " +
                "(assert (= ((_ extract 1 1) x) z))",
        )
        val (low, high) = problem.bitColumns("x")
        val arms = problem.armsOf(problem.bitColumns("y") + low, problem.bitColumns("z") + high)

        assertIs<SolveResult.Unsat>(assertNotNull(arms.first()).decide(ScriptedCompletion(emptyList())))
    }

    @Test
    fun `a session should cut a step at its share and finish it in a later slice`() {
        val clock = TestTimeSource()
        var wait = 200.seconds
        val passing = ExecutionControl {
            clock += wait
            wait = 0.seconds
            false
        }
        val problem = admitSmt("(declare-const x Real) (declare-const y Real) (assert (>= (+ x y) 4)) " +
            "(assert (<= (+ x (* 2 y)) 3)) (assert (<= (+ (* 2 x) y) 4))")
        val limits = TheoryParams(cancellation = ExecutionControl.until(clock.markNow() + 1_000.seconds))
        val completion = ScriptedCompletion(listOf(SourceCompletion.Withheld))
        val worker = problem.source.solveArms.single().open(limits, completion)

        assertNull(worker.runSlice(passing, Long.MAX_VALUE, -1L))

        assertIs<SolveResult.Unsat>(worker.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
    }

    private fun SourceSolveArm.decide(
        completion: SourcePointCompletion,
        params: TheoryParams = TheoryParams(),
    ): SolveResult? = open(params, completion).runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

    private fun SmtLibProblem.armsOf(vararg blocks: IntArray): List<SourceSolveArm?> =
        source.solveArms.first().restrictedTo(
            blocks.map { SourceColumns(it, IntArray(0), IntArray(0)) },
            ExecutionControl.Never,
        )

    private fun SmtLibProblem.bitColumns(constant: String): IntArray {
        val binding = sourceBindings.single { it.declaration.name == constant }
        val names = assertIs<SmtReconstruction.Bits>(binding.reconstruction).names
        return IntArray(names.size) { encodingBoolVarNames.getValue(names[it]) }
    }

    private class ScriptedCompletion(outcomes: List<SourceCompletion>) : SourcePointCompletion {
        private val remaining = ArrayDeque(outcomes)
        var asked: SourcePoint? = null
            private set
        override val work: Long get() = 0L

        override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion {
            asked = point
            return remaining.removeFirstOrNull() ?: SourceCompletion.Withheld
        }

        override fun close() = Unit
    }
}
