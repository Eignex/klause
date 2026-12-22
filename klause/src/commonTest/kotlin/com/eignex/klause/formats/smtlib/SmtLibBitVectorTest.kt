package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceFiniteControls
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.pipelineRequest
import com.eignex.klause.solver.pipeline.solve
import com.eignex.klause.solver.pipeline.sourceRoute
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SmtLibBitVectorTest {
    @Test
    fun `source solving should publish only original width correct bitvector declarations`() {
        val parsed = admitSmt("(declare-const |word| (_ BitVec 129)) " +
            "(assert (= word #b${"1".repeat(129)})) " +
            "(assert (= (bvadd word (_ bv1 129)) (_ bv0 129)))")
        val invocation = SourceSetup.prepare(SourceSetupRequest(parsed.source,
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK))

        val result = FinitePipeline.solve(FiniteSolveRequest(invocation.finiteShape(),
            SourceFiniteControls.Backtrack(BacktrackParams(randomSeed = 0L))), FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.SAT, outcome.verdict)
        val model = parsed.reconstructModel(assertNotNull(outcome.bestSample))
        assertEquals(listOf("|word|"), model.values.map { it.first.name })
        assertEquals(SmtValue.BitVector("1".repeat(129)), model.values.single().second)
        assertTrue(parsed.boolVarNames.isEmpty())
        assertTrue(parsed.sourceChecks.isNotEmpty())
    }

    @Test
    fun `source solving should refute impossible unsigned comparisons`() {
        val parsed = admitSmt("(declare-const word (_ BitVec 3)) (assert (bvult word #b000))")
        val invocation = SourceSetup.prepare(SourceSetupRequest(parsed.source,
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK))

        val result = FinitePipeline.solve(FiniteSolveRequest(invocation.finiteShape(),
            SourceFiniteControls.Backtrack(BacktrackParams(randomSeed = 0L))), FiniteSolveCallbacks({}, {}))

        assertEquals(FiniteSolveVerdict.UNSAT, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
    }

    @Test
    fun `symbolic division and oversized shifts should preserve total source semantics`() {
        val parsed = admitSmt("(declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4)) " +
            "(assert (= x #b1000)) (assert (= y #b0000)) " +
            "(assert (= (bvudiv x y) #b1111)) (assert (= (bvsdiv x y) #b0001)) " +
            "(assert (= (bvurem x y) x)) (assert (= (bvsrem x y) x)) (assert (= (bvsmod x y) x)) " +
            "(assert (= (bvshl x (bvnot y)) y)) (assert (= (bvlshr x (bvnot y)) y)) " +
            "(assert (= (bvashr x (bvnot y)) #b1111))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(parsed.model)
            .solve(BacktrackParams(randomSeed = 0L))).assignment

        assertEquals(listOf(SmtValue.BitVector("1000"), SmtValue.BitVector("0000")),
            parsed.reconstructModel(assignment).values.map { it.second })
    }

    @Test
    fun `generated conversion coordinates should ignore source integer endpoint overrides`() {
        val parsed = admitSmt("(declare-const word (_ BitVec 4)) " +
            "(assert (= word #b1111)) (assert (= (ubv_to_int word) 15)) " +
            "(assert (= (sbv_to_int word) (- 1))) (assert (= ((_ int_to_bv 4) 255) word))",
            unboundedIntLo = 0, unboundedIntHi = 2)

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(parsed.model)
            .solve(BacktrackParams(randomSeed = 0L))).assignment

        assertEquals(SmtValue.BitVector("1111"), parsed.reconstructModel(assignment).values.single().second)
        assertTrue(parsed.intVarNames.isEmpty())
    }

    @Test
    fun `integer conversion should retain source coordinates past machine precision`() {
        val parsed = admitSmt("(declare-const x Int) (assert (= x 36893488147419103233)) " +
            "(assert (= ((_ int_to_bv 1) x) #b1))")
        var work = 0L
        val meter = WorkMeter { work += it }
        val cancellation = ExecutionControl(Cancellation { work >= 500_000 }, meter)

        val result = BacktrackSolver.source(parsed.model).solve(
            FiniteEngine.BACKTRACK, cancellation = cancellation,
        )
        val reason = (result as? OpenTheoryResult.Unknown)?.reason
        val assignment = assertIs<OpenTheoryResult.Sat>(result,
            "work=$work route=${parsed.model.sourceRoute()} reason=$reason").assignment

        assertEquals(SmtValue.Integer("36893488147419103233"),
            parsed.reconstructModel(assignment).values.single().second)
    }

    @Test
    fun `quoted names should not capture bare literals during bitvector reduction`() {
        val sources = listOf(
            "(declare-const |0| Int) (assert (= |0| 1)) (assert (= |0| 0))",
            "(declare-const |0.0| Real) (assert (= |0.0| 1.0)) (assert (= |0.0| 0.0))",
            "(declare-const |#b0| (_ BitVec 1)) (assert (= |#b0| #b1)) (assert (= |#b0| #b0))",
            "(declare-const |#x0| (_ BitVec 4)) (assert (= |#x0| #x1)) (assert (= |#x0| #x0))",
        )

        for (source in sources) {
            val parsed = admitSmt("(declare-const b (_ BitVec 1)) $source")

            assertIs<OpenTheoryResult.Unsat>(BacktrackSolver.source(parsed.model)
                .solve(BacktrackParams(randomSeed = 0L)), source)
        }
    }

    @Test
    fun `qualified bitvector identifiers should retain their selected result sort`() {
        val parsed = admitSmt("(declare-const b (_ BitVec 2)) (assert (= (as b (_ BitVec 2)) #b10)) " +
            "(assert (= ((as bvadd (_ BitVec 2)) #b01 #b01) b)) " +
            "(assert (= ((as (_ extract 0 0) (_ BitVec 1)) b) #b0))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(parsed.model)
            .solve(BacktrackParams(randomSeed = 0L))).assignment

        assertEquals(SmtValue.BitVector("10"), parsed.reconstructModel(assignment).values.single().second)
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(assert (= ((as bvadd (_ BitVec 1)) #b01 #b01) #b0))")
        }
        assertFailsWith<UnsupportedSmtException> { admitSmt("(assert (= (as (bvadd #b0 #b1) (_ BitVec 1)) #b1))") }
    }

    @Test
    fun `quoted indexed bitvector symbols should preserve their bare meanings`() {
        val parsed = admitSmt("(declare-const b (_ |BitVec| 2)) (assert (= b (_ |bv1| 2))) " +
            "(assert (= ((_ |extract| 0 0) b) #b1)) " +
            "(assert (= ((_ |rotate_left| 1) b) #b10)) " +
            "(assert (= ((_ |rotate_right| 1) b) #b10)) " +
            "(assert (= ((_ |zero_extend| 1) b) #b001)) " +
            "(assert (= ((_ |sign_extend| 1) b) #b001)) " +
            "(assert (= ((_ |repeat| 2) b) #b0101)) " +
            "(assert (= ((_ |int_to_bv| 2) 1) b))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(parsed.model)
            .solve(BacktrackParams(randomSeed = 0L))).assignment

        assertEquals(SmtValue.BitVector("01"), parsed.reconstructModel(assignment).values.single().second)
    }

    @Test
    fun `quoted numeral indexes should remain invalid bitvector syntax`() {
        val sources = listOf(
            "(declare-const b (_ |BitVec| |1|))",
            "(declare-const a (Array Bool (_ |BitVec| |1|)))",
            "(define-sort Word () (_ |BitVec| |1|))",
            "(assert (= (_ |bv1| |1|) #b1))",
            "(assert (= ((_ |extract| |0| 0) #b1) #b1))",
            "(assert (= ((_ |rotate_left| |1|) #b1) #b1))",
            "(assert (= ((_ |zero_extend| |0|) #b1) #b1))",
            "(assert (= ((_ |int_to_bv| |1|) 1) #b1))",
        )

        for (source in sources) assertFailsWith<UnsupportedSmtException>(source) { admitSmt(source) }
    }

    @Test
    fun `bitvector helpers should retain unused scalar argument domains`() {
        val bodies = listOf(
            "(define-fun f ((x Real)) Bool true) (assert (f (log 0)))",
            "(assert (let ((x (log 0))) true))",
            "(define-fun f ((x Real)) (_ BitVec 1) #b1) (assert (= (bvnot (f (log 0))) #b0))",
        )

        for (body in bodies) {
            val parsed = admitSmt("(declare-const b (_ BitVec 1)) $body")
            val source = assertIs<TranscendentalProblem>(parsed.source.originalSource)

            assertIs<OpenTheoryResult.Unsat>(OpenTheoryPipeline.execute(source.pipelineRequest(),
                engine = FiniteEngine.BACKTRACK).result)
        }
    }

    @Test
    fun `inactive bitvector helper branches should retain local scalar domains`() {
        val parsed = admitSmt("(define-fun f ((x Real)) (_ BitVec 1) #b0) " +
            "(assert (= (ite true #b1 (f (log 0))) #b1))")
        val source = assertIs<TranscendentalProblem>(parsed.source.originalSource)

        assertIs<OpenTheoryResult.Sat>(OpenTheoryPipeline.execute(source.pipelineRequest(),
            engine = FiniteEngine.BACKTRACK).result)
    }

    @Test
    fun `wide integer conversions should retain every source bit`() {
        val word = "#b1${"0".repeat(128)}"
        val parsed = admitSmt("(assert (= (ubv_to_int $word) 340282366920938463463374607431768211456)) " +
            "(assert (= (sbv_to_int $word) (- 340282366920938463463374607431768211456)))")

        val result = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Sat>(result)
    }

    @Test
    fun `malformed terms should fail even inside constant Boolean branches and unused helpers`() {
        val invalid = listOf(
            "(assert (or true (= (bvadd #b0 #b00) #b0)))",
            "(define-fun bad () (_ BitVec 1) (bvand #b0 #b00))",
            "(assert (= ((_ extract 4 0) #b0000) #b00000))",
            "(assert (= ((_ repeat 0) #b0) #b0))",
            "(assert (= ((_ zero_extend 1) #b0) #b0))",
            "(assert (= ((_ rotate_left -1) #b0) #b0))",
            "(assert (= ((_ int_to_bv 4) 1.5) #b0001))",
            "(assert (= (_ bv16 4) #b0000))",
            "(assert (= #b2 #b0))",
            "(declare-const bad (_ BitVec 0))",
        )

        for (source in invalid) assertFailsWith<UnsupportedSmtException>(source) { admitSmt(source) }
    }

    @Test
    fun `resource excessive widths should decline under preparation budget before allocating bit coordinates`() {
        for (source in listOf(
            "(declare-const word (_ BitVec 1000001))",
            "(assert (= (_ bv1 2147483647) (_ bv1 2147483647)))",
            "(assert (= (ubv_to_int (_ bv1 100000)) 1))",
        )) {
            val document = SmtLib.parse(source)
            var work = 0L
            val stop = ExecutionControl(Cancellation { work >= 1_000_000L }, WorkMeter { work += it })
            val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), stop), source)
            assertEquals(TerminationReason.Cancelled, declined.reason, source)
        }
        val overflow = SmtLib.parse("(assert (= ((_ zero_extend 2147483647) #b0) #b0))")
        val declined = assertIs<DeferredSourceOutcome.Declined>(overflow.prepare(ProblemSettings()))
        assertEquals(TerminationReason.RepresentationDeclined, declined.reason)
    }

    @Test
    fun `wide bitvector allocations should observe poll-only cancellation without eager array allocation`() {
        for (source in listOf(
            "(declare-const word (_ BitVec 2147483647))",
            "(assert (= (_ bv1 2147483647) (_ bv1 2147483647)))",
            "(assert (= ((_ zero_extend 2147483646) #b0) (_ bv0 2147483647)))",
            "(assert (= ((_ repeat 2147483647) #b0) (_ bv0 2147483647)))",
            "(declare-const x Int) (assert (= ((_ int_to_bv 2147483647) x) (_ bv0 2147483647)))",
        )) {
            val document = SmtLib.parse(source)
            var polls = 0
            val stop = ExecutionControl(Cancellation { ++polls > 64 })
            val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), stop), source)
            assertEquals(TerminationReason.Cancelled, declined.reason, source)
        }
    }

    @Test
    fun `constant circuit construction should honor the containing cancellation token`() {
        var polls = 0
        val cancellation = ExecutionControl(Cancellation { ++polls > 1000 })

        assertFailsWith<CancellationException> {
            admitSmt("(assert (= (bvmul #b${"0".repeat(256)} #b${"0".repeat(256)}) (_ bv0 256)))",
                cancellation = cancellation)
        }
    }

    @Test
    fun `bitvector ite with false logarithmic guard should reject the then branch`() {
        val parsed = admitSmt("(assert (= (ite (> (log 1.0) 0.0) #b1 #b0) #b1))")
        val source = assertIs<TranscendentalProblem>(parsed.source.originalSource)

        assertIs<OpenTheoryResult.Unsat>(
            OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        )
    }

    @Test
    fun `bitvector ite with false logarithmic guard should satisfy the else branch`() {
        val parsed = admitSmt("(assert (= (ite (> (log 1.0) 0.0) #b1 #b0) #b0))")
        val source = assertIs<TranscendentalProblem>(parsed.source.originalSource)

        assertIs<OpenTheoryResult.Sat>(
            OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        )
    }

    @Test
    fun `inactive outer ite branch should guard nested bitvector ite logarithmic condition`() {
        val parsed = admitSmt(
            "(declare-const x Real) (assert (= x 0.0)) " +
                "(assert (= (ite (> x 0.0) (ite (> (log x) 0.0) #b1 #b0) #b1) #b1))",
        )
        val source = assertIs<TranscendentalProblem>(parsed.source.originalSource)

        assertIs<OpenTheoryResult.Sat>(
            OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        )
    }

    @Test
    fun `int to bitvector conversion with logarithmic argument should enforce its value`() {
        val parsed = admitSmt("(assert (= ((_ int2bv 1) (to_int (log 1.0))) #b1))")
        val source = assertIs<NonlinearIntegerProblem>(parsed.source.originalSource)

        assertIs<OpenTheoryResult.Unsat>(
            OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        )
    }
}
