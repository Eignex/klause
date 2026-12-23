package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceFiniteControls
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.SolveStats
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtFloatingPointTest {
    private fun solveParsed(parsed: SmtLibProblem): OpenTheoryResult {
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )
        var sample: Sample? = null
        return when (
            val result = SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    finiteRequest = {
                        FiniteSolveRequest(it, SourceFiniteControls.Backtrack(BacktrackParams(randomSeed = 0L)))
                    },
                    presolveConfig = PresolveConfig.NONE,
                ),
                SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ sample = it }, {})),
            )
        ) {
            is SourceExecutionResult.Polynomial -> result.result.result
            is SourceExecutionResult.Transcendental -> result.result.result
            is SourceExecutionResult.Linear -> assertIs<OpenTheoryExecution.Satisfy>(result.result).result
            is SourceExecutionResult.Finite -> {
                val completed = assertIs<FiniteSolveOutcome.Completed>(result.result.outcome)
                when (completed.verdict) {
                    FiniteSolveVerdict.SAT -> OpenTheoryResult.Sat(
                        OpenTheoryAssignment.Sampled(requireNotNull(completed.bestSample ?: sample)),
                        completed.stats,
                    )
                    FiniteSolveVerdict.UNSAT -> OpenTheoryResult.Unsat(completed.stats)
                    else -> error("inconclusive floating-point solve: ${completed.verdict}")
                }
            }
            is SourceExecutionResult.Refuted -> OpenTheoryResult.Unsat(SolveStats.EMPTY)
            else -> error("unexpected floating-point execution: $result")
        }
    }

    private fun solveSession(script: String): List<String> {
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = { snapshot ->
                when (val prepared = snapshot.parse().prepare(KlauseConfig.current.problemSettings())) {
                    is DeferredSourceOutcome.Refuted -> SmtSessionResult("unsat")
                    is DeferredSourceOutcome.Declined -> error("declined: ${prepared.reason} ${prepared.detail}")
                    is DeferredSourceOutcome.Ready -> {
                        val parsed = prepared.metadata as SmtLibProblem
                        when (val r = solveParsed(parsed)) {
                            is OpenTheoryResult.Sat ->
                                SmtSessionResult("sat", parsed.reconstructSessionModel(r.assignment))
                            is OpenTheoryResult.Unsat -> SmtSessionResult("unsat")
                            is OpenTheoryResult.Unknown -> error("unknown: ${r.reason}")
                        }
                    }
                }
            },
            respond = replies::add,
        )
        session.use { it.execute(SExprReader(script)) }
        return replies
    }

    @Test
    fun `canonical NaN and signed zero equality follow SMT-LIB semantics`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_FP)
            (push 1)
            (assert (= (fp #b0 #b111 #b001) (fp #b1 #b111 #b100)))
            (assert (= (fp #b0 #b111 #b001) (_ NaN 3 4)))
            (assert (not (fp.eq (_ NaN 3 4) (_ NaN 3 4))))
            (assert (not (= (_ +zero 3 4) (_ -zero 3 4))))
            (assert (fp.eq (_ +zero 3 4) (_ -zero 3 4)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct (fp #b0 #b111 #b001) (_ NaN 3 4)))
            (check-sat)
            (pop 1)
            """.trimIndent(),
        )
        assertEquals(listOf("sat", "unsat"), replies)
    }

    @Test
    fun `floating point arithmetic fma sqrt rem and roundToIntegral solve and evaluate`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_FP)
            (declare-const x (_ FloatingPoint 2 3))
            (declare-const y (_ FloatingPoint 2 3))
            (assert (= x ((_ to_fp 2 3) RNE 1.5)))
            (assert (= y ((_ to_fp 2 3) RNE 2.0)))
            (assert (fp.eq (fp.add RNE x y) ((_ to_fp 2 3) RNE 3.5)))
            (assert (fp.eq (fp.mul RNE x y) ((_ to_fp 2 3) RNE 3.0)))
            (assert (fp.eq (fp.sqrt RNE y) x))
            (assert (fp.eq (fp.rem ((_ to_fp 2 3) RNE 3.5) y) ((_ to_fp 2 3) RNE (- 0.5))))
            (assert (fp.eq (fp.roundToIntegral RNE x) y))
            (assert (fp.eq (fp.roundToIntegral RTZ x) ((_ to_fp 2 3) RNE 1.0)))
            (assert (fp.lt ((_ to_fp 2 3) RNE 1.0) x y ((_ to_fp 2 3) RNE 3.0)))
            (check-sat)
            (get-value ((fp.add RNE x y) (fp.fma RNE x y ((_ to_fp 2 3) RNE (- 3.0))) (fp.isNormal x)))
            """.trimIndent(),
        )
        assertEquals("sat", replies[0])
        assertEquals(
            "(((fp.add RNE x y) (fp #b0 #b10 #b11)) " +
                "((fp.fma RNE x y ((_ to_fp 2 3) RNE (- 3.0))) (fp #b0 #b00 #b00)) " +
                "((fp.isNormal x) true))",
            replies[1],
        )
    }

    @Test
    fun `fp to_real and symbolic real to_fp enforce exact rounding intervals`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_FPLRA)
            (declare-const r Real)
            (declare-const f (_ FloatingPoint 2 3))
            (assert (= f ((_ to_fp 2 3) RNE r)))
            (assert (= f ((_ to_fp 2 3) RNE 1.5)))
            (assert (> r 1.55))
            (check-sat)
            (get-value ((fp.to_real f)))
            """.trimIndent(),
        )
        assertEquals("sat", replies[0])
        assertEquals("(((fp.to_real f) (/ 3.0 2.0)))", replies[1])

        // For FP(2,3), 1.5 has ULP = 0.25 and LSB = 0 (even), so midpoint 1.625 rounds to 1.5 under RNE,
        // while anything > 1.625 must round to 1.75.
        val unsatReplies = solveSession(
            """
            (set-logic QF_FPLRA)
            (declare-const r Real)
            (assert (> r 1.625))
            (assert (= ((_ to_fp 2 3) RNE r) ((_ to_fp 2 3) RNE 1.5)))
            (check-sat)
            """.trimIndent(),
        )
        assertEquals(listOf("unsat"), unsatReplies)
    }

    @Test
    fun `unspecified fp min zero sign and out-of-range fp to_ubv stay congruent`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_BVFP)
            (declare-const z (_ FloatingPoint 2 3))
            (assert (= z (fp.min (_ +zero 2 3) (_ -zero 2 3))))
            (assert (= z (_ +zero 2 3)))
            (assert (= ((_ fp.to_ubv 4) RNE (_ NaN 2 3)) #b1010))
            (check-sat)
            (get-value ((fp.min (_ +zero 2 3) (_ -zero 2 3)) ((_ fp.to_ubv 4) RNE (_ NaN 2 3))))
            """.trimIndent(),
        )
        assertEquals("sat", replies[0])
        assertEquals(
            "(((fp.min (_ +zero 2 3) (_ -zero 2 3)) (fp #b0 #b00 #b00)) " +
                "(((_ fp.to_ubv 4) RNE (_ NaN 2 3)) #b1010))",
            replies[1],
        )

        val unsatReplies = solveSession(
            """
            (set-logic QF_BVFP)
            (assert (= ((_ fp.to_ubv 4) RNE (_ NaN 2 3)) #b0001))
            (assert (= ((_ fp.to_ubv 4) RNE (fp #b1 #b11 #b01)) #b0010))
            (check-sat)
            """.trimIndent(),
        )
        assertEquals(listOf("unsat"), unsatReplies)
    }

    @Test
    fun `floating point combines with bitvectors arrays datatypes and uninterpreted functions`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic ALL)
            (declare-datatype Box ((box (val (_ FloatingPoint 2 3)))))
            (declare-fun g ((_ FloatingPoint 2 3)) (_ BitVec 4))
            (declare-const a (Array (_ FloatingPoint 2 3) Box))
            (declare-const b (_ BitVec 5))
            (declare-const f (_ FloatingPoint 2 3))
            (assert (= f ((_ to_fp 2 3) b)))
            (assert (= (g f) ((_ fp.to_sbv 4) RTZ ((_ to_fp 2 3) RNE (- 2.5)))))
            (assert (= (select a f) (box f)))
            (assert (fp.isNormal f))
            (check-sat)
            (get-value ((g f) (= (val (select a f)) f)))
            """.trimIndent(),
        )
        assertEquals("sat", replies[0])
        assertEquals("(((g f) #b1110) ((= (val (select a f)) f) true))", replies[1])
    }

    @Test
    fun `Float16 sort with symbolic rounding mode solves cleanly`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_FP)
            (declare-const rm RoundingMode)
            (declare-const a Float16)
            (declare-const b Float16)
            (assert (= a ((_ to_fp 5 11) RNE 1.0)))
            (assert (= b ((_ to_fp 5 11) RNE 0.0001)))
            (assert (fp.gt (fp.add rm a b) a))
            (check-sat)
            (get-value (rm))
            """.trimIndent(),
        )
        // Only RTP rounds 1.0 + 0.0001 (> 1.0, < 1.0 + 2^-11) upward to next Float16.
        assertEquals("sat", replies[0])
        assertEquals("((rm RTP))", replies[1])
    }

    @Test
    fun `wide exponent constant fp to_real and fp to_ubv solve without fixed width cutoff`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_FPLRA)
            (declare-const r Real)
            (assert (= r (fp.to_real (_ +zero 21 2))))
            (check-sat)
            (get-value (r))
            """.trimIndent(),
        )
        assertEquals("sat", replies[0])
        assertEquals("((r 0.0))", replies[1])

        val wideBvReplies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic QF_BVFP)
            (declare-const u (_ BitVec 4))
            (assert (= u ((_ fp.to_ubv 4) RTZ (fp #b0 #b${"0".repeat(33)} #b1))))
            (check-sat)
            (get-value (u))
            """.trimIndent(),
        )
        assertEquals("sat", wideBvReplies[0])
        assertEquals("((u #b0000))", wideBvReplies[1])
    }

    @Test
    fun `real to_fp with builtin pi passes source witness validation`() {
        val replies = solveSession(
            """
            (set-option :produce-models true)
            (set-logic ALL)
            (declare-const x (_ FloatingPoint 2 3))
            (assert (= x ((_ to_fp 2 3) RNE pi)))
            (assert (fp.isNormal x))
            (check-sat)
            (get-value (x))
            """.trimIndent(),
        )
        assertEquals("sat", replies[0])
        assertEquals("((x (fp #b0 #b10 #b10)))", replies[1])
    }
}
