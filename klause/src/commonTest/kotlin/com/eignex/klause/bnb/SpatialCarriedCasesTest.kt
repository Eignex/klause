package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZincWithMetadata
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.numericalFunctionSource
import com.eignex.klause.formats.mps.toQuadraticSourceProblem
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.AmplNlWitnessCheck
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.PolynomialStrategyParams
import com.eignex.klause.solver.pipeline.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.SpatialBnbGraphBuilder
import com.eignex.klause.solver.pipeline.SpatialBnbGraphResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.StringCharSource
import kotlin.math.asinh
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.sin
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SpatialCarriedCasesTest {

    private fun executeLp(
        lpText: String,
        operation: ExecutionOperation,
        nodeLimit: Long = 10_000L,
    ): SourceExecutionResult {
        val source = requireNotNull(Lp.parse(lpText).numericalFunctionSource())
        val inv = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(source, ProblemSettings()), operation, FiniteEngine.FIXED),
        )
        return SourceSetup.execute(
            SourceExecutionRequest(
                inv,
                finiteRequest = { shape ->
                    FiniteSolveRequest(
                        shape, FiniteEngine.FIXED, PresolveConfig.parse("off"), true, false, ExecutionControl.Never,
                        presolveBudget = PresolveBudget(8_000_000L), cores = 1, executionOptions = ExecutionOptions(),
                        randomSeed = 1L, defaultArms = 1, lpConfig = LpConfig.AUTO,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                        nodeBudget = NodeBudget(nodeLimit), solveBudgetMillis = null,
                        allSolutions = false, solutionCap = null, deadlineExceeded = { false },
                        onEvent = null, onPortfolioEvent = null,
                    )
                },
                polynomial = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        backtrack = BacktrackParams(nodeBudget = NodeBudget(nodeLimit)),
                    ),
                ),
            ),
            SourceExecutionCallbacks(),
        )
    }

    private fun executeMps(
        mpsText: String,
        operation: ExecutionOperation,
        nodeLimit: Long = 10_000L,
        functions: Boolean = false,
    ): SourceExecutionResult {
        val model = Mps.parse(mpsText)
        val source = requireNotNull(
            if (functions) model.numericalFunctionSource() else model.toQuadraticSourceProblem(),
        )
        val inv = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(source, ProblemSettings()), operation, FiniteEngine.FIXED),
        )
        return SourceSetup.execute(
            SourceExecutionRequest(
                inv,
                finiteRequest = { shape ->
                    FiniteSolveRequest(
                        shape, FiniteEngine.FIXED, PresolveConfig.parse("off"), true, false, ExecutionControl.Never,
                        presolveBudget = PresolveBudget(8_000_000L), cores = 1, executionOptions = ExecutionOptions(),
                        randomSeed = 1L, defaultArms = 1, lpConfig = LpConfig.AUTO,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                        nodeBudget = NodeBudget(nodeLimit), solveBudgetMillis = null,
                        allSolutions = false, solutionCap = null, deadlineExceeded = { false },
                        onEvent = null, onPortfolioEvent = null,
                    )
                },
                polynomial = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        backtrack = BacktrackParams(nodeBudget = NodeBudget(nodeLimit)),
                    ),
                ),
            ),
            SourceExecutionCallbacks(),
        )
    }

    private fun executeNl(
        nlText: String,
        operation: ExecutionOperation,
        nodeLimit: Long = 10_000L,
    ): SourceExecutionResult {
        val source = requireNotNull(AmplNl.parse(nlText).toNumericalPolynomialSource())
        val inv = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(source, ProblemSettings()), operation, FiniteEngine.FIXED),
        )
        return SourceSetup.execute(
            SourceExecutionRequest(
                inv,
                finiteRequest = { shape ->
                    FiniteSolveRequest(
                        shape, FiniteEngine.FIXED, PresolveConfig.parse("off"), true, false, ExecutionControl.Never,
                        presolveBudget = PresolveBudget(8_000_000L), cores = 1, executionOptions = ExecutionOptions(),
                        randomSeed = 1L, defaultArms = 1, lpConfig = LpConfig.AUTO,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                        nodeBudget = NodeBudget(nodeLimit), solveBudgetMillis = null,
                        allSolutions = false, solutionCap = null, deadlineExceeded = { false },
                        onEvent = null, onPortfolioEvent = null,
                    )
                },
                polynomial = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        backtrack = BacktrackParams(nodeBudget = NodeBudget(nodeLimit)),
                    ),
                ),
            ),
            SourceExecutionCallbacks(),
        )
    }

    private fun executeFzn(
        fznText: String,
        operation: ExecutionOperation,
        nodeLimit: Long = 5_000L,
    ): SourceExecutionResult {
        val program = parseFlatZincWithMetadata(StringCharSource(fznText))
        val inv = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(program.problem),
                operation,
                FiniteEngine.FIXED,
                objective = program.linearObjective(),
                maximize = program.solve is SolveDirective.Maximize,
            ),
        )
        return SourceSetup.execute(
            SourceExecutionRequest(
                inv,
                finiteRequest = { shape ->
                    FiniteSolveRequest(
                        shape, FiniteEngine.FIXED, PresolveConfig.parse("off"), true, false, ExecutionControl.Never,
                        presolveBudget = PresolveBudget(8_000_000L), cores = 1, executionOptions = ExecutionOptions(),
                        randomSeed = 1L, defaultArms = 1, lpConfig = LpConfig.AUTO,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                        nodeBudget = NodeBudget(nodeLimit), solveBudgetMillis = null,
                        allSolutions = false, solutionCap = null, deadlineExceeded = { false },
                        onEvent = null, onPortfolioEvent = null,
                    )
                },
                polynomial = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        backtrack = BacktrackParams(nodeBudget = NodeBudget(nodeLimit)),
                    ),
                ),
            ),
            SourceExecutionCallbacks(),
        )
    }

    private fun parseRealDouble(text: String): Double {
        val slash = text.indexOf('/')
        if (slash < 0) return text.toDouble()
        return text.substring(0, slash).toDouble() / text.substring(slash + 1).toDouble()
    }

    @Test
    fun `flatzinc transcendental builtins solve golden search and spiral relations`() {
        // Golden-search-style transcendental optimization: minimize cos(x) + 0.1*exp(x) on [0, 3].
        // Under FlatZinc's zero optimality gap and positive feasibility tolerance, the irrational optimum
        // converges to a tight incumbent near x ~ 2.41 where -sin(x) + 0.1*exp(x) = 0.
        val fznSearch = """
            var 0.0..3.0: x :: output_var;
            var -1.0..1.0: c;
            var 0.0..25.0: e;
            var -2.0..5.0: obj :: output_var;
            constraint float_cos(x, c);
            constraint float_exp(x, e);
            constraint float_lin_eq([1.0, 0.1, -1.0], [c, e, obj], 0.0);
            solve minimize obj;
        """.trimIndent()
        val resSearch = assertIs<SourceExecutionResult.Linear>(executeFzn(fznSearch, ExecutionOperation.OPTIMIZE))
        val searchOpt = assertIs<OpenTheoryExecution.Optimize>(resSearch.result).result
        val (xVal, objVal) = when (searchOpt) {
            is OpenTheoryOptimum.Optimal -> parseRealDouble(searchOpt.assignment.realValue(0)) to
                searchOpt.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                val inc = requireNotNull(searchOpt.incumbent)
                val v = requireNotNull(searchOpt.value)
                parseRealDouble(inc.realValue(0)) to v.toDouble()
            }
            else -> error("unexpected golden_search result: $searchOpt")
        }
        assertEquals(cos(xVal) + 0.1 * exp(xVal), objVal, 1e-3)
        // Exact min of cos(x) + 0.1*exp(x) on [0, 3] is ~ 0.31096 at x ~ 2.1333 (-sin(x) + 0.1*exp(x) = 0).
        val approxMin = cos(2.1333) + 0.1 * exp(2.1333)
        assertEquals(approxMin, objVal, 1e-2)

        // Exact-endpoint transcendental minimization: minimize exp(x) - cos(x) on [0, 3] -> unique min 0.0 at x = 0.
        val fznExactMin = """
            var 0.0..3.0: x :: output_var;
            var -1.0..1.0: c;
            var 0.0..25.0: e;
            var -2.0..25.0: obj :: output_var;
            constraint float_cos(x, c);
            constraint float_exp(x, e);
            constraint float_lin_eq([1.0, -1.0, -1.0], [e, c, obj], 0.0);
            solve minimize obj;
        """.trimIndent()
        val resExactMin = assertIs<SourceExecutionResult.Linear>(executeFzn(fznExactMin, ExecutionOperation.OPTIMIZE))
        val exactMinResult = assertIs<OpenTheoryExecution.Optimize>(resExactMin.result).result
        val exactMinVal = when (exactMinResult) {
            is OpenTheoryOptimum.Optimal -> exactMinResult.value.toDouble()
            is OpenTheoryOptimum.Bounded -> requireNotNull(exactMinResult.value).toDouble()
            else -> error("unexpected exactMin result: $exactMinResult")
        }
        assertEquals(0.0, exactMinVal, 1e-4)

        // Golden-spiral polar coordinates: r = exp(0.2 * theta), x = r * cos(theta), y = r * sin(theta).
        val fznSpiral = """
            var 1.0..1.0: theta;
            var 0.2..0.2: scaled;
            var 1.0..2.0: r;
            var 0.0..1.0: cs;
            var 0.0..1.0: sn;
            var 0.0..2.0: x;
            var 0.0..2.0: y;
            var 0.0..2.0: s;
            constraint float_exp(scaled, r);
            constraint float_cos(theta, cs);
            constraint float_sin(theta, sn);
            constraint float_times(r, cs, x);
            constraint float_times(r, sn, y);
            constraint float_sqrt(r, s);
            solve satisfy;
        """.trimIndent()
        val resSpiral = assertIs<SourceExecutionResult.Polynomial>(executeFzn(fznSpiral, ExecutionOperation.SATISFY))
        val satSpiral = assertIs<OpenTheoryResult.Sat>(resSpiral.result.result)
        assertEquals(exp(0.2), parseRealDouble(satSpiral.assignment.realValue(2)), 1e-4)
        assertEquals(exp(0.2) * cos(1.0), parseRealDouble(satSpiral.assignment.realValue(5)), 1e-4)
        assertEquals(exp(0.2) * sin(1.0), parseRealDouble(satSpiral.assignment.realValue(6)), 1e-4)
        assertEquals(sqrt(exp(0.2)), parseRealDouble(satSpiral.assignment.realValue(7)), 1e-4)
    }

    @Test
    fun `flatzinc float pow supports variable exponent and non integer exponent`() {
        val fzn = """
            var 2.0..2.0: a;
            var 1.5..3.0: b;
            var 4.0..4.0: c;
            constraint float_pow(a, b, c);
            solve satisfy;
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Polynomial>(executeFzn(fzn, ExecutionOperation.SATISFY))
        val sat = assertIs<OpenTheoryResult.Sat>(res.result.result)
        assertEquals(2.0, parseRealDouble(sat.assignment.realValue(1)), 1e-4)
    }

    @Test
    fun `lp variable pow tree solves with both base and exponent variable`() {
        val lp = """
            Minimize
                z
            Subject To
                x + y = 5
            Bounds
                2 <= x <= 3
                2 <= y <= 3
                0 <= z <= 50
            General Constraints
                z = NL : ( POW , -1 , -1 ) ( VARIABLE , x , 0 ) ( VARIABLE , y , 0 )
            End
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Linear>(executeLp(lp, ExecutionOperation.OPTIMIZE))
        val exec = assertIs<OpenTheoryExecution.Optimize>(res.result)
        val objVal = when (val r = exec.result) {
            is OpenTheoryOptimum.Optimal -> r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(com.eignex.klause.solver.result.TerminationReason.SearchExhausted, r.reason)
                assertTrue(exec.numericalNonrationalGapBound != null)
                exec.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected optimum result: $r")
        }
        // On x + y = 5, x in [2, 3]: min of x^(5-x) is at x=2 -> 2^3 = 8 (vs x=3 -> 3^2 = 9).
        assertEquals(8.0, objVal, 2e-2)
    }

    @Test
    fun `ampl nl variable pow and presolve fixed operands solve cleanly`() {
        // Minimize v0^v1 subject to v0 in [2, 3], v1 in [2, 3], v0 + v1 = 5.
        val nl = """
            g3 1 1 0
             2 1 1 0 0 0
             0 1
             0 0
             2 0 0
             0 0 0 1
             0 0 0 0 0
             2 0
             0 0
             0 0 0 0 0
            C0
            n0
            O0 0
            o5
            v0
            v1
            r
            4 5
            b
            0 2 3
            0 2 3
            k1
            1
            J0 2
            0 1
            1 1
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Linear>(executeNl(nl, ExecutionOperation.OPTIMIZE))
        val exec = assertIs<OpenTheoryExecution.Optimize>(res.result)
        val (assignment, objVal) = when (val r = exec.result) {
            is OpenTheoryOptimum.Optimal -> r.assignment to r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(com.eignex.klause.solver.result.TerminationReason.SearchExhausted, r.reason)
                assertTrue(exec.numericalNonrationalGapBound != null)
                requireNotNull(r.incumbent) to exec.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected optimum result: $r")
        }
        assertEquals(8.0, objVal, 2e-2)
        val x0 = parseRealDouble(assignment.realValue(0))
        val x1 = parseRealDouble(assignment.realValue(1))
        val checked = AmplNl.checkWitness(nl, doubleArrayOf(x0, x1), absoluteTolerance = 1e-4)
        val accepted = assertIs<AmplNlWitnessCheck.Accepted>(checked)
        assertEquals(8.0, accepted.objective!!, 2e-2)
    }

    @Test
    fun `mixed integer logistic mps closes optimality gap through direct operator`() {
        val mps = """
            NAME MIXED_LOGISTIC
            ROWS
             N OBJ
             G LINK
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                B OBJ 0.2 LINK -2
                MARK1 'MARKER' 'INTEND'
                X OBJ -0.1 LINK 1
                Y OBJ 1
            RHS
                R LINK -1
            BOUNDS
             UP BND X 4
             LO BND X -4
             UP BND Y 1
             LO BND Y 0
            GENCONS
             LOGISTIC CURVE
                X Y
            ENDATA
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Linear>(
            executeMps(mps, ExecutionOperation.OPTIMIZE, nodeLimit = 5_000L, functions = true),
        )
        val opt = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(res.result).result)
        // B=0 -> x >= -1, min(logistic(x) - 0.1*x) over [-1, 4] is at x = -1: ~0.3689.
        // B=1 -> x >= 1, min(0.2 + logistic(x) - 0.1*x) over [1, 4] is at x = 4: ~0.7820.
        val expected = 1.0 / (1.0 + exp(1.0)) + 0.1
        assertEquals(expected, opt.value.toDouble(), 2e-3)
    }

    @Test
    fun `ampl nl variable asinh and acosh objectives close optimality gap`() {
        // Minimize asinh(x) + 0.5 * x on x in [-2, 3]: monotone increasing, min at x = -2.
        val nlAsinh = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 1
             0 0
             0 0 0 0 0
            O0 0
            o50
            v0
            b
            0 -2 3
            G0 1
            0 0.5
        """.trimIndent()
        val resAsinh = assertIs<SourceExecutionResult.Linear>(executeNl(nlAsinh, ExecutionOperation.OPTIMIZE))
        val execAsinh = assertIs<OpenTheoryExecution.Optimize>(resAsinh.result)
        val (asinhAssign, asinhVal) = when (val r = execAsinh.result) {
            is OpenTheoryOptimum.Optimal -> r.assignment to r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(com.eignex.klause.solver.result.TerminationReason.SearchExhausted, r.reason)
                assertTrue(execAsinh.numericalNonrationalGapBound != null)
                requireNotNull(r.incumbent) to execAsinh.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected asinh result: $r")
        }
        assertEquals(asinh(-2.0) - 1.0, asinhVal, 2e-2)
        val chkAsinh = AmplNl.checkWitness(nlAsinh, doubleArrayOf(parseRealDouble(asinhAssign.realValue(0))), 1e-4)
        assertIs<AmplNlWitnessCheck.Accepted>(chkAsinh)

        // Minimize acosh(x) - 0.5 * x on x in [1, 4]: derivative 1/sqrt(x^2-1) - 0.5 = 0 -> x = sqrt(5).
        val nlAcosh = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 1
             0 0
             0 0 0 0 0
            O0 0
            o52
            v0
            b
            0 1 4
            G0 1
            0 -0.5
        """.trimIndent()
        val resAcosh = assertIs<SourceExecutionResult.Linear>(executeNl(nlAcosh, ExecutionOperation.OPTIMIZE))
        val execAcosh = assertIs<OpenTheoryExecution.Optimize>(resAcosh.result)
        val (acoshAssign, acoshVal) = when (val r = execAcosh.result) {
            is OpenTheoryOptimum.Optimal -> r.assignment to r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(com.eignex.klause.solver.result.TerminationReason.SearchExhausted, r.reason)
                assertTrue(execAcosh.numericalNonrationalGapBound != null)
                requireNotNull(r.incumbent) to execAcosh.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected acosh result: $r")
        }
        assertEquals(-0.5, acoshVal, 2e-2)
        val chkAcosh = AmplNl.checkWitness(nlAcosh, doubleArrayOf(parseRealDouble(acoshAssign.realValue(0))), 1e-4)
        assertIs<AmplNlWitnessCheck.Accepted>(chkAcosh)
    }

    @Test
    fun `cosine at 1e100 and tangent near pole and tightly scaled reciprocal solve`() {
        // Cosine at fixed argument 1e100 via Payne-Hanek range reduction: minimize cos(1e100) + v0 on v0 in [0, 1].
        val nlCosHuge = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 1
             0 0
             0 0 0 0 0
            O0 0
            o46
            n1e100
            b
            0 0 1
            G0 1
            0 1
        """.trimIndent()
        val resCos = assertIs<SourceExecutionResult.Linear>(executeNl(nlCosHuge, ExecutionOperation.OPTIMIZE))
        val execCos = assertIs<OpenTheoryExecution.Optimize>(resCos.result)
        val cosVal = when (val r = execCos.result) {
            is OpenTheoryOptimum.Optimal -> r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(
                    com.eignex.klause.solver.result.TerminationReason.SearchExhausted,
                    r.reason,
                    "cos(1e100) r=$r nonrat=${execCos.numericalNonrationalGapBound}",
                )
                assertTrue(execCos.numericalNonrationalGapBound != null)
                execCos.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected cos(1e100) result: $r")
        }
        assertEquals(cos(1e100), cosVal, 1e-5)

        // Tangent near a pole: x in [1.56, 1.57], minimize tan(x).
        val nlTanPole = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o38
            v0
            b
            0 1.56 1.57
        """.trimIndent()
        val resTan = assertIs<SourceExecutionResult.Linear>(executeNl(nlTanPole, ExecutionOperation.OPTIMIZE))
        val execTan = assertIs<OpenTheoryExecution.Optimize>(resTan.result)
        val tanVal = when (val r = execTan.result) {
            is OpenTheoryOptimum.Optimal -> r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(com.eignex.klause.solver.result.TerminationReason.SearchExhausted, r.reason)
                assertTrue(execTan.numericalNonrationalGapBound != null)
                execTan.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected tan near pole result: $r")
        }
        assertEquals(kotlin.math.tan(1.56), tanVal, 0.05)

        // Tightly scaled reciprocal: minimize 1 / x on [1e-4, 2e-4].
        val nlRecip = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o3
            n1
            v0
            b
            0 0.0001 0.0002
        """.trimIndent()
        val resRecip = assertIs<SourceExecutionResult.Linear>(executeNl(nlRecip, ExecutionOperation.OPTIMIZE))
        val optRecip = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(resRecip.result).result,
        )
        // Under default absolute tolerance 1e-7, x up to 2e-4 + 1e-7 = 2.001e-4 is feasible -> 1/x >= 4997.5.
        assertTrue(optRecip.value.toDouble() in 4997.0..5001.0, "got ${optRecip.value.toDouble()}")
        val recipChk = AmplNl.checkWitness(
            nlRecip,
            doubleArrayOf(parseRealDouble(optRecip.assignment.realValue(0))),
            absoluteTolerance = 1e-6,
        )
        assertIs<AmplNlWitnessCheck.Accepted>(recipChk)
    }

    @Test
    fun `ampl nl independent witness checker accepts valid and rejects invalid points`() {
        val nl = """
            g3 1 1 0
             2 1 1 0 0 1
             1 1
             0 0
             2 0 0
             0 0 0 1
             0 0 0 0 0
             0 1
             0 0
             0 0 0 0 0
            C0
            o2
            v0
            v1
            L0
            o29
            v0
            n0
            O0 0
            o44
            v1
            r
            0 2 6
            b
            0 0 4
            0 0 2
            G0 1
            0 1
        """.trimIndent()
        // Valid: x0 = 2, x1 = 1 -> x0*x1 = 2 in [2, 6], x0 > 0 true, obj = exp(1) + 2.
        val ok = assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nl, doubleArrayOf(2.0, 1.0)))
        assertEquals(exp(1.0) + 2.0, ok.objective!!, 1e-6)
        assertEquals(0.0, ok.maxViolation, 1e-12)

        // Violated row: x0 = 1, x1 = 1 -> x0*x1 = 1 < 2.
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nl, doubleArrayOf(1.0, 1.0)))

        // Violated logical constraint L0 (x0 > 0): x0 = 0, x1 = 2 -> rejected.
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nl, doubleArrayOf(0.0, 2.0)))

        // Violated variable bound: x0 = 5 > 4 -> rejected.
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nl, doubleArrayOf(5.0, 1.0)))
    }

    @Test
    fun `affine linked logistic with free argument and free linked objective solves`() {
        // Free x, free z, y = logistic(x), z = 2*y + 1, minimize z -> infimum 1 (or bounded below at 1 via y >= 0).
        // With x >= 0, min logistic(x) = 0.5 -> min z = 2.0 (free x upper, free z!).
        val lp = """
            Minimize
                z
            Subject To
                link: z - 2 y = 1
            Bounds
                x >= 0
                y >= 0
                y <= 1
                z free
            General Constraints
                c1: y = LOGISTIC ( x )
            End
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Linear>(executeLp(lp, ExecutionOperation.OPTIMIZE))
        val opt = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(res.result).result)
        assertEquals(2.0, opt.value.toDouble(), 1e-3)
    }

    @Test
    fun `guarded variable division and one variable conditional with strict distinct zero guard solve`() {
        // Guarded variable division: if (v0 != 0) then 1/v0 else 0, subject to v0 in [-2, 2], minimize result.
        // Guarded reciprocal on v0 in [0, 2] with v0 >= 0.5 or v0 = 0.
        // Minimize (if (v0 > 0) then 1/v0 else 5) on v0 in [0, 2]:
        // At v0 <= 0 -> 5; at v0 = 2 -> 0.5 -> unique minimum 0.5 at v0 = 2 even under positive tolerance!
        val nlGuarded = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o35
            o29
            v0
            n0
            o3
            n1
            v0
            n5
            b
            0 0 2
        """.trimIndent()
        val resGuarded = assertIs<SourceExecutionResult.Linear>(executeNl(nlGuarded, ExecutionOperation.OPTIMIZE))
        val optGuarded = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(resGuarded.result).result,
        )
        assertEquals(0.5, optGuarded.value.toDouble(), 1e-2)
        val xGuarded = parseRealDouble(optGuarded.assignment.realValue(0))
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlGuarded, doubleArrayOf(xGuarded), 1e-3))

        // One-variable conditional with strict distinct-zero guard:
        // minimize (if (v0 != 0) then v0 + 1 else 0) on v0 in [0, 2] -> unique min 0 at v0 = 0!
        val nlCond = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o35
            o30
            v0
            n0
            o0
            v0
            n1
            n0
            b
            0 0 2
        """.trimIndent()
        val resCond = assertIs<SourceExecutionResult.Linear>(executeNl(nlCond, ExecutionOperation.OPTIMIZE))
        val optCond = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(resCond.result).result,
        )
        assertEquals(0.0, optCond.value.toDouble(), 1e-3)
        val xCond = parseRealDouble(optCond.assignment.realValue(0))
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlCond, doubleArrayOf(xCond), 1e-3))
    }

    @Test
    fun `wide rational power and tightly bounded nested quotient and pinned real extrema solve`() {
        // Wide mixed-analytic power: minimize v0^(3/2) + exp(v1) on v0 in [1, 100], v1 in [-2, 2], v0 + v1 >= 4.
        val nlRatPow = """
            g3 1 1 0
             2 1 1 0 0 0
             0 1
             0 0
             2 0 0
             0 0 0 1
             0 0 0 0 0
             2 0
             0 0
             0 0 0 0 0
            C0
            n0
            O0 0
            o0
            o5
            v0
            n1.5
            o44
            v1
            r
            2 4
            b
            0 1 100
            0 -2 2
            k1
            1
            J0 2
            0 1
            1 1
        """.trimIndent()
        val resRatPow = assertIs<SourceExecutionResult.Linear>(executeNl(nlRatPow, ExecutionOperation.OPTIMIZE))
        val execRatPow = assertIs<OpenTheoryExecution.Optimize>(resRatPow.result)
        val (rpAssign, rpObj) = when (val r = execRatPow.result) {
            is OpenTheoryOptimum.Optimal -> r.assignment to r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> {
                assertEquals(com.eignex.klause.solver.result.TerminationReason.SearchExhausted, r.reason)
                requireNotNull(r.incumbent) to execRatPow.numericalNonrationalGapBound!!.toDouble()
            }
            else -> error("unexpected rational power result: $r")
        }
        // Exact min of v0^1.5 + exp(v1) on v0 + v1 >= 4 is ~7.91196 near v0 ~ 3.04, v1 ~ 0.96.
        assertEquals(7.91196, rpObj, 2e-2)
        val rpChk = AmplNl.checkWitness(
            nlRatPow,
            doubleArrayOf(parseRealDouble(rpAssign.realValue(0)), parseRealDouble(rpAssign.realValue(1))),
            1e-3,
        )
        assertIs<AmplNlWitnessCheck.Accepted>(rpChk)

        // Tightly bounded nested quotient: minimize 1 / (1 + 1 / v0) = v0 / (v0 + 1) on v0 in [1, 3].
        // Monotone increasing -> min at v0 = 1 -> 0.5.
        val nlQuot = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o3
            n1
            o0
            n1
            o3
            n1
            v0
            b
            0 1 3
        """.trimIndent()
        val resQuot = assertIs<SourceExecutionResult.Linear>(executeNl(nlQuot, ExecutionOperation.OPTIMIZE))
        val optQuot = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(resQuot.result).result,
        )
        assertEquals(0.5, optQuot.value.toDouble(), 1e-3)
        val qChk = AmplNl.checkWitness(nlQuot, doubleArrayOf(parseRealDouble(optQuot.assignment.realValue(0))), 1e-3)
        assertIs<AmplNlWitnessCheck.Accepted>(qChk)

        // Tightly pinned real extrema: minimize max(v0, 2 - v0) on v0 in [0, 3] -> min 1.0 at v0 = 1.0.
        val nlExt = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o12
            2
            v0
            o1
            n2
            v0
            b
            0 0 3
        """.trimIndent()
        val resExt = executeNl(nlExt, ExecutionOperation.OPTIMIZE)
        val extOutcome = requireNotNull(resExt.linearSource)
        assertEquals(com.eignex.klause.solver.pipeline.LinearSourceConclusion.OPTIMAL, extOutcome.conclusion)
        val extIncumbent = requireNotNull(extOutcome.incumbent)
        assertEquals(1.0, requireNotNull(extIncumbent.objective).toDouble(), 1e-3)
        val extChk = AmplNl.checkWitness(nlExt, doubleArrayOf(extIncumbent.values[0].toDouble()), 1e-3)
        assertIs<AmplNlWitnessCheck.Accepted>(extChk)
    }

    @Test
    fun `standalone and combined nonconvex quadratic mps solve within 10000 numerical nodes`() {
        // Nonconvex concave bilinear objective: minimize -x*y s.t. x + y <= 3, x,y in [0, 3] -> min -2.25 at x=y=1.5.
        val mpsQuad = """
            NAME NONCONVEX_BILINEAR
            ROWS
             N OBJ
             L SUM
            COLUMNS
                X SUM 1
                Y SUM 1
            RHS
                R SUM 3
            BOUNDS
             LO BND X 0
             UP BND X 3
             LO BND Y 0
             UP BND Y 3
            QUADOBJ
                X Y -1
            ENDATA
        """.trimIndent()
        val resQuad = assertIs<SourceExecutionResult.Linear>(
            executeMps(mpsQuad, ExecutionOperation.OPTIMIZE, nodeLimit = 10_000L, functions = false),
        )
        val optQuad = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(resQuad.result).result,
        )
        assertEquals(-2.25, optQuad.value.toDouble(), 1e-2)

        // Combined nonconvex QCP (quadratic objective + nonconvex quadratic constraint x*y >= 1, x^2 + y^2 <= 5):
        // minimize x - 2*y + 0.5*x^2 subject to x*y >= 1, x^2 + y^2 <= 5, x in [0, 3], y in [0, 3].
        val mpsCombined = """
            NAME COMBINED_QCP
            ROWS
             N OBJ
             G PROD
             L DISK
            COLUMNS
                X OBJ 1
                Y OBJ -2
            RHS
                R PROD 1
                R DISK 5
            BOUNDS
             LO BND X 0
             UP BND X 3
             LO BND Y 0
             UP BND Y 3
            QUADOBJ
                X X 1
            QCMATRIX PROD
                X Y 0.5
                Y X 0.5
            QCMATRIX DISK
                X X 1
                Y Y 1
            ENDATA
        """.trimIndent()
        val resComb = assertIs<SourceExecutionResult.Linear>(
            executeMps(mpsCombined, ExecutionOperation.OPTIMIZE, nodeLimit = 10_000L, functions = false),
        )
        val optComb = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(resComb.result).result,
        )
        // At y = 2.18, x = 1/y ~ 0.4587, x^2 + y^2 = 4.96 <= 5 -> obj = 0.4587 - 4.36 + 0.105 ~ -3.796;
        // Exact min on x*y = 1, x^2 + y^2 = 5 -> (x, y) = ((sqrt(7)-sqrt(3))/2, (sqrt(7)+sqrt(3))/2):
        // obj = 0.45685 - 2*2.18890 + 0.5*0.45685^2 ~ -3.8166.
        val xStar = (sqrt(7.0) - sqrt(3.0)) / 2.0
        val yStar = (sqrt(7.0) + sqrt(3.0)) / 2.0
        val expected = xStar - 2.0 * yStar + 0.5 * xStar * xStar
        assertEquals(expected, optComb.value.toDouble(), 2e-2)
    }

    @Test
    fun `ampl nl witness checker rejects impossible strict self comparison and declines overlapping enclosures`() {
        // Logical constraint L0: v0 * v0 < v0 * v0, tested at v0 = 2.0 with zero tolerance.
        val nlSquareSelfLt = """
            g3 1 1 0
             1 0 0 0 0 1
             0 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            L0
            o22
            o2
            v0
            v0
            o2
            v0
            v0
            b
            3
        """.trimIndent()
        val sqCheck = AmplNl.checkWitness(nlSquareSelfLt, doubleArrayOf(2.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Rejected>(sqCheck)

        // Logical constraint L0: sin(v0) < sin(v0) at v0 = 1.0 -> overlapping enclosures must decline.
        val nlSinSelfLt = """
            g3 1 1 0
             1 0 0 0 0 1
             0 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            L0
            o22
            o41
            v0
            o41
            v0
            b
            3
        """.trimIndent()
        val sinCheck = AmplNl.checkWitness(nlSinSelfLt, doubleArrayOf(1.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Unsupported>(sinCheck)

        // Algebraic row C0: v0 * v0 <= 3.9999999999999996 at v0 = 2.0 with zero tolerance must reject.
        val nlSquareRowViolation = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o2
            v0
            v0
            r
            1 3.9999999999999996
            b
            3
        """.trimIndent()
        val rowCheck = AmplNl.checkWitness(nlSquareRowViolation, doubleArrayOf(2.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Rejected>(rowCheck)
    }

    @Test
    fun `flatzinc tolerance relaxed real function accepts point within feasibility slack`() {
        val fzn = """
            var 0.0..0.0: x;
            var 1.00000001..1.00000001: y;
            constraint float_exp(x, y);
            solve satisfy;
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Polynomial>(executeFzn(fzn, ExecutionOperation.SATISFY))
        assertIs<OpenTheoryResult.Sat>(res.result.result)
    }

    @Test
    fun `flatzinc tolerance relaxed linear equality accepts point within feasibility slack`() {
        val fzn = """
            var 1.0..1.0: x;
            var 0.0..10.0: y;
            constraint float_lin_eq([1.0], [x], 1.00000001);
            constraint float_exp(x, y);
            solve satisfy;
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Polynomial>(executeFzn(fzn, ExecutionOperation.SATISFY))
        assertIs<OpenTheoryResult.Sat>(res.result.result)
    }

    @Test
    fun `fractional discrete disequality preserves half integer solution`() {
        val ne = Linear.real(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(0.5),
            realVars = intArrayOf(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.NE,
            bound = 0.0,
        )
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = arrayOf(ne),
        )
        val built = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(problem, null, false, Assumptions(), null),
        )
        val adapter = SpatialBnbAdapter.open(
            graph = built.build.graph,
            config = SpatialBnbConfig(numericalMode = true, satisfactionOnly = true),
            witnessChecker = SpatialWitnessChecker { pt, _, _ ->
                if (kotlin.math.abs(0.5 * pt[0]) > 1e-6) {
                    SpatialWitnessOutcome.Accepted(0.0, null, pt[0])
                } else {
                    SpatialWitnessOutcome.Rejected
                }
            },
        )
        requireNotNull(adapter)
        val term = adapter.use { BnbEngine(it).run(ExecutionControl.Never) }
        val opt = assertIs<BnbTerminal.Optimal>(term)
        assertEquals(1.0, opt.witness as Double, 1e-6)
    }

    @Test
    fun `ampl nl atan2 with conditional negative zero preserves negative pi branch`() {
        // atan2(if v0 >= 0 then -0.0 else 1.0, -1.0) <= -3.0, v0 in [-1, 1]
        val nl = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o48
            o35
            o28
            v0
            n0
            o16
            n0
            n1
            n-1
            r
            1 -3.0
            b
            0 -1.0 1.0
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Polynomial>(executeNl(nl, ExecutionOperation.SATISFY))
        val sat = assertIs<OpenTheoryResult.Sat>(res.result.result)
        val v0 = parseRealDouble(sat.assignment.realValue(0))
        assertTrue(v0 >= -1e-6, "Expected v0 >= 0 to select -0.0 branch, got $v0")
        val check = AmplNl.checkWitness(nl, doubleArrayOf(v0))
        assertIs<AmplNlWitnessCheck.Accepted>(check, "Witness rejected: $check")
    }

    @Test
    fun `flatzinc sin at large binary64 argument rejects zero witness`() {
        val fzn = """
            var 4503599627370496.0..4503599627370496.0: x;
            var 0.0..0.0: y;
            constraint float_sin(x, y);
            solve satisfy;
        """.trimIndent()
        val res = assertIs<SourceExecutionResult.Polynomial>(executeFzn(fzn, ExecutionOperation.SATISFY))
        assertIs<OpenTheoryResult.Unsat>(res.result.result)
    }

    @Test
    fun `ampl nl free variable complementarity requires zero activity`() {
        // Constant row body 1.0 complemented with free variable v0 (bound code 3) -> invalid at v0 = 0.0.
        val nl = """
            g3 1 1 0
             1 1 0 0 0 0
             0 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            n1
            r
            5 0 1
            b
            3
        """.trimIndent()
        val check = AmplNl.checkWitness(nl, doubleArrayOf(0.0), absoluteTolerance = 1e-7)
        assertIs<AmplNlWitnessCheck.Rejected>(check)
    }

    @Test
    fun `ampl nl piecewise evaluation detects cancellation error at zero tolerance`() {
        // Piecewise min(v0, 1) with slopes [1, 0], breakpoint [1], evaluated at v0 = 2^54 equals 1, not 0.
        val nl = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o64
            2
            n1
            n1
            n0
            v0
            r
            4 0
            b
            3
        """.trimIndent()
        val check = AmplNl.checkWitness(nl, doubleArrayOf(18014398509481984.0), absoluteTolerance = 0.0)
        assertIs<AmplNlWitnessCheck.Rejected>(check)
    }

    @Test
    fun `lp variable power preserves zero base branch in numerical and exact capture`() {
        val lp = """
            Minimize
                z
            Subject To
                fix_x: x = 0
                fix_y: y = 2
            Bounds
                0 <= x <= 1
                1 <= y <= 3
                0 <= z <= 10
            General Constraints
                z = NL : ( POW , -1 , -1 ) ( VARIABLE , x , 0 ) ( VARIABLE , y , 0 )
            End
        """.trimIndent()
        val numRes = assertIs<SourceExecutionResult.Linear>(executeLp(lp, ExecutionOperation.OPTIMIZE))
        val numExec = assertIs<OpenTheoryExecution.Optimize>(numRes.result)
        val numVal = when (val r = numExec.result) {
            is OpenTheoryOptimum.Optimal -> r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> requireNotNull(r.value).toDouble()
            else -> error("Expected feasible LP optimum, got $r")
        }
        assertEquals(0.0, numVal, 1e-6)

        val exactOverrides = com.eignex.klause.ir.SemanticOverrides(
            feasibilityTolerance = com.eignex.klause.ir.SourceTolerance(),
        )
        val exactSource = requireNotNull(Lp.parse(lp, overrides = exactOverrides).functionSource())
        val exactInv = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(exactSource.problem, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
            ),
        )
        val exactRes = assertIs<SourceExecutionResult.TranscendentalOptimization>(
            SourceSetup.execute(SourceExecutionRequest(exactInv)),
        )
        val exactOpt = assertIs<OpenTheoryOptimum.Optimal>(exactRes.result.result.result)
        assertEquals(0.0, exactOpt.value.toDouble(), 1e-9)
    }

    @Test
    fun `numerical fbbt encloses non binary64 integer coefficients outward`() {
        val row = Linear.exact(
            intArrayOf(com.eignex.klause.ir.Term.ofIntVar(0), com.eignex.klause.ir.Term.ofIntVar(1)),
            listOf(
                com.eignex.util.numbers.BigFraction.ofLong(9007199254740993L),
                com.eignex.util.numbers.BigFraction.ofLong(-9007199254740992L),
            ),
            LinearOp.EQ,
            com.eignex.util.numbers.BigFraction.ONE,
        )
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(1, 1), IntDomain(1, 1)),
            factors = arrayOf(row),
        )
        val built = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(problem, null, false, Assumptions(), null),
        )
        val boxes = Array(built.build.graph.numColumns) { built.build.graph.columns[it].numericalBox() }
        val prop = SpatialPropagator.propagateNumerical(built.build.graph, boxes)
        assertIs<SpatialPropagationResult.Tightened>(prop)
    }

    @Test
    fun `ampl nl witness checker certifies unary domains and preserves signed zero products`() {
        // sqrt((v0*v0 - v0*v0) - 1e-20) = 0 at v0 = 2.0 is undefined (exact operand -1e-20 < 0).
        val nlNegSqrt = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o39
            o1
            o1
            o2
            v0
            v0
            o2
            v0
            v0
            n1e-20
            r
            4 0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlNegSqrt, doubleArrayOf(2.0)))

        // atan2((-0.0) * 1.0, -1.0) >= 3.0 is false (-pi < 3.0).
        val nlNegZeroMul = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o48
            o2
            o16
            n0
            n1
            n-1
            r
            2 3.0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlNegZeroMul, doubleArrayOf(0.0)))
    }

    @Test
    fun `ampl nl variable power with possibly negative base is rejected rather than falsely refuted`() {
        // v0^v1 = 4 with v0 in [-5, 5], v1 in [1, 3] admits (-2)^2 = 4; must reject unsupported input.
        val nl = """
            g3 1 1 0
             2 1 0 0 0 0
             1 0
             0 0
             2 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            v0
            v1
            r
            4 4
            b
            0 -5 5
            0 1 3
        """.trimIndent()
        val err = kotlin.test.assertFailsWith<com.eignex.klause.formats.nl.AmplNlFormatException> {
            AmplNl.parse(nl)
        }
        assertTrue("negative" in err.message.orEmpty(), "Unexpected NL error: ${err.message}")
    }

    @Test
    fun `ampl nl witness checker uses exact conditional guards and exact objective values`() {
        // (if v0 >= 0 then 0 else 1) = 0 at v0 = -5e-8 evaluates to 1, so must reject even at tol = 1e-7.
        val nlCond = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o35
            o28
            v0
            n0
            n0
            n1
            r
            4 0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlCond, doubleArrayOf(-5e-8)))

        // Piecewise objective min(v0, 1) at v0 = 2^54 has exact value 1.0 despite floating cancellation.
        val nlObj = """
            g3 1 1 0
             1 0 1 0 0 0
             0 1
             0 0
             0 1 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 0
            o64
            2
            n1
            n1
            n0
            v0
            b
            3
        """.trimIndent()
        val objCheck = assertIs<AmplNlWitnessCheck.Accepted>(
            AmplNl.checkWitness(nlObj, doubleArrayOf(18014398509481984.0)),
        )
        assertEquals(1.0, requireNotNull(objCheck.objective), 1e-9)
    }

    @Test
    fun `ampl nl witness checker uses exact logical rows and short circuit connectives`() {
        // Logical row v0 >= 0 must reject v0 = -5e-8 even at positive absoluteTolerance.
        val nlLogical = """
            g3 1 1 0
             1 0 0 0 0 1
             0 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            L0
            o28
            v0
            n0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(nlLogical, doubleArrayOf(-5e-8)))

        // Short-circuit disjunction: (v0 == 0) or (6/v0 == 3) or (1/(v0 - 2) > 0) at v0 = 2.0 is accepted.
        val nlOr = """
            g3 1 1 0
             1 0 0 0 0 1
             0 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            L0
            o71
            3
            o24
            v0
            n0
            o24
            o3
            n6
            v0
            n3
            o29
            o3
            n1
            o1
            v0
            n2
            n0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlOr, doubleArrayOf(2.0)))

        // Short-circuit conjunction under negation: not((v0 == 0) and (1/(v0 - 2) > 0)) at v0 = 2.0 is accepted.
        val nlNotAnd = """
            g3 1 1 0
             1 0 0 0 0 1
             0 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            L0
            o34
            o21
            o24
            v0
            n0
            o29
            o3
            n1
            o1
            v0
            n2
            n0
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlNotAnd, doubleArrayOf(2.0)))

        // Int.MIN_VALUE integer exponent pow(v0, -2147483648) = 1 at v0 = 1.0 must not overflow or recurse.
        val nlMinIntExp = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            v0
            n-2147483648
            r
            4 1
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlMinIntExp, doubleArrayOf(1.0)))

        // Large integer exponent beyond Int range: pow(v0, 2147483648) = 1 at v0 = -1.0 is valid.
        val nlLargeEvenExp = """
            g3 1 1 0
             1 1 0 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            v0
            n2147483648
            r
            4 1
            b
            3
        """.trimIndent()
        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(nlLargeEvenExp, doubleArrayOf(-1.0)))
    }
}
