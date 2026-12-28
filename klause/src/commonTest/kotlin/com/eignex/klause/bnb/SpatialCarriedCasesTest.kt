package com.eignex.klause.bnb

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertTranscendentalOptimization
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.sin
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SpatialCarriedCasesTest {
    @Test
    fun `flatzinc transcendental minimization converges to an irrational optimum`() {
        // Minimize cos(x) + 0.1*exp(x) on [0, 3].
        // Under FlatZinc's zero optimality gap and positive feasibility tolerance, the irrational optimum
        // converges to a tight incumbent near x ~ 2.13 where -sin(x) + 0.1*exp(x) = 0.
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
        val searchOpt = executeFzn(fznSearch, ExecutionOperation.OPTIMIZE).optimization().result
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
    }

    @Test
    fun `flatzinc transcendental minimization reaches an optimum at a domain endpoint`() {
        // Minimize exp(x) - cos(x) on [0, 3] -> unique min 0.0 at x = 0.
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
        val exactMinResult = executeFzn(fznExactMin, ExecutionOperation.OPTIMIZE).optimization().result
        val exactMinVal = when (exactMinResult) {
            is OpenTheoryOptimum.Optimal -> exactMinResult.value.toDouble()
            is OpenTheoryOptimum.Bounded -> requireNotNull(exactMinResult.value).toDouble()
            else -> error("unexpected exactMin result: $exactMinResult")
        }
        assertEquals(0.0, exactMinVal, 1e-4)
    }

    @Test
    fun `flatzinc transcendental relations solve golden spiral polar coordinates`() {
        // r = exp(0.2 * theta), x = r * cos(theta), y = r * sin(theta).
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
        val resSpiral = assertPolynomial(executeFzn(fznSpiral, ExecutionOperation.SATISFY))
        val satSpiral = assertIs<OpenTheoryResult.Sat>(resSpiral)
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
        val res = assertPolynomial(executeFzn(fzn, ExecutionOperation.SATISFY))
        val sat = assertIs<OpenTheoryResult.Sat>(res)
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
        val (_, objVal) = executeLp(lp, ExecutionOperation.OPTIMIZE).optimization().closedGap()
        // On x + y = 5, x in [2, 3]: min of x^(5-x) is at x=2 -> 2^3 = 8 (vs x=3 -> 3^2 = 9).
        assertEquals(8.0, objVal, 2e-2)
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
        val opt = executeMps(mps, ExecutionOperation.OPTIMIZE, nodeLimit = 5_000L).optimal()
        // B=0 -> x >= -1, min(logistic(x) - 0.1*x) over [-1, 4] is at x = -1: ~0.3689.
        // B=1 -> x >= 1, min(0.2 + logistic(x) - 0.1*x) over [1, 4] is at x = 4: ~0.7820.
        val expected = 1.0 / (1.0 + exp(1.0)) + 0.1
        assertEquals(expected, opt.value.toDouble(), 2e-3)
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
        val opt = executeLp(lp, ExecutionOperation.OPTIMIZE).optimal()
        assertEquals(2.0, opt.value.toDouble(), 1e-3)
    }

    @Test
    fun `nonconvex bilinear objective mps solves within 10000 numerical nodes`() {
        // Minimize -x*y s.t. x + y <= 3, x,y in [0, 3] -> min -2.25 at x=y=1.5.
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
        val optQuad = executeMps(mpsQuad, ExecutionOperation.OPTIMIZE, nodeLimit = 10_000L).optimal()
        assertEquals(-2.25, optQuad.value.toDouble(), 1e-2)
    }

    @Test
    fun `quadratic objective with nonconvex quadratic constraints mps solves within 10000 numerical nodes`() {
        // Minimize x - 2*y + 0.5*x^2 subject to x*y >= 1, x^2 + y^2 <= 5, x in [0, 3], y in [0, 3].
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
        val optComb = executeMps(mpsCombined, ExecutionOperation.OPTIMIZE, nodeLimit = 10_000L).optimal()
        // At y = 2.18, x = 1/y ~ 0.4587, x^2 + y^2 = 4.96 <= 5 -> obj = 0.4587 - 4.36 + 0.105 ~ -3.796;
        // Exact min on x*y = 1, x^2 + y^2 = 5 -> (x, y) = ((sqrt(7)-sqrt(3))/2, (sqrt(7)+sqrt(3))/2):
        // obj = 0.45685 - 2*2.18890 + 0.5*0.45685^2 ~ -3.8166.
        val xStar = (sqrt(7.0) - sqrt(3.0)) / 2.0
        val yStar = (sqrt(7.0) + sqrt(3.0)) / 2.0
        val expected = xStar - 2.0 * yStar + 0.5 * xStar * xStar
        assertEquals(expected, optComb.value.toDouble(), 2e-2)
    }

    @Test
    fun `flatzinc tolerance relaxed real function accepts point within feasibility slack`() {
        val fzn = """
            var 0.0..0.0: x;
            var 1.00000001..1.00000001: y;
            constraint float_exp(x, y);
            solve satisfy;
        """.trimIndent()
        val res = assertPolynomial(executeFzn(fzn, ExecutionOperation.SATISFY))
        assertIs<OpenTheoryResult.Sat>(res)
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
        val res = assertPolynomial(executeFzn(fzn, ExecutionOperation.SATISFY))
        assertIs<OpenTheoryResult.Sat>(res)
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
        val problem = intProblem(ne, IntDomain(0, 1))
        val built = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(problem, null, false, Assumptions(), null, null, null),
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
    fun `flatzinc sin at large binary64 argument rejects zero witness`() {
        val fzn = """
            var 4503599627370496.0..4503599627370496.0: x;
            var 0.0..0.0: y;
            constraint float_sin(x, y);
            solve satisfy;
        """.trimIndent()
        val res = assertPolynomial(executeFzn(fzn, ExecutionOperation.SATISFY))
        assertIs<OpenTheoryResult.Unsat>(res)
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
        val numExec = executeLp(lp, ExecutionOperation.OPTIMIZE).optimization()
        val numVal = when (val r = numExec.result) {
            is OpenTheoryOptimum.Optimal -> r.value.toDouble()
            is OpenTheoryOptimum.Bounded -> requireNotNull(r.value).toDouble()
            else -> error("Expected feasible LP optimum, got $r")
        }
        assertEquals(0.0, numVal, 1e-6)

        val exactOverrides = com.eignex.klause.ir.SemanticOverrides(
            feasibilityTolerance = com.eignex.klause.ir.SourceTolerance(),
        )
        val exactInv = prepareSource(
            SourceAttachment(Lp.parse(lp, overrides = exactOverrides), ProblemSettings()), ExecutionOperation.OPTIMIZE,
        )
        val exactRes = assertTranscendentalOptimization(
            SourceSetup.execute(SourceExecutionRequest(exactInv)),
        )
        val exactOpt = assertIs<OpenTheoryOptimum.Optimal>(exactRes.result)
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
        val problem = intProblem(row, IntDomain(1, 1), IntDomain(1, 1))
        val built = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(problem, null, false, Assumptions(), null, null, null),
        )
        val boxes = Array(built.build.graph.numColumns) { built.build.graph.columns[it].numericalBox() }
        val prop = SpatialPropagator.propagateNumerical(built.build.graph, boxes)
        assertIs<SpatialPropagationResult.Tightened>(prop)
    }
}
