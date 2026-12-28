package com.eignex.klause.portfolio

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FinitePipelineRequest
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ArmNeedsTest {
    @Test
    fun `curated eligibility should identify the missing objective without changing explicit recipes`() {
        val facts = ProblemFacts.assumed(Kind.CSP)
        val required = setOf(ArmNeed.Objective)

        val eligibility = facts.eligibility("objective-guided", required)

        assertFalse(eligibility.admitted)
        assertEquals(listOf("missing:Objective"), eligibility.declines)
        assertEquals(required, eligibility.requirements.needs)
        assertEquals("objective-guided", BacktrackCatalog.byLabel("objective-guided").label)
    }

    @Test
    fun `small ground tables should offer support ordering`() {
        val model = intProblem(Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1)), *Array(2) { IntDomain(0, 1) }).bake()

        val facts = ProblemFacts.of(model, problemProfileOf(model, false), LpConfig.OFF)

        assertTrue(facts.offers(ArmNeed.ExtensionalSupports))
    }

    @Test
    fun `interval tables should decline automatic support ordering`() {
        val model = Problem(
            0, 2, Array(2) { IntDomain(0, 64) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), longArrayOf(0, 0), longArrayOf(64, 64))),
        ).bake()

        val facts = ProblemFacts.of(model, problemProfileOf(model, false), LpConfig.OFF)

        assertFalse(facts.offers(ArmNeed.ExtensionalSupports))
    }

    @Test
    fun `wide table scopes or domains should decline automatic support ordering`() {
        for ((arity, values) in listOf(33 to 2, 2 to 33)) {
            val model = Problem(
                0, arity, Array(arity) { IntDomain(0, (values - 1).toLong()) },
                arrayOf<Factor>(Table(IntArray(arity) { it }, LongArray(arity * values) { (it / arity).toLong() })),
            ).bake()

            val facts = ProblemFacts.of(model, problemProfileOf(model, false), LpConfig.OFF)

            assertFalse(facts.offers(ArmNeed.ExtensionalSupports))
        }
    }

    @Test
    fun `finite preparation should preserve an integer linear proof recipe`() {
        val side = 4
        val rows = (0 until side).map { row ->
            Linear(LongArray(side) { 1L }, IntArray(side) { row * side + it }, LinearOp.EQ, 2L)
        } + (0 until side).map { column ->
            Linear(LongArray(side) { 1L }, IntArray(side) { it * side + column }, LinearOp.EQ, 2L)
        }
        val source = Problem(0, side * side, Array(side * side) { IntDomain(0, 1) }, rows)
        val objective = LinearObjective(intCoefficients = LongArray(side * side) {
            val distance = it / side - it % side
            (distance * distance).toLong()
        })
        val prepared = FinitePipeline.prepare(FinitePipelineRequest(source, FiniteEngine.MIXED, objective))
        val model = prepared.executableProblem()
        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AGGRESSIVE, prepared.objective)

        val singleCore = PortfolioComposition.compose(PortfolioScenario.sequential(Kind.COP), facts)
        val multiCore = PortfolioComposition.compose(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            facts,
        )

        assertEquals(
            listOf("lp-default"),
            singleCore.map { it.label }.filter { it.startsWith("lp-") },
            "integerLinear=${facts.integerLinear}, origin=${prepared.objective?.binaryIntegerSource != null}, " +
                "arms=${singleCore.map { it.label }}, factors=${model.factors.map { it::class.simpleName }}",
        )
        assertEquals(
            listOf("lp-default", "lp-aggressive"),
            multiCore.map { it.label }.filter { it.startsWith("lp-") },
            "integerLinear=${facts.integerLinear}, origin=${prepared.objective?.binaryIntegerSource != null}, " +
                "arms=${multiCore.map { it.label }}, factors=${model.factors.map { it::class.simpleName }}",
        )
    }

    @Test
    fun `zero objective binary substitution should retain LP arms for clausal and cardinality rows`() {
        val side = 4
        val rows = (0 until side).map { row ->
            Linear(LongArray(side) { 1L }, IntArray(side) { row * side + it }, LinearOp.EQ, 2L)
        } + (0 until side).map { column ->
            Linear(LongArray(side) { 1L }, IntArray(side) { it * side + column }, LinearOp.GE, 1L)
        }
        val source = Problem(0, side * side, Array(side * side) { IntDomain(0, 1) }, rows)
        val objective = LinearObjective(constant = 0L)
        val prepared = FinitePipeline.prepare(FinitePipelineRequest(source, FiniteEngine.MIXED, objective))
        val model = prepared.executableProblem()
        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AGGRESSIVE, prepared.objective)

        val singleCore = PortfolioComposition.compose(PortfolioScenario.sequential(Kind.COP), facts)
        val multiCore = PortfolioComposition.compose(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            facts,
        )

        assertEquals(listOf("lp-default"), singleCore.map { it.label }.filter { it.startsWith("lp-") })
        assertEquals(listOf("lp-default", "lp-aggressive"), multiCore.map { it.label }.filter { it.startsWith("lp-") })
        assertTrue(facts.integerLinear)
        assertTrue(objective.binaryIntegerSource == null)
    }

    @Test
    fun `binary cost channels should retain the linear companion`() {
        val source = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2)),
            Linear(longArrayOf(2, 3, 1), intArrayOf(0, 1, 2), LinearOp.GE, 4),
            Linear(longArrayOf(1, -1), intArrayOf(1, 2), LinearOp.LE, 0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(3, 5))
        val config = PresolveConfig(overrides = PresolvePass.entries.associateWith {
            it == PresolvePass.SUBSTITUTE_BINARY_COLUMNS
        })
        val prepared = FinitePipeline.prepare(FinitePipelineRequest(source, FiniteEngine.MIXED, objective, config))
        val model = prepared.executableProblem()
        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AGGRESSIVE, prepared.objective)

        val singleCore = PortfolioComposition.compose(PortfolioScenario.sequential(Kind.COP), facts)
        val multiCore = PortfolioComposition.compose(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            facts,
        )

        assertEquals(listOf("lp-default"), singleCore.map { it.label }.filter { it.startsWith("lp-") })
        assertFalse(singleCore.any { it.label == "core-guided" })
        assertEquals(listOf("lp-default", "lp-aggressive"), multiCore.map { it.label }.filter { it.startsWith("lp-") })
        assertFalse(multiCore.any { it.label == "core-guided" })
        val noLp = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.OFF, prepared.objective)
        assertTrue(noLp.offers(ArmNeed.BooleanObjective))
    }

    @Test
    fun `linear pseudo Boolean models with LP bounding should decline core guided admission`() {
        val model = Problem(
            2, 0, emptyArray(),
            listOf(PseudoBoolean(longArrayOf(2L, 3L), intArrayOf(Lit.make(0, true), Lit.make(1, true)), PbOp.GE, 3L)),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(2L, 5L))

        val withLp = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO, objective)
        val withoutLp = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.OFF, objective)

        assertTrue(withLp.isLinearMip)
        assertFalse(withLp.offers(ArmNeed.BooleanObjective))
        assertTrue(withoutLp.offers(ArmNeed.BooleanObjective))
    }

    @Test
    fun `Boolean source costs should not change integer linear recipe admission`() {
        val model = Problem(
            2, 1, arrayOf(IntDomain(0, 1)),
            listOf(Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), 1, 2)),
        ).bake()
        val objective = LinearObjective(longArrayOf(1, 2))

        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AGGRESSIVE, objective)

        assertFalse(facts.integerLinear)
    }

    @Test
    fun `continuous majority should count real coordinates against all discrete coordinates`() {
        for (
        (counts, expected) in listOf(
            Triple(0, 1, 1) to false,
            Triple(0, 1, 2) to true,
            Triple(2, 1, 2) to false,
        )
        ) {
            val (bools, ints, reals) = counts
            val model = Problem(
                bools,
                ints,
                Array(ints) { IntDomain(0, 1) },
                emptyArray(),
                numRealVars = reals,
                realLower = DoubleArray(reals),
                realUpper = DoubleArray(reals) { 1.0 },
            ).bake()

            val majority = model.continuousMajority

            assertEquals(expected, majority)
        }
    }

    @Test
    fun `integer domain bounds should identify binary pools`() {
        for ((upper, binary) in listOf(1L to true, 5L to false)) {
            val model = linearModel(upper)

            val facts = ProblemFacts.of(model, problemProfileOf(model, optimizing = true), LpConfig.AGGRESSIVE)

            assertEquals(binary, facts.binaryIntegers)
        }
    }

    @Test
    fun `unused real declarations should preserve the integer linear model fact`() {
        val model = realProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()

        val facts = ProblemFacts.of(model, problemProfileOf(model, optimizing = true), LpConfig.AGGRESSIVE)

        assertTrue(facts.integerLinear)
    }

    @Test
    fun `integer linear recipes should recognize ordinary and exact row views`() {
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        val rows = listOf(
            Linear(longArrayOf(1, -2), intArrayOf(0, 1), LinearOp.LE, -1),
            Linear.exact(
                refs, listOf(BigFraction.ONE, BigFraction.ofLong(-2)), LinearOp.LE, BigFraction.ofLong(-1),
            ),
            Linear.exact(
                refs, listOf(BigFraction.ofLong(2).reciprocal(), BigFraction.ofLong(-1)),
                LinearOp.LE, BigFraction.ofLong(-2).reciprocal(),
            ),
        )
        for ((row, symmetry) in rows.flatMap { row -> listOf(row to false, row to true) }) {
            val factors = if (symmetry) {
                listOf(row, SymmetryHandling(listOf(intArrayOf(0, 1, 3, 2) to intArrayOf())))
            } else listOf(row)
            val model = Problem(0, 4, Array(4) { IntDomain(0, 1) }, factors).bake()
            val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO)

            val singleCore = PortfolioComposition.compose(PortfolioScenario.sequential(Kind.COP), facts)
            val multiCore = PortfolioComposition.compose(
                PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
                facts,
            )

            assertTrue(facts.integerLinear)
            assertEquals(listOf("lp-default"), singleCore.map { it.label }.filter { it.startsWith("lp-") })
            assertEquals(
                listOf("lp-default", "lp-aggressive"),
                multiCore.map { it.label }.filter { it.startsWith("lp-") },
            )
        }
    }

    @Test
    fun `symmetry alone should not admit an integer linear recipe`() {
        val model = Problem(
            0, 2, Array(2) { IntDomain(0, 1) },
            listOf(SymmetryHandling(listOf(intArrayOf(1, 0) to intArrayOf()))),
        ).bake()

        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AGGRESSIVE)

        assertFalse(facts.integerLinear)
    }

    @Test
    fun `integer linear recipes should exclude conditional real and wide rows`() {
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        val wide = BigFraction.of(parseBigInt("18446744073709551617"), BIG_ONE)
        val rows = listOf(
            Linear.exact(
                refs, listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.LE, BigFraction.ONE,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true),
            ),
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.LE, BigFraction.ONE,
            ),
            Linear.exact(refs, listOf(wide, BigFraction.ONE), LinearOp.LE, BigFraction.ONE),
        )
        for (row in rows) {
            val model = Problem(
                1, 2, Array(2) { IntDomain(0, 1) }, listOf(row),
                numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
            ).bake()

            val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO)

            assertFalse(facts.integerLinear)
        }
    }

    @Test
    fun `mixed integer linear models should seat a second LP arm only on multiple cores`() {
        val model = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ofLong(2L),
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(2L, 3L),
            realCoefficients = doubleArrayOf(1.5),
        )

        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO, objective)
        val singleCore = PortfolioComposition.compose(PortfolioScenario.sequential(Kind.COP), facts)
        val multiCore = PortfolioComposition.compose(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            facts,
        )

        assertTrue(facts.mixedIntegerLinear)
        assertTrue(facts.continuousObjective)
        assertEquals(listOf("lp-default"), singleCore.map { it.label }.filter { it.startsWith("lp-") })
        assertEquals(
            listOf("lp-default", "lp-aggressive"),
            multiCore.map { it.label }.filter { it.startsWith("lp-") },
        )
    }

    @Test
    fun `mixed integer linear models exclude pure continuous and conditional rows`() {
        val pureContinuous = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0)),
                    listOf(BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ONE,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val conditional = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reification = Linear.Reification.EQUIVALENT,
                    activatorLit = Lit.make(0, true),
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()

        val pureFacts = ProblemFacts.of(pureContinuous, problemProfileOf(pureContinuous, true), LpConfig.AUTO)
        val condFacts = ProblemFacts.of(conditional, problemProfileOf(conditional, true), LpConfig.AUTO)
        assertFalse(pureFacts.mixedIntegerLinear)
        assertFalse(condFacts.mixedIntegerLinear)
    }

    @Test
    fun `binary equality objectives should recognize ordinary and exact rows`() {
        val rows = listOf(
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.EQ, BigFraction.ONE,
            ),
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                List(2) { BigFraction.ofLong(2).reciprocal() },
                LinearOp.EQ, BigFraction.ofLong(2).reciprocal(),
            ),
        )
        for (row in rows) {
            val model = Problem(
                0, 3, Array(3) { IntDomain(0, 1) },
                listOf(row, Linear(longArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 0)),
            ).bake()
            val objective = LinearObjective(intCoefficients = longArrayOf(2, 3, 4))

            val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO, objective)

            assertTrue(facts.binaryEqualityObjective)
        }
    }

    @Test
    fun `binary equality objectives should need binary ranges and nonnegative costs`() {
        val costs = LinearObjective(intCoefficients = longArrayOf(4, 5))
        for ((upper, objective, expected) in listOf(
            Triple(1L, costs, true),
            Triple(5L, costs, false),
            Triple(1L, LinearObjective(intCoefficients = longArrayOf(-4, -5)), false),
            Triple(1L, LinearObjective(intCoefficients = longArrayOf(-4, 5)), false),
            Triple(1L, LinearObjective(), false),
            Triple(1L, null, false),
        )) {
            val model = Problem(
                0, 2, Array(2) { IntDomain(0, upper) },
                listOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1)),
            ).bake()

            val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO, objective)

            assertEquals(expected, facts.binaryEqualityObjective)
        }
    }

    @Test
    fun `other row forms should not claim a binary equality objective`() {
        val refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1))
        val wide = BigFraction.of(parseBigInt("18446744073709551617"), BIG_ONE)
        val cases = listOf<Triple<Factor?, Int, Int>>(
            Triple(null, 0, 0),
            Triple(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1), 0, 0),
            Triple(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1), 0, 0),
            Triple(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 1), 0, 0),
            Triple(Linear.exact(refs, listOf(wide, BigFraction.ONE), LinearOp.EQ, BigFraction.ONE), 0, 0),
            Triple(
                Linear.exact(
                    refs, listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.EQ, BigFraction.ONE,
                    reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true),
                ),
                1, 0,
            ),
            Triple(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.EQ, BigFraction.ONE,
                ),
                0, 1,
            ),
        )
        for ((row, bools, reals) in cases) {
            val model = Problem(
                bools, 2, Array(2) { IntDomain(0, 1) }, listOfNotNull(row),
                numRealVars = reals,
                realLower = DoubleArray(reals),
                realUpper = DoubleArray(reals) { 1.0 },
            ).bake()
            val objective = LinearObjective(intCoefficients = longArrayOf(4, 5))

            val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO, objective)

            assertFalse(facts.binaryEqualityObjective)
        }
    }

    @Test
    fun `binary equality eligibility should cover every factor`() {
        val model = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                List(2) { BigFraction.ONE }, LinearOp.EQ, BigFraction.ONE,
            ),
            Linear.exact(
                intArrayOf(Term.ofIntVar(1), Term.ofIntVar(2)),
                List(2) { BigFraction.ONE }, LinearOp.GE, BigFraction.ONE,
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2, 3, 4))

        val facts = ProblemFacts.of(model, problemProfileOf(model, true), LpConfig.AUTO, objective)

        assertFalse(facts.binaryEqualityObjective)
    }

    private fun linearModel(upper: Long = 5L) = intProblem(
        Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.GE, bound = 3),
        IntDomain(0, upper), IntDomain(0, upper),
    ).bake()
}
