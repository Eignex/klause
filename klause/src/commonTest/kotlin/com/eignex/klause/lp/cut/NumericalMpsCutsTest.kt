package com.eignex.klause.lp.cut

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpNeighborhood
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.math.nextDown
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalMpsCutsTest {
    @Test
    fun `mixed rounding should preserve an accepted point on the source tolerance boundary`() {
        val source = source(realUpper = "0.6")
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val objective = assertNotNull(view.objective).toLinearObjective()
        val relaxation = CpToLpRelaxation(view.model, objective).build(PropagationSession(view.model))
        val integer = relaxation.intColOf.single()
        val real = relaxation.colRealId.indexOf(0)
        val primal = DoubleArray(relaxation.model.n).also { it[integer] = 0.5 }
        val boundary = BigFraction.of(bigIntOf(2L), bigIntOf(5L))
        val witness = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO, boundary)))

        val cut = assertNotNull(NumericalMpsCuts(NumericalMpsCutSource(source, view.columns)).select(
            relaxation, primal, ExecutionControl.Never,
        ) { _, _ -> })
        val activity = cut.columns.indices.fold(BigFraction.ZERO) { sum, index ->
            val coefficient = assertNotNull(BigFraction.ofDouble(cut.coefficients[index]))
            sum + coefficient * if (cut.columns[index] == real) boundary else BigFraction.ZERO
        }

        assertFalse(witness.exact)
        assertTrue(activity <= assertNotNull(BigFraction.ofDouble(cut.rhs)))
    }

    @Test
    fun `split real representatives should keep the missing source side open`() {
        val source = source()
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val objective = assertNotNull(view.objective).toLinearObjective()
        val relaxation = CpToLpRelaxation(view.model, objective).build(PropagationSession(view.model))
        val real = relaxation.colRealId.indices.filter { relaxation.colRealId[it] == 0 }
        val model = assertNotNull(relaxation.model.authoritativeModel())
        val separator = NumericalMpsCuts(NumericalMpsCutSource(source, view.columns))

        val bounds = assertNotNull(separator.representativeUpper(relaxation, model, ExecutionControl.Never))

        assertEquals(Double.POSITIVE_INFINITY, bounds[real.single { relaxation.colRealSign[it] > 0 }])
        assertTrue(bounds[real.single { relaxation.colRealSign[it] < 0 }] >= 0.1)
    }

    @Test
    fun `opposite source sides should cancel a free real before rounding`() {
        val mps = Mps.parse(
            "ROWS\n N COST\n L M\n L F\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 M -1\n" +
                " M1 'MARKER' 'INTEND'\n Y M -1\n Z M 1 F -1\nRHS\n RHS M -0.5\n" +
                "BOUNDS\n BV B X\n LO B Y 0\n FR B Z\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val objective = assertNotNull(view.objective).toLinearObjective()
        val relaxation = CpToLpRelaxation(view.model, objective).build(PropagationSession(view.model))
        val point = DoubleArray(relaxation.model.n).also { it[relaxation.intColOf.single()] = 0.5 }

        val cut = assertNotNull(NumericalMpsCuts(NumericalMpsCutSource(source, view.columns)).select(
            relaxation, point, ExecutionControl.Never,
        ) { _, _ -> })

        assertTrue(cut.columns.none { relaxation.colRealId[it] == 1 })
    }

    @Test
    fun `fractional integer slopes should separate a point under source tolerance`() {
        val mps = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X R 1\n Y R 1.6\n" +
                " M1 'MARKER' 'INTEND'\n W COST 1\nRHS\n RHS R 1.7\nBOUNDS\n BV B X\n BV B Y\n" +
                " LO B W 0\n UP B W 2\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val separator = NumericalMpsCuts(NumericalMpsCutSource(source, view.columns))
        val point = doubleArrayOf(0.7, 0.625, 0.0)
        val node = assertNotNull(separator.sourceNode(PropagationSession(view.model), ExecutionControl.Never))

        val cuts =
            separator.selectInSourceCoordinates(point, node.lower, node.upper, ExecutionControl.Never) { _, _ -> }

        val cut = cuts.single()
        assertTrue(cut.columns.indices.sumOf { cut.coefficients[it] * point[cut.columns[it]] } > cut.rhs)
    }

    @Test
    fun `selected cuts should strengthen the global accepted source bound`() {
        val source = source(cost = " COST 3")
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val cutSource = NumericalMpsCutSource(source, view.columns)

        val uncut = numericalMpsRootBound(cutSource, false, ProductionLpEngineFactory, ExecutionControl.Never)
        val selected = numericalMpsRootBound(cutSource, true, ProductionLpEngineFactory, ExecutionControl.Never)

        assertTrue(assertNotNull(selected) > assertNotNull(uncut))
    }

    @Test
    fun `float root should use the numerical endpoint for an isolated column`() {
        val mps = Mps.parse(
            "ROWS\n N COST\n L RX\n L RY\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 RX 1\n" +
                " M1 'MARKER' 'INTEND'\n Y RY 1\n Z COST 0\nRHS\n RHS RX 1 RY 1\n" +
                "BOUNDS\n BV B X\n LO B Y 0\n LO B Z 2\n UP B Z 4\nENDATA",
            tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        var isolatedPoint: Double? = null
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newComponentSolver(
                model: LpModel,
                parts: List<LpNeighborhood>,
                solvers: List<LpSolver>,
                isolated: IntArray,
                numericalDeductions: Boolean,
            ): ComponentLpSolverCapability {
                val delegate = ProductionLpEngineFactory.newComponentSolver(
                    model, parts, solvers, isolated, numericalDeductions,
                )
                return object : ComponentLpSolverCapability by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? = delegate.solve(warm).also { result ->
                        isolatedPoint = result?.primal?.get(isolated.single())
                    }
                }
            }
        }

        numericalMpsRootBound(NumericalMpsCutSource(source, view.columns), false, factory, ExecutionControl.Never)

        assertEquals(1.9, assertNotNull(isolatedPoint), 1e-12)
    }

    @Test
    fun `an unmapped source column should keep its declaration band at the root`() {
        val source = source(realUpper = "2", cost = " COST 3")
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val full = NumericalMpsCuts(NumericalMpsCutSource(source, view.columns))
        val partial = NumericalMpsCuts(NumericalMpsCutSource(source, view.columns.copyOf(1)))

        val mapped = assertNotNull(full.sourceNode(null, ExecutionControl.Never))
        val unmapped = assertNotNull(partial.sourceNode(null, ExecutionControl.Never))

        assertEquals(mapped.model.column(1).bounds, unmapped.model.column(1).bounds)
    }

    @Test
    fun `a rounded free column coefficient should leave its source row relaxed`() {
        val source = LinearSourceProblem(
            listOf(
                LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ofLong(2)),
                LinearSourceVariable("y", false),
            ),
            listOf(LinearSourceRow(
                listOf(LinearSourceTerm(0, SemanticRational.ONE),
                    LinearSourceTerm(1, SemanticRational.of(BIG_ONE, BIG_ONE shl 1100))),
                upper = SemanticRational.ONE,
            )),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ofLong(-1)))),
            semantics = source().semantics,
        )
        val cutSource = NumericalMpsCutSource(source, IntArray(2) { NumericalMpsCuts.UNMAPPED_TERM })

        val bound = numericalMpsRootBound(cutSource, false, ProductionLpEngineFactory, ExecutionControl.Never)

        assertTrue(assertNotNull(bound) <= -2.0)
    }

    @Test
    fun `float root prices should bound an objective with unstated upper sides`() {
        val mps = Mps.parse(
            "ROWS\n N COST\n L U\n L V\nCOLUMNS\n M0 'MARKER' 'INTORG'\n Z COST 0\n" +
                " M1 'MARKER' 'INTEND'\n X COST -1 U 1\n X V -0.5\n Y COST -1 U -0.5\n Y V 1\n" +
                "RHS\n RHS U 1 V 1\nBOUNDS\n BV B Z\n LO B X 0\n LO B Y 0\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val cutSource = NumericalMpsCutSource(source, view.columns)

        val bound = numericalMpsRootBound(cutSource, false, ProductionLpEngineFactory, ExecutionControl.Never)

        assertTrue(assertNotNull(bound) in -4.401..-4.4)
    }

    @Test
    fun `objective split should preserve accepted points on both binary faces`() {
        val source = source(cost = " COST 3")
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val node = assertNotNull(NumericalMpsCuts(NumericalMpsCutSource(source, view.columns))
            .sourceNode(null, ExecutionControl.Never))
        val low = BigFraction.of(bigIntOf(2L), bigIntOf(5L))
        val high = BigFraction.of(bigIntOf(-1L), bigIntOf(10L))
        val points = listOf(listOf(BigFraction.ZERO, low), listOf(BigFraction.ofLong(1L), high))
        for (point in points) assertNotNull(source.checkMpsWitness(point))

        val cut = assertNotNull(sourceObjectiveSplitRow(node.model, 0L, 0, 1.2.nextDown(), 0.7.nextDown()))

        for (point in points) {
            var activity = BigFraction.ZERO
            for (index in 0 until cut.terms.size) {
                activity += cut.terms.coefficientAt(index).value * point[cut.terms.columnAt(index)]
            }
            assertTrue(activity <= cut.rhs.value)
        }
    }

    @Test
    fun `a binary split should price the source objective when free sides block aggregates`() {
        val mps = Mps.parse(
            "ROWS\n N COST\n L U\n L V\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X U 1 V -1\n" +
                " M1 'MARKER' 'INTEND'\n Y COST 1 U -1\n Y V -1\n Z COST 1 U -1\n Z V -1\n" +
                "RHS\n RHS U 0.5 V -0.5\nBOUNDS\n BV B X\n FR B Y\n FR B Z\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val cutSource = NumericalMpsCutSource(source, view.columns)

        var outcomes = emptyMap<String, Long>()
        val bound = numericalMpsRootBound(cutSource, true, ProductionLpEngineFactory, ExecutionControl.Never) {
            outcomes = it.outcomes
        }

        assertTrue(assertNotNull(bound) in 0.399..0.4, "$bound from $outcomes")
    }

    @Test
    fun `a source row implied upper side should strengthen a mixed cut`() {
        val mps = Mps.parse(
            "ROWS\n N COST\n L LINK\n L CAP\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 LINK -4\n" +
                " M1 'MARKER' 'INTEND'\n Y COST -1 LINK 1\n Y CAP 1\nRHS\n RHS CAP 1.5\n" +
                "BOUNDS\n BV B X\n LO B Y 0\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val cutSource = NumericalMpsCutSource(source, view.columns)

        val uncut = numericalMpsRootBound(cutSource, false, ProductionLpEngineFactory, ExecutionControl.Never)
        val selected = numericalMpsRootBound(cutSource, true, ProductionLpEngineFactory, ExecutionControl.Never)

        assertTrue(assertNotNull(selected) > assertNotNull(uncut) + 0.2)
    }

    private fun source(realUpper: String? = null, cost: String = ""): LinearSourceProblem {
        val bound = realUpper?.let { " UP B Y $it\n" }.orEmpty()
        val mps = Mps.parse(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 R 1\n" +
                " M1 'MARKER' 'INTEND'\n Y R 1$cost\nRHS\n RHS R 0.5\n" +
                "BOUNDS\n BV B X\n LO B Y 0\n${bound}ENDATA", tolerance(),
        )
        return assertNotNull(mps.toLinearSourceProblem())
    }

    private fun tolerance() = SemanticOverrides(feasibilityTolerance = SourceTolerance(
        absolute = SemanticRational.of(BIG_ONE, bigIntOf(10L)),
    ))
}
