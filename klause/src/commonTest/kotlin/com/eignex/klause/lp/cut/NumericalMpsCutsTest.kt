package com.eignex.klause.lp.cut

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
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

        val cuts = separator.selectInSourceCoordinates(point, node.lower, node.upper, ExecutionControl.Never) { _, _ -> }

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

    @Test
    fun `a tolerated flow cover should separate two fractionally open arcs`() {
        val (_, cover) = sourceFlowCover()
        val point = doubleArrayOf(0.6, 0.6, 4.9, 4.9)

        assertTrue(cover.coefficients().sumOf { (j, a) -> a.approximation * point[j] } > cover.rhs.approximation)
    }

    @Test
    fun `a tolerated flow cover should preserve accepted flow on a closed arc`() {
        val (source, cover) = sourceFlowCover()
        val point = listOf(BigFraction.ZERO, BigFraction.ONE, BigFraction.of(bigIntOf(3L), bigIntOf(4L)),
            BigFraction.of(bigIntOf(31L), bigIntOf(4L)))
        assertNotNull(source.checkMpsWitness(point))

        val flow = cover.coefficients().fold(BigFraction.ZERO) { sum, (j, a) -> sum + a.value * point[j] }

        assertTrue(flow <= cover.rhs.value)
    }

    @Test
    fun `a demand prefix should separate a fractionally activated production plan`() {
        val (_, cuts) = productionDemandCovers()
        val point = doubleArrayOf(0.3, 0.3, 3.0, 3.0, 0.0)

        assertTrue(cuts.any { row -> row.coefficients().sumOf { (j, a) -> a.approximation * point[j] } > row.rhs.approximation })
    }

    @Test
    fun `a demand prefix should retain accepted production within activation tolerance`() {
        val (source, cuts) = productionDemandCovers()
        val point = listOf(16L, 0L, 95L, 1L, 47L).map { BigFraction.of(bigIntOf(it), bigIntOf(16L)) }
        assertNotNull(source.checkMpsWitness(point))

        val accepted = cuts.all { row ->
            row.coefficients().fold(BigFraction.ZERO) { sum, (j, a) -> sum + a.value * point[j] } <= row.rhs.value
        }

        assertTrue(accepted)
    }

    private fun productionDemandCovers(): Pair<LinearSourceProblem, List<LpScopedRow>> {
        val mps = Mps.parse(
            "ROWS\n N COST\n L U\n L V\n E D1\n E D2\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X1 COST 1 U -10\n" +
                " X2 COST 1 V -10\n M1 'MARKER' 'INTEND'\n F1 U 1 D1 1\n F2 V 1 D2 1\n S D1 -1 D2 1\n" +
                "RHS\n RHS D1 3 D2 3\nBOUNDS\n BV B X1\n BV B X2\n LO B F1 0\n LO B F2 0\n LO B S 0\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val separator = NumericalMpsCuts(NumericalMpsCutSource(source, view.columns))
        val node = assertNotNull(separator.sourceNode(null, ExecutionControl.Never))
        val point = doubleArrayOf(0.3, 0.3, 3.0, 3.0, 0.0)
        return source to separator.selectSourceDemandCovers(point, node.lower, node.upper, 6L, ExecutionControl.Never)
    }

    private fun sourceFlowCover(): Pair<LinearSourceProblem, LpScopedRow> {
        val mps = Mps.parse(
            "ROWS\n N COST\n L U\n L V\n L CAP\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X1 COST 1 U -7\n" +
                " X2 COST 1 V -7\n M1 'MARKER' 'INTEND'\n F1 U 1 CAP 1\n F2 V 1 CAP 1\n" +
                "RHS\n RHS CAP 10\nBOUNDS\n BV B X1\n BV B X2\n LO B F1 0\n LO B F2 0\nENDATA", tolerance(),
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val separator = NumericalMpsCuts(NumericalMpsCutSource(source, view.columns))
        val node = assertNotNull(separator.sourceNode(null, ExecutionControl.Never))
        val point = doubleArrayOf(0.6, 0.6, 4.9, 4.9)
        val cover = separator.selectSourceFlowCovers(point, node.lower, node.upper, 3L, ExecutionControl.Never).single()
        return source to cover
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
