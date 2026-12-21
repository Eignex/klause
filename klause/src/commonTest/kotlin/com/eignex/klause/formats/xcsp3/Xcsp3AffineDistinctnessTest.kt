package com.eignex.klause.formats.xcsp3

import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.structural.IntegerStructure
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class Xcsp3AffineDistinctnessTest {
    private val recovery = PresolveConfig.parse("integer-structure")

    @Test
    fun `complete distance groups should recover both diagonal relations`() {
        for (expression in listOf("ne(dist(%0,%1),%2)", "ne(%2,abs(sub(%1,%0)))")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><array id="q" size="[4]">0..3</array></variables>
                    <constraints><group><intension>$expression</intension>
                    <args>q[0] q[1] 1</args><args>q[0] q[2] 2</args><args>q[0] q[3] 3</args>
                    <args>q[1] q[2] 1</args><args>q[1] q[3] 2</args><args>q[2] q[3] 1</args>
                    </group></constraints></instance>""",
            )

            val prepared = Presolver.runSource(parsed.problem, recovery).problem
            assertEquals(2, prepared.factors.count { it is AllDifferent && it.isAffine }, expression)
            assertTrue(prepared.factors.none { it is Linear }, expression)
            assertEquals(4, parsed.problem.numIntVars, expression)
            assertTrue(parsed.definitionHints.isEmpty(), expression)
        }
    }

    @Test
    fun `recovered hall sets should tighten source bounds beyond pairwise propagation`() {
        val source = """<instance><variables><var id="x">1..2</var><var id="y">0..1</var>
            <var id="z">0..2</var></variables><constraints>
            <intension>ne(dist(x,y),1)</intension><intension>ne(dist(x,z),2)</intension>
            <intension>ne(dist(y,z),1)</intension></constraints></instance>"""
        val problem = Xcsp3.parse(source).problem
        val pairwise = PropagationSession(problem)
        val collective = PropagationSession(Presolver.runSource(problem, recovery).problem)

        assertEquals(0L, pairwise.intDomain(2).min)
        assertEquals(1L, collective.intDomain(2).min)
    }

    @Test
    fun `complete affine groups should detect a collective pigeonhole`() {
        val source = """<instance><variables><var id="x">0..1</var><var id="y">-1..0</var>
            <var id="z">1..2</var></variables><constraints>
            <intension>ne(x,add(y,1))</intension><intension>ne(x,sub(z,1))</intension>
            <intension>ne(add(y,1),sub(z,1))</intension></constraints></instance>"""

        val problem = Xcsp3.parse(source).problem
        val prepared = Presolver.runSource(problem, recovery).problem

        assertFalse(PropagationSession(problem).isUnsatAtRoot)
        assertTrue(PropagationSession(prepared).isUnsatAtRoot)
    }

    @Test
    fun `affine hall deductions should restore across sibling branches`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">1..3</var><var id="y">0..2</var>
                <var id="z">0..2</var></variables><constraints>
                <intension>ne(x,add(y,1))</intension><intension>ne(x,add(z,2))</intension>
                <intension>ne(add(y,1),add(z,2))</intension></constraints></instance>""",
        )
        val session = PropagationSession(Presolver.runSource(parsed.problem, recovery).problem)
        assertEquals(0L, session.intDomain(2).min)

        session.pinIntAtMost(0, 2)
        session.pinIntAtMost(1, 1)
        assertEquals(1L, session.intDomain(2).min)
        session.popToLevel(0)
        assertEquals(0L, session.intDomain(2).min)
        session.pinIntAtMost(0, 2)
        session.pinIntAtLeast(1, 2)
        assertEquals(0L, session.intDomain(2).min)
    }

    @Test
    fun `noncontiguous affine Hall sets should prune source domains collectively`() {
        val source = """<instance><variables><var id="x">1 3</var><var id="y">0 2</var>
            <var id="z">-1..1</var></variables><constraints>
            <intension>ne(x,add(y,1))</intension><intension>ne(x,add(z,2))</intension>
            <intension>ne(add(y,1),add(z,2))</intension></constraints></instance>"""
        val problem = Xcsp3.parse(source).problem
        val pairwise = PropagationSession(problem)
        val collective = PropagationSession(Presolver.runSource(problem, recovery).problem)

        assertEquals(-1L, pairwise.intDomain(2).min)
        assertEquals(1L, pairwise.intDomain(2).max)
        assertEquals(0L, collective.intDomain(2).min)
        assertEquals(0L, collective.intDomain(2).max)
    }

    @Test
    fun `noncontiguous affine Hall deductions should restore across sibling branches`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">1 3</var><var id="y">0 2 4</var>
                <var id="z">-1..1</var></variables><constraints>
                <intension>ne(x,add(y,1))</intension><intension>ne(x,add(z,2))</intension>
                <intension>ne(add(y,1),add(z,2))</intension></constraints></instance>""",
        )
        val session = PropagationSession(Presolver.runSource(parsed.problem, recovery).problem)

        session.pinIntAtMost(1, 2)
        assertEquals(0L, session.intDomain(2).min)
        assertEquals(0L, session.intDomain(2).max)
        session.popToLevel(0)
        assertEquals(-1L, session.intDomain(2).min)
        assertEquals(1L, session.intDomain(2).max)
        session.pinIntAtLeast(1, 4)
        assertTrue(0L in session.intDomain(2))
        assertEquals(-1L, session.intDomain(2).min)
        assertEquals(1L, session.intDomain(2).max)
    }

    @Test
    fun `affine hole reasons should be entailed by their source relation`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">1 3</var><var id="y">0..2</var>
                <var id="z">-1..1</var></variables><constraints>
                <intension>ne(x,add(y,1))</intension><intension>ne(x,add(z,2))</intension>
                <intension>ne(add(y,1),add(z,2))</intension></constraints></instance>""",
        ).problem
        val prepared = Presolver.runSource(parsed, recovery).problem
        val global = prepared.factors.filterIsInstance<AllDifferent>().single { it.isAffine }
        val problem = Problem(
            numBoolVars = parsed.numBoolVars,
            numIntVars = parsed.numIntVars,
            declaredIntDomains = parsed.declaredIntDomains,
            factors = arrayOf(global),
        )

        PropagationReasonOracle.assertReasonsImply(problem, "affine source hole") { state ->
            state.excludeIntValue(1, 1)
        }
    }

    @Test
    fun `wide affine views should retain source coordinates without enumerating their span`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..1000000000000</array></variables>
                <constraints><intension>ne(x[0],add(x[1],1))</intension>
                <intension>ne(x[0],add(x[2],2))</intension>
                <intension>ne(add(x[1],1),add(x[2],2))</intension></constraints></instance>""",
        )

        assertEquals(3, parsed.problem.numIntVars)
        val prepared = Presolver.runSource(parsed.problem, recovery).problem
        assertEquals(1, prepared.factors.count { it is AllDifferent && it.isAffine })
        assertTrue(parsed.problem.factors.none { it is Element })
    }

    @Test
    fun `recovered matching reasons should be entailed by affine source operands`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..3</array></variables>
                <constraints><intension>ne(x[0],add(x[1],1))</intension>
                <intension>ne(x[0],add(x[2],2))</intension>
                <intension>ne(add(x[1],1),add(x[2],2))</intension></constraints></instance>""",
        ).problem
        val prepared = Presolver.runSource(parsed, recovery).problem
        val global = prepared.factors.filterIsInstance<AllDifferent>().single { it.isAffine }
        val problem = Problem(
            numBoolVars = parsed.numBoolVars,
            numIntVars = parsed.numIntVars,
            declaredIntDomains = parsed.declaredIntDomains,
            factors = arrayOf(global),
        )

        PropagationReasonOracle.assertReasonsImply(problem, "affine Hall") { state ->
            state.tightenIntMin(0, 1) && state.tightenIntMax(0, 2) &&
                state.tightenIntMax(1, 2)
        }
    }

    @Test
    fun `recovery should preserve every source assignment with exact offsets`() {
        for (expressions in listOf(
            listOf("ne(x,add(y,1))", "ne(x,sub(z,1))", "ne(add(y,1),sub(z,1))"),
            listOf("ne(dist(x,y),1)", "ne(dist(x,z),2)", "ne(dist(y,z),1)"),
        )) {
            val source = """<instance><variables><var id="x">-1..1</var><var id="y">-1..1</var>
                <var id="z">-1..1</var></variables><constraints>""" +
                expressions.joinToString("") { "<intension>$it</intension>" } + "</constraints></instance>"
            val parsed = Xcsp3.parse(source)
            val prepared = Presolver.runSource(parsed.problem, recovery).problem
            val actual = BruteForceSolver(prepared.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                .map { it.ints.take(3) }.toSet()
            val expected = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                .map { it.ints.toList() }.toSet()

            assertEquals(expected, actual, expressions.toString())
        }
    }

    @Test
    fun `incomplete inconsistent and guarded groups should retain pairwise semantics`() {
        for (last in listOf("ne(x,z)", "ne(x,add(z,7))", "imp(eq(x,0),ne(x,add(z,2)))")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..3</var><var id="y">0..3</var>
                    <var id="z">0..3</var></variables><constraints>
                    <intension>ne(x,add(y,1))</intension><intension>ne(y,add(z,1))</intension>
                    <intension>$last</intension></constraints></instance>""",
            )

            val prepared = Presolver.runSource(parsed.problem, recovery).problem
            assertTrue(prepared.factors.none { it is AllDifferent && it.isAffine }, last)
        }
    }

    @Test
    fun `unsupported reification attributes should be rejected before group instantiation`() {
        for (attribute in listOf("reifiedBy=\"b\"", "hreifiedFrom=\"b\"", "hreifiedTo=\"b\"", "type=\"soft\"")) {
            assertFailsWith<UnsupportedXcsp3Exception>(attribute) {
                Xcsp3.parse(
                    """<instance><variables><array id="x" size="[3]">0..1</array></variables>
                        <constraints><group><intension $attribute>ne(%0,%1)</intension>
                        <args>x[0] x[1]</args><args>x[0] x[2]</args><args>x[1] x[2]</args>
                        </group></constraints></instance>""",
                )
            }
        }
    }

    @Test
    fun `streamed group and block guards should reject unsupported source semantics`() {
        for (attribute in listOf("reifiedBy=\"b\"", "hreifiedFrom=\"b\"", "hreifiedTo=\"b\"", "type=\"soft\"")) {
            for (container in listOf("group", "block")) {
                val body = if (container == "group") {
                    """<intension>ne(%0,%1)</intension><args>x[0] x[1]</args>
                        <args>x[0] x[2]</args><args>x[1] x[2]</args>"""
                } else {
                    """<intension>ne(x[0],x[1])</intension><intension>ne(x[0],x[2])</intension>
                        <intension>ne(x[1],x[2])</intension>"""
                }
                assertFailsWith<UnsupportedXcsp3Exception>("$container $attribute") {
                    Xcsp3.parse(
                        """<instance><variables><array id="x" size="[3]">0..1</array></variables>
                            <constraints><$container $attribute>$body</$container></constraints></instance>""",
                    )
                }
            }
        }
    }

    @Test
    fun `recovery should preserve source objective coefficients`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..3</array></variables>
                <constraints><intension>ne(x[0],add(x[1],1))</intension>
                <intension>ne(x[0],add(x[2],2))</intension>
                <intension>ne(add(x[1],1),add(x[2],2))</intension></constraints>
                <objectives><minimize type="sum"><list>x[]</list></minimize></objectives></instance>""",
        )

        val context = PresolveContext(linearObjective = checkNotNull(parsed.objective).toLinearObjective())
        val prepared = Presolver.runSource(parsed.problem, recovery, context)

        assertContentEquals(longArrayOf(1, 1, 1), checkNotNull(prepared.objective).intCoefficients)
    }

    @Test
    fun `large adjacent offsets should retain exact collective distinctness`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">0..1</var>
                <var id="y">-4611686014132420609..-4611686014132420608</var>
                <var id="z">-4611686014132420608..-4611686014132420607</var></variables>
                <constraints><intension>ne(sub(x,y),mul(2147483647,2147483647))</intension>
                <intension>ne(sub(x,z),sub(mul(2147483647,2147483647),1))</intension>
                <intension>ne(sub(y,z),-1)</intension></constraints></instance>""",
        )

        val prepared = Presolver.runSource(parsed.problem, recovery).problem
        assertEquals(1, prepared.factors.count { it is AllDifferent && it.isAffine })
        assertTrue(PropagationSession(prepared).isUnsatAtRoot)
    }

    @Test
    fun `finite affine views should preserve signed word boundary assignments`() {
        val offset = "add(mul(2,mul(2147483647,2147483647)),mul(4,2147483647))"
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..1</array></variables>
                <constraints><intension>ne(sub(x[0],x[1]),$offset)</intension>
                <intension>ne(sub(x[0],x[2]),sub($offset,1))</intension>
                <intension>ne(sub(x[1],x[2]),-1)</intension></constraints></instance>""",
        )
        val prepared = Presolver.runSource(parsed.problem, recovery).problem
        val actual = BruteForceSolver(prepared.bake()).enumerate(BruteForceParams(randomSeed = 0L))
            .map { it.ints.take(3) }.toSet()
        val expected = (0L..1L).flatMap { x ->
            (0L..1L).flatMap { y -> (0L..1L).filter { z -> y - z != -1L }.map { z -> listOf(x, y, z) } }
        }.toSet()

        assertEquals(expected, actual)
    }

    @Test
    fun `shifted domains outside signed words should retain source coordinates`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..${Long.MAX_VALUE}</array></variables>
                <constraints><intension>ne(sub(x[0],x[1]),1)</intension>
                <intension>ne(sub(x[0],x[2]),2)</intension>
                <intension>ne(sub(x[1],x[2]),1)</intension></constraints></instance>""",
        )

        assertEquals(3, parsed.problem.numIntVars)
        val prepared = Presolver.runSource(parsed.problem, recovery).problem
        assertEquals(1, prepared.factors.count { it is AllDifferent && it.isAffine })
    }

    @Test
    fun `committed recovery should remove duplicate reversed rows and preserve unmatched labels`() {
        val source = """<instance><variables><array id="x" size="[3]">-1..1</array></variables>
            <constraints><intension>ne(sub(x[0],x[1]),1)</intension>
            <intension>ne(sub(x[1],x[0]),-1)</intension>
            <intension>ne(sub(x[0],x[2]),2)</intension>
            <intension>ne(sub(x[1],x[2]),1)</intension>
            <intension>ne(sub(x[1],x[2]),0)</intension></constraints></instance>"""
        val pairwise = Xcsp3.parse(source).problem
        val parsed = Presolver.runSource(pairwise, recovery).problem
        val actual = BruteForceSolver(parsed.bake()).enumerate(BruteForceParams(randomSeed = 0L))
            .map { it.ints.toList() }.toSet()
        val expected = BruteForceSolver(pairwise.bake()).enumerate(BruteForceParams(randomSeed = 0L))
            .map { it.ints.toList() }.toSet()

        assertEquals(1, parsed.factors.count { it is AllDifferent && it.isAffine })
        assertEquals(1, parsed.factors.count { it is Linear })
        assertEquals(expected, actual)
    }

    @Test
    fun `cancellation during recovery should leave complete source relations`() {
        val source = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..3</array></variables>
                <constraints><intension>ne(x[0],x[1])</intension>
                <intension>ne(x[0],x[2])</intension><intension>ne(x[1],x[2])</intension></constraints></instance>""",
        ).problem
        val matrix = checkNotNull(PresolveMatrixCodec.load(source))
        val stop = ExecutionControl { matrix.slotCount > source.numFactors }

        IntegerStructure.recover(matrix, stop)

        val restored = checkNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(source.factors.toList(), restored.factors.toList())
    }
}
