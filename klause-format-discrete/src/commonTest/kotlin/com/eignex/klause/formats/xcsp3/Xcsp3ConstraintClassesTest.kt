package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class Xcsp3ConstraintClassesTest {
    @Test
    fun `implied flags retain positions across words`() {
        val factor = Clause(intArrayOf(Lit.make(0, true)))
        val factors = MutableList<Factor>(63) { factor }
        val classes = Xcsp3ConstraintClasses(factors)
        classes.within("redundantConstraints") { repeat(4) { factors.add(factor) } }
        repeat(63) { factors.add(factor) }

        assertContentEquals(BooleanArray(130) { it in 63..66 }, classes.mask(130))
    }

    private val adjacent = "<allDifferent>x[]</allDifferent>"

    private val carriers = listOf(
        """<intension class="C">le(x[0],x[1])</intension>""",
        """<block class="C"><intension>le(x[0],x[1])</intension><intension>le(x[1],x[2])</intension></block>""",
        """<group class="C"><intension>le(%0,%1)</intension><args>x[0] x[1]</args><args>x[1] x[2]</args></group>""",
        """<group><intension class="C">le(%0,%1)</intension><args>x[0] x[1]</args><args>x[1] x[2]</args></group>""",
        """<group class="C"><sum><list>%0 %1</list><condition>(le,4)</condition></sum><args>x[0] x[1]</args></group>""",
        """<slide class="C"><list>x[]</list><intension>le(%0,%1)</intension></slide>""",
        """<slide><list>x[]</list><intension class="C">le(%0,%1)</intension></slide>""",
    )

    private fun streamed(constraints: String): Problem = Xcsp3.parse(
        """<instance><variables><array id="x" size="[4]">0..3</array></variables>
            <constraints>$constraints</constraints></instance>""",
    ).problem

    private fun materialized(constraints: String): Problem {
        val builder = Compiler.Builder()
        builder.declareVar(parseXml("""<array id="x" size="[4]">0..3</array>"""))
        builder.constraint(parseXml("<block>$constraints</block>"))
        return builder.build().problem
    }

    private fun Problem.implied(index: Int): Boolean = impliedFactorMask?.get(index) == true

    private fun Problem.impliedFlags(): List<Boolean> = List(numFactors) { implied(it) }

    private fun Problem.impliedWhere(predicate: (Factor) -> Boolean): Boolean {
        val index = factors.indexOfFirst(predicate)
        assertTrue(index >= 0)
        return implied(index)
    }

    @Test
    fun `symmetry classes should mark exactly the factors their carrier emits`() {
        for (spelling in listOf("symmetryBreaking", "symmetry-breaking")) {
            for (carrier in carriers) {
                for (parse in listOf(::streamed, ::materialized)) {
                    val problem = parse(adjacent + carrier.replace("\"C\"", "\"$spelling\"") + adjacent)

                    assertTrue(problem.factors.any { it !is AllDifferent }, carrier)
                    assertEquals(problem.factors.map { it !is AllDifferent }, problem.impliedFlags(), carrier)
                    assertTrue(problem.hasSymmetryBreaking, carrier)
                }
            }
        }
    }

    @Test
    fun `redundant classes should mark their factors without claiming symmetry breaking`() {
        for (spelling in listOf("redundantConstraints", "redundant-constraints")) {
            for (carrier in carriers) {
                val problem = streamed(adjacent + carrier.replace("\"C\"", "\"$spelling\"") + adjacent)

                assertEquals(problem.factors.map { it !is AllDifferent }, problem.impliedFlags(), carrier)
                assertFalse(problem.hasSymmetryBreaking, carrier)
            }
        }
    }

    @Test
    fun `unknown classes should leave the model unclassified`() {
        for (unknown in listOf("channeling", "redundant", "redundant-constraint", "clues symmetry_breaking")) {
            for (carrier in carriers) {
                val problem = streamed(adjacent + carrier.replace("\"C\"", "\"$unknown\""))

                assertNull(problem.impliedFactorMask, carrier)
                assertFalse(problem.hasSymmetryBreaking, carrier)
            }
        }
    }

    @Test
    fun `nested classes should combine inside their scope and not leak onto siblings`() {
        for (parse in listOf(::streamed, ::materialized)) {
            val problem = parse(
                """<block class="redundant-constraints"><intension class="clues symmetry-breaking">le(x[0],x[1])
                    </intension><intension>le(x[1],x[2])</intension></block><intension>le(x[2],x[3])</intension>""",
            )

            assertEquals(listOf(true, true, false), problem.impliedFlags())
            assertTrue(problem.hasSymmetryBreaking)
        }
    }

    @Test
    fun `a shared definition should stay implied only while every reader is classified`() {
        val indicator = { factor: Factor ->
            factor is Linear && factor.isEquivalent && factor.vars.contentEquals(intArrayOf(0))
        }
        val division = { factor: Factor -> factor is DivMod }
        for ((readers, owned) in listOf(
            listOf(
                """<sum class="A"><list>eq(x[0],1) eq(x[1],1)</list><condition>(le,1)</condition></sum>""",
                """<sum class="B"><list>eq(x[0],1) x[2]</list><condition>(ge,1)</condition></sum>""",
            ) to indicator,
            listOf(
                """<intension class="A">le(div(x[0],2),x[1])</intension>""",
                """<intension class="B">ge(div(x[0],2),x[2])</intension>""",
            ) to division,
        )) {
            for ((first, second, expected) in listOf(
                Triple("symmetry-breaking", "", false),
                Triple("", "symmetry-breaking", false),
                Triple("symmetry-breaking", "redundant-constraints", true),
            )) {
                val problem = streamed(
                    readers[0].replace("\"A\"", "\"$first\"") + readers[1].replace("\"B\"", "\"$second\""),
                )

                assertEquals(expected, problem.impliedWhere(owned), "$first/$second ${readers[0]}")
            }
        }
    }
}
