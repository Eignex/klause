package com.eignex.klause.theory.smt

import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.theory.euf.ConstructorAppRecord
import com.eignex.klause.theory.euf.DatatypeModelSnapshot
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class SmtModelSynthesisTest {
    @Test
    fun `classes without a constructor should get values no other class has`() {
        val option = SmtTermSort.Datatype("Option")
        val declaration = SmtDatatypeDeclaration(
            option,
            listOf(
                SmtDatatypeConstructor("none"),
                SmtDatatypeConstructor("some", listOf(SmtDatatypeField("value", SmtTermSort.Int))),
            ),
        )

        // Node 2 is an integer of value 1, node 3 is `some` of it, and nothing is known of nodes 4 and 5.
        val model = synthesize(
            declaration = declaration,
            nodeSorts = intArrayOf(BOOL, BOOL, INT, DATATYPE, DATATYPE, DATATYPE),
            termNodes = intArrayOf(3, 4, 5),
            applications = listOf(ConstructorAppRecord(3, DATATYPE, ctorIndex = 1, args = intArrayOf(2))),
            integerNode = 2,
        )

        assertEquals(3, List(3) { model.datatypeValue(SmtTerm(it, option)) }.toSet().size)
    }

    @Test
    fun `datatype values should be equal exactly when the arrays in them have the same entries`() {
        val box = SmtTermSort.Datatype("Box")
        val declaration = SmtDatatypeDeclaration(
            box,
            listOf(SmtDatatypeConstructor("box", listOf(SmtDatatypeField("content", arraySort)))),
        )
        val integer = SmtTerm(0, SmtTermSort.Int)

        // Nodes 3 to 5 are arrays in classes of their own, and nodes 6 to 8 are the boxes of them.
        val model = synthesize(
            declaration = declaration,
            nodeSorts = intArrayOf(BOOL, BOOL, INT, ARRAY, ARRAY, ARRAY, DATATYPE, DATATYPE, DATATYPE),
            termNodes = intArrayOf(2, 3, 4, 6, 7, 8),
            applications = List(3) { ConstructorAppRecord(6 + it, DATATYPE, ctorIndex = 0, args = intArrayOf(3 + it)) },
            integerNode = 2,
            selects = List(2) { SmtArraySelectEntry(integer, array = SmtTerm(1 + it, arraySort), index = integer) },
        )

        val (first, second, unread) = List(3) { model.datatypeValue(SmtTerm(3 + it, box)) }
        assertEquals(first, second)
        assertNotEquals(first, unread)
    }

    // Every node is a class of its own, and the one integer column has the value 1.
    private fun synthesize(
        declaration: SmtDatatypeDeclaration,
        nodeSorts: IntArray,
        termNodes: IntArray,
        applications: List<ConstructorAppRecord>,
        integerNode: Int,
        selects: List<SmtArraySelectEntry> = emptyList(),
    ): SmtTermModel {
        val terms = SmtModelTerms(
            sorts = listOf(SmtTermSort.Bool, SmtTermSort.Int, arraySort, declaration.sort),
            datatypes = mapOf(DATATYPE to declaration),
            termLiterals = IntArray(termNodes.size) { -1 },
            termNodes = termNodes,
            termBits = arrayOfNulls(termNodes.size),
            nodeSources = IntArray(nodeSorts.size) { if (it == integerNode) 0 else -1 },
            nodeBits = arrayOfNulls(nodeSorts.size),
            trueNode = 0,
            falseNode = 1,
            functionApps = emptyMap(),
            arraySelects = selects,
            arrayStores = emptyList(),
            datatypeSelectors = emptyList(),
        )
        val constructors = MutableIntObjectMap<ConstructorAppRecord>()
        for (application in applications) constructors.put(application.term, application)
        val assignment = SmtModelAssignment(
            booleans = BooleanArray(0),
            integers = arrayOf(bigIntOf(1L)),
            reals = emptyArray(),
            classes = CongruenceModel(IntArray(nodeSorts.size) { it }, nodeSorts),
            constructors = DatatypeModelSnapshot(constructors, emptyList()),
            integerValue = { BigFraction.ONE },
            realValue = { null },
        )
        return SmtModelSynthesis(terms, assignment).model()
    }

    private companion object {
        const val BOOL = 0
        const val INT = 1
        const val ARRAY = 2
        const val DATATYPE = 3
        val arraySort = SmtTermSort.Array(SmtTermSort.Int, SmtTermSort.Int)
    }
}
