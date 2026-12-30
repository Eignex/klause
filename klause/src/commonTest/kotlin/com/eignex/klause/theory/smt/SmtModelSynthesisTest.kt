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
import kotlin.test.assertSame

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

    @Test
    fun `canonicalizing array fields inside a shared binary datatype dag preserves sharing`() {
        val tree = SmtTermSort.Datatype("Tree")
        val declaration = SmtDatatypeDeclaration(
            tree,
            listOf(
                SmtDatatypeConstructor("leaf", listOf(SmtDatatypeField("content", arraySort))),
                SmtDatatypeConstructor("node", listOf(SmtDatatypeField("l", tree), SmtDatatypeField("r", tree))),
            ),
        )
        val depth = 8
        val integer = SmtTerm(0, SmtTermSort.Int)
        // Nodes 3 and 4 are equivalent arrays; the two datatype chains build equal shared binary DAGs over them.
        val firstLeaf = 5
        val secondLeaf = firstLeaf + depth + 1
        val totalNodes = secondLeaf + depth + 1
        val nodeSorts = IntArray(totalNodes) { idx ->
            when {
                idx <= 1 -> BOOL
                idx == 2 -> INT
                idx <= 4 -> ARRAY
                else -> DATATYPE
            }
        }
        val applications = ArrayList<ConstructorAppRecord>()
        applications += ConstructorAppRecord(firstLeaf, DATATYPE, ctorIndex = 0, args = intArrayOf(4))
        for (i in 1..depth) {
            val child = firstLeaf + i - 1
            applications += ConstructorAppRecord(
                firstLeaf + i, DATATYPE, ctorIndex = 1, args = intArrayOf(child, child),
            )
        }
        applications += ConstructorAppRecord(secondLeaf, DATATYPE, ctorIndex = 0, args = intArrayOf(3))
        for (i in 1..depth) {
            val child = secondLeaf + i - 1
            applications += ConstructorAppRecord(
                secondLeaf + i, DATATYPE, ctorIndex = 1, args = intArrayOf(child, child),
            )
        }
        val model = synthesize(
            declaration = declaration,
            nodeSorts = nodeSorts,
            termNodes = intArrayOf(2, 3, 4, firstLeaf + depth, secondLeaf + depth),
            applications = applications,
            integerNode = 2,
            selects = listOf(
                SmtArraySelectEntry(integer, array = SmtTerm(1, arraySort), index = integer),
                SmtArraySelectEntry(integer, array = SmtTerm(2, arraySort), index = integer),
            ),
        )

        val firstRoot = model.datatypeValue(SmtTerm(3, tree))
        val secondRoot = model.datatypeValue(SmtTerm(4, tree))

        var node = firstRoot
        repeat(depth) {
            assertSame(node.arguments[0], node.arguments[1])
            node = node.arguments[0] as SmtTermValue.Datatype
        }
        assertEquals(firstRoot, secondRoot)
        assertEquals(firstRoot.hashCode(), secondRoot.hashCode())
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
