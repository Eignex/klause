package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort

// An element that several arguments select: the result of a function, or the element of an array at its indices.
internal class SmtSelection(val arguments: List<SmtTerm>, val result: SmtTerm, facts: SmtRootFacts) {
    val values: List<Any> = arguments.map(facts::valueOf)
    val resultValue: Any = facts.valueOf(result)
}

// The equalities that the statements about functions, arrays and datatypes share. An equality that the script settles
// has a constant truth, and any other is built once for all terms with the same values.
internal class SmtStatedEqualities(
    private val session: SmtTermSession,
    private val facts: SmtRootFacts,
    private val equality: (SmtTerm, SmtTerm) -> SmtTerm,
) {
    lateinit var arrays: SmtArrayExport
    lateinit var datatypes: SmtDatatypeExport
    private val equalities = HashMap<Pair<Any, Any>, SmtTerm>()

    private fun isNode(term: SmtTerm): Boolean = session.recordedDatatypes.nodeOrNull(term) != null

    // Gives two terms that are equal in every model one value, and answers whether that made further terms equal.
    fun merge(left: SmtTerm, right: SmtTerm): Boolean {
        if (facts.valueOf(left) == facts.valueOf(right)) return false
        if (left.sort is SmtTermSort.Array) return arrays.equate(left, right)
        if (isNode(left)) return datatypes.equate(left, right)
        stateEqual(left, right, emptyList())
        facts.equate(left, right)
        return facts.valueOf(left) == facts.valueOf(right)
    }

    fun equal(left: SmtTerm, right: SmtTerm): SmtTerm {
        if (left.sort is SmtTermSort.Array) return arrays.equal(left, right)
        if (isNode(left)) return datatypes.equal(left, right)
        val first = facts.valueOf(left)
        val second = facts.valueOf(right)
        if (first == second) return session.boolConst(true)
        if (facts.differ(first, second)) return session.boolConst(false)
        val equal = equalities[first to second] ?: equalities[second to first] ?: equality(left, right)
        equalities[first to second] = equal
        return equal
    }

    // States that two terms are equal unless one of [alternatives] holds.
    fun stateEqual(left: SmtTerm, right: SmtTerm, alternatives: List<SmtTerm>) {
        if (facts.valueOf(left) == facts.valueOf(right)) return
        val open = alternatives.filter { facts.truthOf(it) != false }
        if (open.any { facts.truthOf(it) == true }) return
        when (left.sort) {
            is SmtTermSort.Array -> arrays.stateEqual(left, right, open)

            SmtTermSort.Bool -> {
                session.assertRootClause(open + listOf(session.not(left), right))
                session.assertRootClause(open + listOf(left, session.not(right)))
            }

            is SmtTermSort.BitVector ->
                if (open.isEmpty()) session.assertRootBitVectorEqual(left, right)
                else session.assertRootBitVectorEqualUnless(open, left, right)

            else -> when {
                isNode(left) -> datatypes.stateEqual(left, right, open)
                open.isEmpty() -> session.assertPermanentLinearRelation(left, LinearOp.EQ, right)
                else -> session.assertRootClause(open + session.eq(left, right))
            }
        }
    }

    // States that two selections with equal arguments have equal results.
    fun stateCongruent(left: SmtSelection, right: SmtSelection) {
        if (left.resultValue == right.resultValue) return
        val open = left.arguments.indices.filter { left.values[it] != right.values[it] }
        if (open.any { facts.differ(left.values[it], right.values[it]) }) return
        stateEqual(left.result, right.result, open.map {
            session.not(equal(left.arguments[it], right.arguments[it]))
        })
    }
}

// The selections from one function or array, of which every two with equal arguments have equal results. Each one is
// compared at the position whose constant leaves it the fewest candidates: those with the same constant there and those
// with none.
internal class SmtCongruentSelections(
    private val arity: Int,
    private val facts: SmtRootFacts,
    private val equalities: SmtStatedEqualities,
    private val step: () -> Unit,
) {
    private val byConstant = List(arity) { HashMap<Any, MutableList<SmtSelection>>() }
    private val open = List(arity) { ArrayList<SmtSelection>() }
    private val earlier = ArrayList<SmtSelection>()

    fun add(selection: SmtSelection) {
        var candidates = listOf<List<SmtSelection>>(earlier)
        for (position in 0 until arity) {
            step()
            val value = selection.values[position]
            if (!facts.isConstant(value)) continue
            val narrowed = listOf(byConstant[position][value].orEmpty(), open[position])
            if (narrowed.sumOf { it.size } < candidates.sumOf { it.size }) candidates = narrowed
        }
        for (group in candidates) {
            for (candidate in group) {
                step()
                equalities.stateCongruent(candidate, selection)
            }
        }
        earlier += selection
        for (position in 0 until arity) {
            val value = selection.values[position]
            val group = if (facts.isConstant(value)) byConstant[position].getOrPut(value) { ArrayList() }
            else open[position]
            group += selection
        }
    }
}
