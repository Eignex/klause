package com.eignex.klause.theory.smt

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.LiteralGates
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.toIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

internal class SmtDistinct(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder?,
    private val termAffine: List<AffineForm?>,
) {
    private val trueLit get() = session.trueLiteral
    private val recordedDatatypes get() = session.recordedDatatypes
    private val bvIntChannels = HashMap<IntArrayKey, BvIntChannel>()

    fun clear() = bvIntChannels.clear()

    fun assertRootDistinct(args: List<SmtTerm>) {
        if (args.size <= 1 || session.isRootUnsat()) return
        val sort = args[0].sort
        for (arg in args) require(arg.sort == sort) { "distinct sorts differ: $sort vs ${arg.sort}" }
        if (neverDistinct(args)) {
            session.refuteRoot()
            return
        }
        if (recorder != null && recordedDatatypes.nodeOrNull(args[0]) != null) return assertRecordedDistinct(args)
        if (statesNumbers(args)) {
            checkNotNull(recorder)
            val columns = plainColumns(args)
            if (columns != null) {
                if (columns.distinct().size < columns.size) session.refuteRoot() else recorder.distinct(columns)
                return
            }
            val operands = affineDistinctOperandsOrNull(args)
            if (operands == null) session.refuteRoot() else recorder.distinctAffine(operands)
            return
        }
        if (args.size == 2) return assertRootDifferent(args[0], args[1])
        val isAbstract = sort is SmtTermSort.Uninterpreted || sort is SmtTermSort.Datatype || sort is SmtTermSort.Array
        if (isAbstract && recorder == null) return session.markDistinctConstants(args)
        if (sort is SmtTermSort.BitVector) {
            assertRootBitVectorDistinct(args, sort.width)
            return
        }
        forEachPair(args.size) { i, j ->
            if (session.isRootUnsat()) return
            assertRootDifferent(args[i], args[j])
        }
    }

    fun distinct(args: List<SmtTerm>): SmtTerm {
        if (args.size <= 1) return session.boolConst(true)
        val sort = args[0].sort
        for (arg in args) require(arg.sort == sort) { "distinct sorts differ: $sort vs ${arg.sort}" }
        if (neverDistinct(args)) return session.boolConst(false)
        if (args.size == 2) return session.not(session.eq(args[0], args[1]))
        val rec = recorder
        if (rec != null && recordedDatatypes.nodeOrNull(args[0]) == null && statesNumbers(args)) {
            val operands = affineDistinctOperandsOrNull(args) ?: return session.boolConst(false)
            return session.boolTerm(rec.reifiedAffineDistinct(operands))
        }
        return if (sort is SmtTermSort.BitVector) bitVectorDistinct(args, sort.width) else pairwiseDistinct(args)
    }

    // Whether one constraint can state that [args] differ. Under a tolerance reals differ by a margin that only the
    // rows of each pair hold.
    private fun statesNumbers(args: List<SmtTerm>): Boolean = recorder != null &&
        !(args[0].sort == SmtTermSort.Real && session.relaxesReals) && args.all { termAffine[it.id] != null }

    private fun pairwiseDistinct(args: List<SmtTerm>): SmtTerm {
        val pairs = ArrayList<SmtTerm>()
        forEachPair(args.size) { i, j ->
            val neq = session.not(session.eq(args[i], args[j]))
            val lit = session.boolLiteralOf(neq)
            if (lit == (trueLit xor 1)) return session.boolConst(false)
            if (lit != trueLit) pairs.add(neq)
        }
        return session.and(pairs)
    }

    // Whether some terms of [args], which have one sort, are the same or there are more than the sort has values.
    private fun neverDistinct(args: List<SmtTerm>): Boolean {
        val sort = args[0].sort
        if (sort == SmtTermSort.Bool && args.size > 2) return true
        if (sort is SmtTermSort.BitVector && sort.width < Int.SIZE_BITS - 1 && args.size > (1 shl sort.width)) {
            return true
        }
        val seen = IntHashSet(args.size)
        return args.any { !seen.add(it.id) }
    }

    private inline fun forEachPair(count: Int, action: (Int, Int) -> Unit) {
        for (i in 0 until count) {
            for (j in i + 1 until count) {
                session.chargeStep()
                action(i, j)
            }
        }
    }

    private fun assertRootDifferent(lhs: SmtTerm, rhs: SmtTerm) {
        if (lhs.sort == SmtTermSort.Bool) {
            session.assertRootClause(listOf(lhs, rhs))
            session.assertRootClause(listOf(session.not(lhs), session.not(rhs)))
            return
        }
        if (recorder != null && session.haveLinearForms(lhs, rhs)) {
            session.assertPermanentLinearRelation(lhs, LinearOp.NE, rhs)
            return
        }
        val different = session.resolveRootLiteral(session.boolLiteralOf(session.eq(lhs, rhs)) xor 1)
        if (different == (trueLit xor 1)) {
            session.refuteRoot()
        } else if (different != trueLit) {
            session.addPermanentClause(intArrayOf(different))
        }
    }

    // Returns exact affine distinct operands for [args], or null when two operands already share an affine form.
    private fun affineDistinctOperandsOrNull(args: List<SmtTerm>): List<AllDifferent.Operand>? {
        val seen = HashSet<Any>(args.size * 2)
        val operands = ArrayList<AllDifferent.Operand>(args.size)
        for (arg in args) {
            session.chargeStep()
            val affine = requireNotNull(termAffine[arg.id])
            if (!seen.add(affine.terms to affine.constant)) return null
            operands.add(AllDifferent.Operand(affine.columns(), affine.coefficients(), affine.constant))
        }
        return operands
    }

    private fun assertRecordedDistinct(args: List<SmtTerm>) {
        val nodes = args.map(recordedDatatypes::nodeOf)
        if (args.size > 2 && nodes.none { it.isComplete }) {
            val numbers = args.map { session.datatypeNumber(recordedDatatypes.nodeOf(it)) }
            requireNotNull(recorder).distinct(checkNotNull(plainColumns(numbers)))
            recordedDatatypes.distinct.add(nodes)
            return
        }
        for (i in nodes.indices) {
            for (j in i + 1 until nodes.size) {
                session.chargeStep()
                if (session.isRootUnsat()) return
                if (nodes[i].comparesByFields && nodes[j].comparesByFields) {
                    session.assertRootClause(listOf(session.not(session.eq(args[i], args[j]))))
                } else if (nodes[i].constructor < 0 || nodes[j].constructor < 0 ||
                    nodes[i].constructor == nodes[j].constructor
                ) {
                    session.assertPermanentLinearRelation(
                        session.datatypeNumber(nodes[i]), LinearOp.NE, session.datatypeNumber(nodes[j]),
                    )
                    recordedDatatypes.distinct.add(listOf(nodes[i], nodes[j]))
                }
            }
        }
    }

    // The integer column that each of [terms] is, or null when one of them is anything else.
    private fun plainColumns(terms: List<SmtTerm>): IntArray? {
        val columns = IntArray(terms.size)
        for ((index, term) in terms.withIndex()) {
            val affine = termAffine[term.id] ?: return null
            val (key, coefficient) = affine.terms.entries.singleOrNull() ?: return null
            if (affine.isReal || coefficient != BigFraction.ONE || affine.constant != BigFraction.ZERO) return null
            columns[index] = Term.ofIntVar(key.varId)
        }
        return columns
    }

    // Resolves each bit-vector word at root and returns null when any two words already match identically.
    private fun resolveDistinctWordsOrNull(args: List<SmtTerm>): Array<IntArray>? {
        val seen = HashSet<IntArrayKey>(args.size * 2)
        return Array(args.size) { idx ->
            session.chargeStep()
            val raw = session.bvLiterals(args[idx])
            val resolved = IntArray(raw.size) { session.resolveRootLiteral(raw[it]) }
            if (!seen.add(IntArrayKey(resolved))) return null
            resolved
        }
    }

    private fun assertRootBitVectorDistinct(args: List<SmtTerm>, width: Int) {
        val resolved = resolveDistinctWordsOrNull(args) ?: run {
            session.refuteRoot()
            return
        }
        val rec = recorder
        if (rec != null && fitsAllDifferent(args.size, width)) {
            val columns = IntArray(args.size) { Term.ofIntVar(bvIntChannel(resolved[it], width).column) }
            rec.distinct(columns)
            return
        }
        if (args.size >= SmtTuning.BV_DISTINCT_SORT_MIN_ARITY) {
            val sorted = BitVectorCircuit(bvSortGates()).sort(resolved.map { it.asList() })
            for (i in 0 until sorted.lastIndex) {
                if (session.isRootUnsat()) return
                assertRootBitsDiffer(sorted[i], sorted[i + 1])
            }
            return
        }
        val hasTheory = rec != null && session.hasRecordedTheory
        forEachPair(args.size) { i, j ->
            if (session.isRootUnsat()) return
            if (session.bothHaveCcNodes(args[i], args[j]) || hasTheory) {
                assertRootDifferent(args[i], args[j])
            } else {
                assertRootBitsDiffer(resolved[i], resolved[j])
            }
        }
    }

    // Whether words of this width can go to an AllDifferent over one integer column each.
    private fun fitsAllDifferent(count: Int, width: Int): Boolean =
        width <= SmtTuning.BV_DISTINCT_ALLDIFF_MAX_WIDTH && count >= SmtTuning.BV_DISTINCT_ALLDIFF_MIN_ARITY

    private fun bitVectorDistinct(args: List<SmtTerm>, width: Int): SmtTerm {
        val resolved = resolveDistinctWordsOrNull(args) ?: return session.boolConst(false)
        val rec = recorder
        if (rec != null && fitsAllDifferent(args.size, width)) {
            var domainMin = Long.MAX_VALUE
            var domainMax = Long.MIN_VALUE
            val columns = IntArray(args.size) { idx ->
                val channel = bvIntChannel(resolved[idx], width)
                if (channel.min < domainMin) domainMin = channel.min
                if (channel.max > domainMax) domainMax = channel.max
                Term.ofIntVar(channel.column)
            }
            val domainSize = (domainMax - domainMin + 1L).toInt()
            return session.boolTerm(rec.reifiedDistinct(columns, domainMin, domainSize))
        }
        if (args.size >= SmtTuning.BV_DISTINCT_SORT_MIN_ARITY) {
            val lit = BitVectorCircuit(bvSortGates()).distinct(resolved.map { it.asList() })
            return session.boolTermOf(lit)
        }
        return pairwiseDistinct(args)
    }

    // Channels a small-width bit-vector word into a bounded integer column `[minVal, maxVal]` for AllDifferent.
    private fun bvIntChannel(resolvedBits: IntArray, width: Int): BvIntChannel {
        val key = IntArrayKey(resolvedBits)
        bvIntChannels[key]?.let { return it }
        val falseLit = trueLit xor 1
        var minVal = 0L
        var maxVal = 0L
        var constRhs = 0L
        val coeffs = LinkedHashMap<Int, Long>(width)
        for (i in 0 until width) {
            val bit = resolvedBits[i]
            val weight = 1L shl i
            when (bit) {
                trueLit -> {
                    minVal += weight
                    maxVal += weight
                    constRhs += weight
                }
                falseLit -> Unit
                else -> {
                    maxVal += weight
                    val col = session.indicatorColumn(Lit.variable(bit))
                    if (Lit.isPositive(bit)) {
                        coeffs[col] = (coeffs[col] ?: 0L) - weight
                    } else {
                        constRhs += weight
                        coeffs[col] = (coeffs[col] ?: 0L) + weight
                    }
                }
            }
        }
        val column = session.addIntColumn(bigIntOf(minVal), bigIntOf(maxVal))
        val nonZero = coeffs.entries.filter { it.value != 0L }
        if (nonZero.isNotEmpty()) {
            val rec = requireNotNull(recorder)
            val rowCols = IntArray(nonZero.size + 1)
            val rowCoeffs = ArrayList<BigFraction>(nonZero.size + 1)
            rowCols[0] = Term.ofIntVar(column)
            rowCoeffs.add(BigFraction.ONE)
            var idx = 1
            for ((c, coeff) in nonZero) {
                rowCols[idx++] = Term.ofIntVar(c)
                rowCoeffs.add(BigFraction.ofLong(coeff))
            }
            rec.row(Lit.NONE, rowCols, rowCoeffs, LinearOp.EQ, BigFraction.ofLong(constRhs))
        }
        return BvIntChannel(column, minVal, maxVal).also { bvIntChannels[key] = it }
    }

    // Emits a single disjunction clause `∨_k (left[k] xor right[k])` asserting root-level word inequality.
    private fun assertRootBitsDiffer(left: List<Int>, right: List<Int>) {
        val diffLits = IntArrayList(left.size)
        for (i in left.indices) {
            session.chargeStep()
            val a = session.resolveRootLiteral(left[i])
            val b = session.resolveRootLiteral(right[i])
            if (a == b) continue
            if (a == (b xor 1)) return
            val equal = equalityWithConstant(trueLit, a, b)
            val diff = if (equal == Lit.NONE) session.gateClauses.xor(a, b) else equal xor 1
            diffLits.add(diff)
        }
        if (diffLits.size == 0) {
            session.refuteRoot()
        } else {
            session.addPermanentClause(diffLits.toIntArray())
        }
    }

    private fun assertRootBitsDiffer(left: IntArray, right: IntArray) =
        assertRootBitsDiffer(left.asList(), right.asList())

    private fun bvSortGates(): LiteralGates = object : LiteralGates(
        session.gateClauses,
        SmtTuning.BV_DISTINCT_SORT_GATE_CACHE_LIMIT,
    ) {
        override val one: Int get() = trueLit
        override val refuted: Boolean get() = session.isRootUnsat()

        override fun step() {
            session.chargeStep()
        }

        override fun resolve(literal: Int): Int = session.resolveRootLiteral(literal)
    }

    private class BvIntChannel(val column: Int, val min: Long, val max: Long)

    private class IntArrayKey(val values: IntArray) {
        private val hash = values.contentHashCode()
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = other is IntArrayKey && values.contentEquals(other.values)
    }
}
