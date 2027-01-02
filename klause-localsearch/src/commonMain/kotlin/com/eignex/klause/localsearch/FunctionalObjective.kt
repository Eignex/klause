package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.saturatedIntegerPower
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs

// Integer and Boolean definitions share a topological order and retain separate coordinate spaces.
@InternalKlauseApi
class FunctionalObjective(
    // Each term is a cone var evaluated through definitions, or a bare int leaf.
    private val terms: IntArray,
    termCoeffs: LongArray,
    constant: Long,
    private val minimize: Boolean,
    // The decision vars local search should seed candidate moves on to descend this objective.
    val leafVars: IntArray,
    // Bool cone vars or bare bool leaves, e.g. OPB product terms over AND/OR indicators.
    private val boolTerms: IntArray = emptyIntArray(),
    private val boolTermCoeffs: LongArray = emptyLongArray(),
    val boolLeafVars: IntArray = emptyIntArray(),
    // Topological: every definition's inputs are leaves or earlier outputs.
    definitions: List<DefinitionalSweep.SweepNode> = emptyList(),
    val booleanCostSweep: DefinitionalSweep? = null,
    private val compactFolds: List<BoolFoldDefinition> = emptyList(),
    private val booleanTerms: LinearObjective? = null,
) : IncrementalObjective {

    constructor(
        objectiveVar: Int,
        minimize: Boolean,
        leafVars: IntArray,
        definitions: List<DefinitionalSweep.SweepNode> = emptyList(),
    ) : this(intArrayOf(objectiveVar), longArrayOf(1L), 0L, minimize, leafVars, definitions = definitions)

    // A negative varId marks a literal constant.
    @InternalKlauseApi
    class Operand internal constructor(val varId: Int, val const: Long) {
        inline fun value(valOf: (Int) -> Long): Long = if (varId >= 0) valOf(varId) else const

        @InternalKlauseApi
        companion object {
            fun v(id: Int) = Operand(id, 0L)
            fun c(value: Long) = Operand(-1, value)
        }
    }

    @InternalKlauseApi
    sealed interface Node {
        val out: Int
        fun compute(valOf: (Int) -> Long): Long
    }

    @InternalKlauseApi
    class Abs(override val out: Int, val a: Operand) : Node {
        override fun compute(valOf: (Int) -> Long): Long = abs(a.value(valOf))
    }

    @InternalKlauseApi
    class Extreme(override val out: Int, val ins: Array<Operand>, val max: Boolean) : Node {
        override fun compute(valOf: (Int) -> Long): Long = extremum(valOf)

        inline fun extremum(valOf: (Int) -> Long): Long {
            var acc = ins[0].value(valOf)
            for (k in 1 until ins.size) {
                val v = ins[k].value(valOf)
                acc = if (max) maxOf(acc, v) else minOf(acc, v)
            }
            return acc
        }
    }

    @InternalKlauseApi
    class Power(override val out: Int, val base: Operand, val exponent: Int) : Node {
        override fun compute(valOf: (Int) -> Long): Long = saturatedIntegerPower(base.value(valOf), exponent)
    }

    @InternalKlauseApi
    class Times(override val out: Int, val a: Operand, val b: Operand) : Node {
        override fun compute(valOf: (Int) -> Long): Long = a.value(valOf) * b.value(valOf)
    }

    @InternalKlauseApi
    class Plus(override val out: Int, val a: Operand, val b: Operand) : Node {
        override fun compute(valOf: (Int) -> Long): Long = a.value(valOf) + b.value(valOf)
    }

    // `outCoeff·out + Σ coeffs(k)·ins(k) = c`; the compiler guarantees the quotient is integral.
    @InternalKlauseApi
    class Lin(override val out: Int, val outCoeff: Long, val coeffs: LongArray, val ins: Array<Operand>, val c: Long) :
        Node {
        override fun compute(valOf: (Int) -> Long): Long {
            var rhs = c
            for (k in ins.indices) rhs -= coeffs[k] * ins[k].value(valOf)
            return rhs / outCoeff
        }
    }

    private val coneMemo = ConeMemo(
        terms, termCoeffs, constant, boolTerms, boolTermCoeffs, definitions, compactFolds,
        booleanTerms?.boolWeightValues,
    )

    internal fun prepareBooleanDelta(numBooleans: Int): Sequence<PreparedBooleanObjectiveDelta?> = when {
        terms.isNotEmpty() -> sequenceOf(PreparedBooleanObjectiveDelta(null))
        compactFolds.isNotEmpty() && boolTerms.isEmpty() -> sequenceOf(PreparedBooleanObjectiveDelta(null))
        compactFolds.isNotEmpty() -> BooleanObjectiveDelta.preparationFromFolds(
            compactFolds, boolTerms, boolTermCoeffs, minimize, numBooleans,
        )
        else -> BooleanObjectiveDelta.preparation(
            coneMemo.sourceDefinitions, boolTerms, boolTermCoeffs, minimize, numBooleans,
        )
    }

    // Agrees with the cones wherever every cone variable holds its definition's value; null when a combined
    // coefficient leaves the Long range.
    internal val termForm: LinearObjective? =
        booleanTerms ?: termForm(terms, termCoeffs, constant, boolTerms, boolTermCoeffs)

    internal fun conesMaintained(maintains: (DefinitionalSweep.SweepNode) -> Boolean): Boolean =
        compactFolds.isEmpty() && coneMemo.sourceDefinitions.all(maintains)

    internal fun coneMaintenanceSteps(
        maintains: (DefinitionalSweep.SweepNode) -> Boolean,
    ): Sequence<Boolean?> = sequence {
        if (compactFolds.isNotEmpty()) {
            yield(false)
            return@sequence
        }
        for ((index, definition) in coneMemo.sourceDefinitions.withIndex()) {
            if (!maintains(definition)) {
                yield(false)
                return@sequence
            }
            if ((index + 1) % 256 == 0) yield(null)
        }
        yield(true)
    }

    private fun termForm(
        terms: IntArray,
        termCoeffs: LongArray,
        constant: Long,
        boolTerms: IntArray,
        boolTermCoeffs: LongArray,
    ): LinearObjective? {
        val sign = if (minimize) 1L else -1L
        return try {
            val ints = LongArray((terms.maxOrNull() ?: -1) + 1)
            for (k in terms.indices) ints[terms[k]] = addExact(ints[terms[k]], mulExact(sign, termCoeffs[k]))
            val bools = LongArray((boolTerms.maxOrNull() ?: -1) + 1)
            for (k in boolTerms.indices) {
                bools[boolTerms[k]] = addExact(bools[boolTerms[k]], mulExact(sign, boolTermCoeffs[k]))
            }
            LinearObjective(bools, ints, mulExact(sign, constant))
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    private fun objValue(intBase: (Int) -> Long, boolBase: (Int) -> Boolean): BigInt {
        val v = coneMemo.evaluate(intBase, boolBase)
        return if (minimize) v else -v
    }

    // Flat slots in topological order avoid a boxed map on the per-move path. The value array is allocated
    // per evaluate, so one instance is safe to share across concurrent local-search workers.
    private class ConeMemo(
        private val terms: IntArray,
        private val termCoeffs: LongArray,
        private val constant: Long,
        private val boolTerms: IntArray,
        private val boolTermCoeffs: LongArray,
        val sourceDefinitions: List<DefinitionalSweep.SweepNode>,
        private val compactFolds: List<BoolFoldDefinition>,
        private val weights: LongArray?,
    ) {
        private val definitionCount = sourceDefinitions.size + compactFolds.size
        private val intSlots = slots(false)
        private val boolSlots = slots(true)

        private fun slots(isBool: Boolean): DefinitionOutputSlots = if (compactFolds.isEmpty()) {
            definitionOutputSlots(sourceDefinitions) { if (it.outIsBool == isBool) it.out else null }
        } else {
            definitionOutputSlots(compactFolds) { if (isBool) it.out else null }
        }

        private inline fun forEachBooleanTerm(visit: (Int, Long) -> Unit) {
            if (weights == null) {
                for (i in boolTerms.indices) visit(boolTerms[i], boolTermCoeffs[i])
            } else {
                for (id in weights.indices) {
                    val weight = weights[id]
                    if (weight != 0L) visit(id, weight)
                }
            }
        }

        fun evaluate(intBase: (Int) -> Long, boolBase: (Int) -> Boolean): BigInt {
            val values = LongArray(definitionCount)
            val intOf: (Int) -> Long = { id ->
                val slot = intSlots[id]
                if (slot >= 0) values[slot] else intBase(id)
            }
            val boolOf: (Int) -> Boolean = { id ->
                val slot = boolSlots[id]
                if (slot >= 0) values[slot] != 0L else boolBase(id)
            }
            if (compactFolds.isEmpty()) {
                for (i in sourceDefinitions.indices) {
                    values[i] = sourceDefinitions[i].objectiveValue(intOf, boolOf, intBase)
                }
            } else {
                for (i in compactFolds.indices) values[i] = compactFolds[i].objectiveValue(boolOf)
            }
            try {
                var total = constant
                for (k in terms.indices) total = addExact(total, mulExact(termCoeffs[k], intOf(terms[k])))
                forEachBooleanTerm { id, weight -> if (boolOf(id)) total = addExact(total, weight) }
                return bigIntOf(total)
            } catch (_: CheckedLongOverflowException) {
                var total = bigIntOf(constant)
                for (k in terms.indices) total += bigIntOf(termCoeffs[k]) * bigIntOf(intOf(terms[k]))
                forEachBooleanTerm { id, weight -> if (boolOf(id)) total += bigIntOf(weight) }
                return total
            }
        }
    }

    override fun evaluate(sample: Sample): Double =
        objValue({ id -> sample.intValue(id) }, { id -> sample.boolValue(id) }).toDouble()

    override fun evaluate(assignment: Assignment): Double =
        objValue({ id -> assignment.intValue(id) }, { id -> assignment.boolValue(id) }).toDouble()

    internal fun evaluateExact(assignment: Assignment): BigInt =
        objValue({ id -> assignment.intValue(id) }, { id -> assignment.boolValue(id) })

    internal fun evaluateExact(sample: Sample): BigInt =
        objValue({ id -> sample.intValue(id) }, { id -> sample.boolValue(id) })

    override fun deltaIfApplied(assignment: Assignment, move: Move): Double {
        val moved = MutableIntLongMap()
        val flipped = IntHashSet()
        move.forEachPart { part ->
            when (part) {
                is Move.IntSet -> moved.put(part.varId, part.newValue)
                is Move.BoolFlip -> if (!flipped.remove(part.varId)) flipped.add(part.varId)
                is Move.RealSet -> Unit
                is Move.Compound -> error("Compound parts must be primitive")
            }
        }
        if (moved.isEmpty() && flipped.isEmpty()) return 0.0
        val cur = objValue({ id -> assignment.intValue(id) }, { id -> assignment.boolValue(id) })
        val nxt = objValue(
            { id -> moved.getOrDefault(id, assignment.intValue(id)) },
            { id -> if (id in flipped) !assignment.boolValue(id) else assignment.boolValue(id) },
        )
        return (nxt - cur).toDouble()
    }
}
