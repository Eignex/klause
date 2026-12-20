package com.eignex.klause.solver.objective

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.Move
import com.eignex.klause.solver.Assignment
import com.eignex.klause.util.ExactIntegerSum
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap

internal class PreparedBooleanObjectiveDelta(val evaluator: BooleanObjectiveDelta?)

// For flat Boolean folds, reverse leaf postings restrict each score to affected priced terms.
// Accumulate exact integer differences before conversion so large cancelling changes remain visible.
internal class BooleanObjectiveDelta private constructor(
    private val terms: IntArray,
    private val coefficients: LongArray,
    private val folds: Array<BoolFoldDefinition?>,
    private val offsets: IntArray,
    private val readers: IntArray,
    private val minimize: Boolean,
) {
    fun deltaBoolFlip(assignment: Assignment, variable: Int, poll: () -> Unit): Double {
        val sum = ExactIntegerSum()
        for (i in offsets[variable] until offsets[variable + 1]) {
            poll()
            val term = readers[i]
            val before = value(term, poll, assignment::boolValue)
            val after = value(term, poll) {
                assignment.boolValue(it) != (it == variable)
            }
            sum.addDelta(coefficients[term], before, after)
        }
        val delta = sum.toDouble()
        if (delta == 0.0) return 0.0
        return if (minimize) delta else -delta
    }

    fun delta(assignment: Assignment, move: Move, poll: () -> Unit): Double {
        if (move is Move.BoolFlip) return deltaBoolFlip(assignment, move.varId, poll)
        val sum = ExactIntegerSum()
        val flipped = IntHashSet()
        fun collect(part: Move) {
            poll()
            when (part) {
                is Move.BoolFlip -> if (!flipped.remove(part.varId)) flipped.add(part.varId)
                is Move.Compound -> part.parts.forEach(::collect)
                else -> Unit
            }
        }
        collect(move)
        val visited = IntHashSet()
        for (variable in flipped.toIntArray()) {
            for (i in offsets[variable] until offsets[variable + 1]) {
                poll()
                val term = readers[i]
                if (!visited.add(term)) continue
                val before = value(term, poll, assignment::boolValue)
                val after = value(term, poll) {
                    assignment.boolValue(it) != (it in flipped)
                }
                sum.addDelta(coefficients[term], before, after)
            }
        }
        val delta = sum.toDouble()
        if (delta == 0.0) return 0.0
        return if (minimize) delta else -delta
    }

    fun difference(assignment: Assignment, slots: IntArrayList, saved: LongArray, poll: () -> Unit): Double {
        val before = MutableIntLongMap()
        val affected = IntHashSet()
        for (i in 0 until slots.size) {
            poll()
            val variable = slots[i]
            if (variable >= offsets.size - 1 || assignment.boolValue(variable) == (saved[i] != 0L)) continue
            before.put(variable, saved[i])
            for (reader in offsets[variable] until offsets[variable + 1]) {
                poll()
                affected.add(readers[reader])
            }
        }
        val sum = ExactIntegerSum()
        for (term in affected.toIntArray()) {
            poll()
            val old = value(term, poll) {
                before.getOrDefault(it, if (assignment.boolValue(it)) 1L else 0L) != 0L
            }
            sum.addDelta(coefficients[term], old, value(term, poll, assignment::boolValue))
        }
        val delta = sum.toDouble()
        if (delta == 0.0) return 0.0
        return if (minimize) delta else -delta
    }

    private inline fun value(term: Int, poll: () -> Unit, boolOf: (Int) -> Boolean): Long {
        val fold = folds[term] ?: return if (boolOf(terms[term])) 1L else 0L
        for (literal in fold.literalValues) {
            poll()
            if (boolOf(Lit.variable(literal)) != Lit.isPositive(literal)) {
                if (fold.isAnd) return 0L
            } else if (!fold.isAnd) {
                return 1L
            }
        }
        return if (fold.isAnd) 1L else 0L
    }

    companion object {
        private const val MAX_TERMS = 250_000

        fun supportsTerms(terms: Int, definitions: Int): Boolean = terms <= MAX_TERMS && definitions <= MAX_TERMS

        fun preparationFromFolds(
            definitions: List<BoolFoldDefinition>,
            terms: IntArray,
            coefficients: LongArray,
            minimize: Boolean,
            numBooleans: Int,
        ): Sequence<PreparedBooleanObjectiveDelta?> =
            preparation(definitions.size, definitions::get, terms, coefficients, minimize, numBooleans)

        fun preparation(
            definitions: List<DefinitionalSweep.SweepNode>,
            terms: IntArray,
            coefficients: LongArray,
            minimize: Boolean,
            numBooleans: Int,
        ): Sequence<PreparedBooleanObjectiveDelta?> =
            preparation(definitions.size, { (definitions[it] as? DefinitionalSweep.SweepNode.BoolFold)?.definition },
                terms, coefficients, minimize, numBooleans)

        private fun preparation(
            definitionCount: Int,
            definitionAt: (Int) -> BoolFoldDefinition?,
            terms: IntArray,
            coefficients: LongArray,
            minimize: Boolean,
            numBooleans: Int,
        ): Sequence<PreparedBooleanObjectiveDelta?> = sequence {
            if (numBooleans !in 0..1_000_000 || !supportsTerms(terms.size, definitionCount)) {
                yield(PreparedBooleanObjectiveDelta(null))
                return@sequence
            }
            for (index in 0 until definitionCount) {
                val fold = definitionAt(index)
                if (fold == null || fold.out !in 0 until numBooleans) {
                    yield(PreparedBooleanObjectiveDelta(null))
                    return@sequence
                }
                if ((index + 1) % 256 == 0) yield(null)
            }
            val outputs = arrayOfNulls<BoolFoldDefinition>(numBooleans)
            yield(null)
            for (index in 0 until definitionCount) {
                val fold = checkNotNull(definitionAt(index))
                if (outputs[fold.out] != null) {
                    yield(PreparedBooleanObjectiveDelta(null))
                    return@sequence
                }
                outputs[fold.out] = fold
                if ((index + 1) % 256 == 0) yield(null)
            }
            val counts = IntArray(numBooleans)
            yield(null)
            val seen = IntArray(numBooleans)
            yield(null)
            val folds = arrayOfNulls<BoolFoldDefinition>(terms.size)
            yield(null)
            var visits = 0
            var entries = 0
            for (term in terms.indices) {
                val variable = terms[term]
                if (variable !in outputs.indices) {
                    yield(PreparedBooleanObjectiveDelta(null))
                    return@sequence
                }
                val fold = outputs[variable]
                folds[term] = fold
                if (fold == null) {
                    counts[variable]++
                    entries++
                } else {
                    for (literal in fold.literalValues) {
                        val input = Lit.variable(literal)
                        if (input !in outputs.indices || outputs[input] != null) {
                            yield(PreparedBooleanObjectiveDelta(null))
                            return@sequence
                        }
                        if (seen[input] != term + 1) {
                            seen[input] = term + 1
                            counts[input]++
                            entries++
                        }
                        if (++visits % 256 == 0) yield(null)
                    }
                }
                if (entries > 2_000_000) {
                    yield(PreparedBooleanObjectiveDelta(null))
                    return@sequence
                }
                if ((term + 1) % 256 == 0) yield(null)
            }
            val offsets = IntArray(numBooleans + 1)
            yield(null)
            for (variable in counts.indices) {
                offsets[variable + 1] = offsets[variable] + counts[variable]
                counts[variable] = 0
                seen[variable] = 0
                if ((variable + 1) % 256 == 0) yield(null)
            }
            val readers = IntArray(entries)
            yield(null)
            for (term in terms.indices) {
                val fold = folds[term]
                if (fold == null) {
                    val variable = terms[term]
                    readers[offsets[variable] + counts[variable]++] = term
                } else {
                    for (literal in fold.literalValues) {
                        val variable = Lit.variable(literal)
                        if (seen[variable] != term + 1) {
                            seen[variable] = term + 1
                            readers[offsets[variable] + counts[variable]++] = term
                        }
                        if (++visits % 256 == 0) yield(null)
                    }
                }
                if ((term + 1) % 256 == 0) yield(null)
            }
            val evaluator = BooleanObjectiveDelta(
                terms, coefficients, folds, offsets, readers, minimize,
            )
            yield(PreparedBooleanObjectiveDelta(evaluator))
        }
    }
}
