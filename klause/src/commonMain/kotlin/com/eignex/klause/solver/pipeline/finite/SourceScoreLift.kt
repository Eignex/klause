package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.NonIntegralReconstruction
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.forEachRead
import com.eignex.klause.presolve.writtenBool
import com.eignex.klause.presolve.writtenInt
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LiftedBox
import com.eignex.klause.solver.objective.NumberedScoreLift
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveBox
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScoreLift
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.toLongExact

// The scorer engines share over a prepared model. A caller's score reads the points of [mapping]'s source, in
// [frame] when the caller holds a compiled schema.
internal fun sourceScorer(
    objective: Objective,
    mapping: SourceMapping?,
    frame: Any?,
    numbering: NumberedBooleanScope? = null,
): ObjectiveScorer {
    val moved = mapping?.takeUnless { it.keepsColumns() }
    val lift = if (moved == null && frame == null) null else SourceScoreLift(moved, frame)
    return ObjectiveScorer(objective, numbering?.let { NumberedScoreLift(it, lift) } ?: lift)
}

private fun SourceMapping.keepsColumns(): Boolean = stages.all { stage ->
    !stage.opaqueReconstruction && stage.rebuild.steps.isEmpty() && stage.sameColumns()
}

private fun SourceMapping.sameColumns(): Boolean = source.numBoolVars == target.numBoolVars &&
    source.numIntVars == target.numIntVars && source.numRealVars == target.numRealVars

// Reads a presolve chain's rebuild steps in place of its opaque sample lift. A chain that is not wholly described by
// steps, or that writes one column twice, still lifts samples; it only answers less about support and boxes.
private class SourceScoreLift(private val mapping: SourceMapping?, private val frame: Any?) : ScoreLift {
    private val source: Problem? = mapping?.source
    private val steps: List<RebuildStep> = mapping?.rebuild?.steps.orEmpty()
    private val described = mapping == null || mapping.stages.all { stage ->
        !stage.opaqueReconstruction && stage.target.numBoolVars >= stage.source.numBoolVars &&
            stage.target.numIntVars >= stage.source.numIntVars && stage.target.numRealVars >= stage.source.numRealVars
    }

    // Step recovering each column: KEPT for a column search decides, SHARED when several steps write it.
    private val boolWriter = IntArray(mapping?.target?.numBoolVars ?: 0) { KEPT }
    private val intWriter = IntArray(mapping?.target?.numIntVars ?: 0) { KEPT }
    private val rebuiltInts = IntArrayList()

    init {
        for ((index, step) in steps.withIndex()) {
            val bool = step.writtenBool
            if (bool >= 0) boolWriter[bool] = if (boolWriter[bool] == KEPT) index else SHARED
            val int = step.writtenInt
            if (int >= 0) {
                if (intWriter[int] == KEPT && int < requireNotNull(source).numIntVars) rebuiltInts.add(int)
                intWriter[int] = if (intWriter[int] == KEPT) index else SHARED
            }
        }
    }

    override val movesColumns: Boolean get() = mapping != null

    override fun lift(sample: Sample): Sample? {
        val lifted = if (mapping == null) sample else {
            val rebuilt = try {
                mapping.reconstructFrom(mapping.target, sample)
            } catch (_: NonIntegralReconstruction) {
                return null
            }
            if (!withinDeclaration(rebuilt)) return null
            rebuilt
        }
        return if (frame == null) lifted else lifted.withCoordinateFrame(frame)
    }

    private fun withinDeclaration(sample: Sample): Boolean {
        val declared = requireNotNull(source)
        if (!described) return (0 until declared.numIntVars).all { declares(declared, sample, it) }
        for (k in 0 until rebuiltInts.size) if (!declares(declared, sample, rebuiltInts[k])) return false
        return true
    }

    private fun declares(source: Problem, sample: Sample, variable: Int): Boolean {
        val exact = sample.exactIntValue(variable)
        if (!exact.fitsLong()) return false
        val value = exact.toLongExact()
        val bounds = source.intBounds
        if (bounds.hasLower(variable) && value < bounds.lower(variable)) return false
        if (bounds.hasUpper(variable) && value > bounds.upper(variable)) return false
        return source.declaredIntDomains.declaredOrNull(variable)?.contains(value) != false
    }

    // Walks the steps from the last recovered column to the first, replacing each needed column by what it reads.
    override fun support(source: ObjectiveSupport): ObjectiveSupport? {
        if (mapping == null) return source
        val declared = mapping.source
        require(source.boolIds.all { it in 0 until declared.numBoolVars } &&
            source.intIds.all { it in 0 until declared.numIntVars } &&
            source.realIds.all { it in 0 until declared.numRealVars }) { "objective support names an unknown variable" }
        if (!described) return null
        val bools = Bits(boolWriter.size)
        val ints = Bits(intWriter.size)
        for (id in source.boolIds) bools.set(id)
        for (id in source.intIds) ints.set(id)
        for (step in steps.asReversed()) {
            val bool = step.writtenBool
            val int = step.writtenInt
            if (!(if (bool >= 0) bools.get(bool) else ints.get(int))) continue
            // A repair leaves its column alone when the clause already holds, so the value search chose still counts.
            if (step !is RebuildStep.RepairClause) {
                if (bool >= 0) bools.clear(bool) else ints.clear(int)
            }
            step.forEachRead(bool = { bools.set(it) }, int = { ints.set(it) })
        }
        return ObjectiveSupport(bools.toIntArray(), ints.toIntArray(), source.realIds)
    }

    override fun box(reduced: ObjectiveBox): LiftedBox =
        if (source == null) KeptBox(reduced) else SourceBox(source, reduced)

    private class KeptBox(reduced: ObjectiveBox) : LiftedBox, ObjectiveBox by reduced {
        override val sound: Boolean get() = true
    }

    // Ranges of the source columns over a box of the reduced model. A rebuilt column is evaluated on its first read,
    // from the steps it depends on, and is never wider than its declaration.
    private inner class SourceBox(private val source: Problem, private val reduced: ObjectiveBox) : LiftedBox {
        override var sound: Boolean = true
            private set

        private val lower by lazy(LazyThreadSafetyMode.NONE) { LongArray(steps.size) }
        private val upper by lazy(LazyThreadSafetyMode.NONE) { LongArray(steps.size) }

        // PENDING until evaluated, then KNOWN with a range, or UNKNOWN.
        private val state by lazy(LazyThreadSafetyMode.NONE) { ByteArray(steps.size) }

        override fun boolValue(variable: Int): Boolean? = if (described) readBool(variable) else null

        override fun intLowerBound(variable: Int): Long {
            if (declaredLower(variable) == null && !knows(variable)) sound = false
            return range(variable).first
        }

        override fun intUpperBound(variable: Int): Long {
            if (declaredUpper(variable) == null && !knows(variable)) sound = false
            return range(variable).last
        }

        override fun realLowerBound(variable: Int): Double =
            if (described) reduced.realLowerBound(variable) else source.realLower[variable]

        override fun realUpperBound(variable: Int): Double =
            if (described) reduced.realUpperBound(variable) else source.realUpper[variable]

        private fun knows(variable: Int): Boolean = described && derived(variable)

        private fun range(variable: Int): LongRange {
            val low = declaredLower(variable) ?: Long.MIN_VALUE
            val high = declaredUpper(variable) ?: Long.MAX_VALUE
            if (!knows(variable)) return low..high
            val least = maxOf(low, readLower(variable))
            val most = minOf(high, readUpper(variable))
            // Only a box without a solution misses the declaration, and any range is sound there.
            return if (least <= most) least..most else low..high
        }

        private fun declaredLower(variable: Int): Long? =
            source.intBounds.takeIf { it.hasLower(variable) }?.lower(variable)

        private fun declaredUpper(variable: Int): Long? =
            source.intBounds.takeIf { it.hasUpper(variable) }?.upper(variable)

        private fun derived(variable: Int): Boolean {
            val writer = intWriter[variable]
            if (writer == KEPT) return true
            if (writer == SHARED) return false
            evaluate(writer)
            return state[writer] == KNOWN
        }

        private fun readLower(variable: Int): Long =
            intWriter[variable].let { if (it == KEPT) reduced.intLowerBound(variable) else lower[it] }

        private fun readUpper(variable: Int): Long =
            intWriter[variable].let { if (it == KEPT) reduced.intUpperBound(variable) else upper[it] }

        private fun readBool(variable: Int): Boolean? {
            val writer = boolWriter[variable]
            if (writer >= 0) evaluate(writer)
            return settledBool(variable)
        }

        // Steps are in recovery order, so evaluating the pending ones by index finds every read settled. A chain can be
        // as long as the model, which rules out recursion.
        private fun evaluate(target: Int) {
            if (state[target] != PENDING) return
            val needed = IntArrayList()
            state[target] = QUEUED
            needed.add(target)
            var next = 0
            while (next < needed.size) {
                steps[needed[next++]].forEachRead(
                    bool = { queue(boolWriter[it], needed) },
                    int = { queue(intWriter[it], needed) },
                )
            }
            for (index in needed.toIntArray().sortedArray()) state[index] = if (derive(index)) KNOWN else UNKNOWN
        }

        private fun queue(writer: Int, needed: IntArrayList) {
            if (writer < 0 || state[writer] != PENDING) return
            state[writer] = QUEUED
            needed.add(writer)
        }

        private fun derive(index: Int): Boolean = when (val step = steps[index]) {
            is RebuildStep.CopyLiteral -> truth(index, literal(step.source))

            is RebuildStep.IntegerFromLiteral -> truth(index, literal(step.literal))

            is RebuildStep.ComparisonValue ->
                settled(step.intVar) && truth(
                    index, compared(step.op, readLower(step.intVar), readUpper(step.intVar), step.bound),
                )

            is RebuildStep.AffineValue -> affine(index, step)

            is RebuildStep.SatisfyClauses, is RebuildStep.RepairClause, is RebuildStep.QuotientValue,
            is RebuildStep.RealAffineValue, -> false
        }

        private fun settled(variable: Int): Boolean =
            intWriter[variable].let { it == KEPT || (it >= 0 && state[it] == KNOWN) }

        private fun literal(literal: Int): Boolean? =
            settledBool(Lit.variable(literal))?.let { Lit.evaluate(literal, it) }

        private fun settledBool(variable: Int): Boolean? {
            val writer = boolWriter[variable]
            if (writer == KEPT) return reduced.boolValue(variable)
            return if (writer >= 0 && state[writer] == KNOWN && lower[writer] == upper[writer]) {
                lower[writer] == 1L
            } else null
        }

        private fun truth(index: Int, value: Boolean?): Boolean {
            lower[index] = if (value == true) 1L else 0L
            upper[index] = if (value == false) 0L else 1L
            return true
        }

        private fun affine(index: Int, step: RebuildStep.AffineValue): Boolean {
            if (step.divisor == Long.MIN_VALUE || !step.termVars.all(::settled)) return false
            var low = step.constTerm
            var high = step.constTerm
            try {
                for (k in step.termVars.indices) {
                    val coefficient = step.termCoeffs[k]
                    val least = mulExact(coefficient, readLower(step.termVars[k]))
                    val most = mulExact(coefficient, readUpper(step.termVars[k]))
                    low = addExact(low, minOf(least, most))
                    high = addExact(high, maxOf(least, most))
                }
                if (step.divisor < 0L) {
                    val negated = mulExact(high, -1L)
                    high = mulExact(low, -1L)
                    low = negated
                }
            } catch (_: CheckedLongOverflowException) {
                return false
            }
            val divisor = if (step.divisor < 0L) -step.divisor else step.divisor
            // The quotient is exact at every point, so rounding inward keeps each value.
            lower[index] = low.floorDiv(divisor) + if (low.mod(divisor) == 0L) 0L else 1L
            upper[index] = high.floorDiv(divisor)
            return true
        }
    }

    private companion object {
        const val KEPT = -1
        const val SHARED = -2
        const val PENDING: Byte = 0
        const val QUEUED: Byte = 1
        const val KNOWN: Byte = 2
        const val UNKNOWN: Byte = 3
    }
}

private fun compared(op: LinearOp, low: Long, high: Long, bound: Long): Boolean? = when (op) {
    LinearOp.LE -> if (high <= bound) true else if (low > bound) false else null
    LinearOp.GE -> if (low >= bound) true else if (high < bound) false else null
    LinearOp.EQ -> if (low == bound && high == bound) true else if (bound !in low..high) false else null
    LinearOp.NE -> if (bound !in low..high) true else if (low == bound && high == bound) false else null
}
