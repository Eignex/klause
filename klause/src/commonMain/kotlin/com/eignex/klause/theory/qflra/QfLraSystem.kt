package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.ExactRowForm
import com.eignex.klause.lp.ExactRowTermPool
import com.eignex.klause.lp.asFraction
import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.ExactLpWitness
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.lp.exactColumnLower
import com.eignex.klause.lp.exactColumnUpper
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.lp.exactForm
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal class QfLraSystem(private val model: Problem) {
    fun build(booleanValue: (Int) -> Boolean?): QfLraRelaxation {
        val rows = ArrayList<ExactRationalInequality>()
        val exactRows = ArrayList<ExactLpSourceRow>()
        for (integer in 0 until model.numIntVars) {
            val column = model.numRealVars + integer
            model.intBounds.lowerAsBigInteger(integer)?.let { rows += exactColumnLower(column, it.asFraction()) }
            model.intBounds.upperAsBigInteger(integer)?.let { rows += exactColumnUpper(column, it.asFraction()) }
        }
        for (real in 0 until model.numRealVars) {
            model.realLower[real].takeIf(Double::isFinite)?.let { rows += exactColumnLower(real, it.asFraction()) }
            model.realUpper[real].takeIf(Double::isFinite)?.let { rows += exactColumnUpper(real, it.asFraction()) }
        }
        for (factor in model.factors) {
            // A private choice is not a premise expressible by a source Boolean clause.
            if (factor.linearForm is LinearForm.Disjunction) continue
            for (row in factor.linearRows) {
                val variables = row.booleanVariables()
                if (variables.any { booleanValue(it) == null }) continue
                val truth = row.activator == LinearRow.ALWAYS || booleanValue(row.activator) == true
                val comparison = row.exactComparison(model.numRealVars, truth) { booleanValue(it) == true }
                if (comparison.op == LinearOp.NE) continue
                val start = rows.size
                comparison.rowsInto(rows)
                val validity = variables.map { Lit.make(it, positive = booleanValue(it) == true) }
                for (rowIndex in start until rows.size) {
                    exactRows.add(ExactLpSourceRow(rows[rowIndex], validity))
                }
            }
        }
        return QfLraRelaxation(
            model.exactLpSourceColumns(),
            exactRows,
        )
    }
}

internal class QfLraRelaxation(sourceColumns: List<ExactLpSourceColumn>, sourceRows: List<ExactLpSourceRow>) {
    internal val sourceColumns = sourceColumns.toList()
    internal val sourceRows = sourceRows.toList()
}

internal data class ExactLpSourceRow(
    val inequality: ExactRationalInequality,
    val premiseLiterals: List<Int> = emptyList(),
)

internal data class ExactLpSourceNumber(val value: BigFraction, val ieeeBits: Long? = null)

internal data class ExactLpSourceColumn(
    val lower: ExactLpSourceNumber?,
    val upper: ExactLpSourceNumber?,
    val origin: ExactLpSourceNumber,
    val integral: Boolean,
    val tag: Int,
)

internal fun Problem.exactLpSourceColumns(): List<ExactLpSourceColumn> {
    val zero = ExactLpSourceNumber(BigFraction.ZERO)
    return List(numRealVars + numIntVars) { column ->
        val lower: ExactLpSourceNumber?
        val upper: ExactLpSourceNumber?
        val integral: Boolean
        if (column < numRealVars) {
            lower = realLower[column].takeIf(Double::isFinite)?.let {
                ExactLpSourceNumber(it.asFraction(), it.toRawBits())
            }
            upper = realUpper[column].takeIf(Double::isFinite)?.let {
                ExactLpSourceNumber(it.asFraction(), it.toRawBits())
            }
            integral = false
        } else {
            val integer = column - numRealVars
            lower = intBounds.lowerAsBigInteger(integer)?.let { ExactLpSourceNumber(it.asFraction()) }
            upper = intBounds.upperAsBigInteger(integer)?.let { ExactLpSourceNumber(it.asFraction()) }
            integral = true
        }
        val origin = lower?.takeIf { it.ieeeBits == null } ?: zero
        ExactLpSourceColumn(
            lower?.let { if (origin.value.isZero) it else ExactLpSourceNumber(it.value - origin.value) },
            upper?.let { if (origin.value.isZero) it else ExactLpSourceNumber(it.value - origin.value) },
            origin,
            integral,
            column,
        )
    }
}

internal fun LinearRow.booleanVariables(): Set<Int> = buildSet {
    if (activator != LinearRow.ALWAYS) add(activator)
    for (k in 0 until this@booleanVariables.size) {
        if (Term.isBool(ref(k))) add(Lit.variable(Term.lit(ref(k))))
    }
}

// Each normalized multi-column term gets one slack column, so every asserted atom is a bound on a single column;
// Dutertre and de Moura, "A Fast Linear-Arithmetic Solver for DPLL(T)", CAV 2006,
// https://doi.org/10.1007/11817963_11.
internal class LiveQfLraSystem(
    private val source: Problem,
    private val lp: LpPropagator,
    rowForms: List<List<ExactRowForm>> = source.factors.map { factor ->
        factor.linearRows.map { it.exactForm(source.numRealVars) }
    },
    strictMargin: Boolean = false,
    private val preparationStop: ExecutionControl = ExecutionControl.Never,
) {
    private val columns = source.numRealVars + source.numIntVars
    private val marginColumn = columns.takeIf { strictMargin }
    val marginColumnIndex: Int get() = marginColumn ?: -1
    val pointColumns = columns + if (strictMargin) 1 else 0
    val usesStrictMargin get() = marginColumn != null
    private val sourceColumns = source.exactLpSourceColumns()
    private val declaredFixed = sourceColumns.mapIndexedNotNull { index, column ->
        val lower = column.lower ?: return@mapIndexedNotNull null
        val upper = column.upper ?: return@mapIndexedNotNull null
        if (lower.value != upper.value) return@mapIndexedNotNull null
        index to FixedSmtColumn(lower.value + column.origin.value, SearchAtomPremise.All(emptyList()))
    }.toMap()

    // The slot pool keeps definitions independent of thresholds and guard choices,
    // so siblings can reuse the same matrix columns after their bounds retract.
    private val canonicalTerms = ExactRowTermPool()
    private val normalized = HashMap<ExactOrderedTerms, SmtTermSlot>()
    private val terms = buildList {
        val seen = HashSet<ExactOrderedTerms>()
        val strictSeen = if (marginColumn != null) HashSet<ExactOrderedTerms>() else null
        fun addStrict(ordered: ExactOrderedTerms, positive: ExactOrderedTerms, reversed: Boolean) {
            val margin = marginColumn ?: return
            val seenStrict = strictSeen ?: return
            if (ordered.isEmpty() || !seenStrict.add(ordered)) return
            preparationStop.charge(16L * (ordered.size + 1L))
            if (preparationStop.pollStop()) return
            val interior = ordered.withAppended(margin, BigFraction.ONE)
            val slot = normalized.getOrPut(interior) {
                val baseTerm = normalized[positive]?.term?.withMargin(margin, reversed = reversed)
                SmtTermSlot(baseTerm?.let(::intern) ?: intern(interior, declaredFixed))
            }
            val canonical = slot.term.ordered
            if (canonical.size != 1 && seen.add(canonical)) add(canonical)
        }
        for ((factorIndex, forms) in rowForms.withIndex()) {
            val linearForm = source.factors[factorIndex].linearForm
            val rows = linearForm?.rows.orEmpty()
            for ((rowIndex, form) in forms.withIndex()) {
                val row = rows[rowIndex]
                preparationStop.charge(row.size.toLong() + 1L)
                if (preparationStop.pollStop()) return@buildList
                val includeInitial = marginColumn != null ||
                    (linearForm !is LinearForm.Disjunction && row.activator == LinearRow.ALWAYS &&
                        !form.hasBooleanTerms)
                if (!includeInitial) continue
                val ordered = form.ordered
                val slot = normalized.getOrPut(ordered) {
                    preparationStop.charge(16L * (ordered.size + 1L))
                    SmtTermSlot(intern(ordered, declaredFixed))
                }
                val canonical = slot.term.ordered
                if (canonical.size != 1 && seen.add(canonical)) add(canonical)
                if (marginColumn != null && ordered.isNotEmpty()) {
                    fun includeSide(relation: LinearOp, strict: Boolean, hasReals: Boolean) {
                        when (relation) {
                            LinearOp.LE -> if (strict) addStrict(ordered, ordered, reversed = false)
                            LinearOp.GE -> if (strict) addStrict(ordered.negated(), ordered, reversed = true)
                            LinearOp.NE -> if (hasReals) {
                                addStrict(ordered, ordered, reversed = false)
                                addStrict(ordered.negated(), ordered, reversed = true)
                            }
                            LinearOp.EQ -> Unit
                        }
                    }
                    includeSide(form.relation, form.strict, form.hasReals)
                    if (row.activator != LinearRow.ALWAYS) {
                        includeSide(form.relation.complemented(), !form.strict, form.hasReals)
                    }
                }
            }
        }
    }
    private val appendedDefinitions = MutableIntObjectMap<ExactOrderedTerms>()
    private val definitions = HashMap<ExactOrderedTerms, Int>(terms.size * 2 + 1).apply {
        for (index in terms.indices) put(terms[index], pointColumns + index)
    }
    var batchSourceBounds = true
    var observeAssertionCost = false
    val assertionCost = SmtSourceAssertionCost()
    private var checkedPoint: List<BigFraction>? = null
    private var checkedState: LpExactState? = null
    private class PendingPointProof(val point: List<BigFraction>, val state: LpExactState)
    private var pendingPointProof: PendingPointProof? = null
    private var definitionPoint = HashMap<Int, BigFraction>()
    private var sourcePoint = HashMap<ExactOrderedTerms, BigFraction>()

    fun releasePoint() {
        checkedPoint = null
        checkedState = null
        pendingPointProof = null
        definitionPoint = HashMap()
        sourcePoint = HashMap()
    }

    fun hasPositiveMargin(point: List<BigFraction>?): Boolean = marginColumn?.let {
        point?.getOrNull(it)?.signum()?.let { sign -> sign > 0 } == true
    } ?: (point != null)

    fun retainCertifiedPoint(witness: ExactLpWitness): List<BigFraction> {
        val point = witness.primal.take(pointColumns)
        val state = lp.state
        pendingPointProof = if (state != null && witness.primal.size == pointColumns &&
            witness.certifiesBounds(state, MAX_POINT_BITS)
        ) PendingPointProof(point, state) else null
        return point
    }

    fun acceptsPoint(point: List<BigFraction>, stop: ExecutionControl): Boolean {
        val state = lp.state ?: return false
        if (point.size != pointColumns || !hasPositiveMargin(point) || state.conflict != null || stop()) return false
        val arithmetic = MixedPointArithmetic(stop)
        stop.charge(point.size.toLong())
        if (point != checkedPoint) {
            if (!point.all(arithmetic::admitted)) return false
            checkedPoint = point.toList()
            checkedState = null
            definitionPoint.clear()
            sourcePoint.clear()
        }
        val proof = pendingPointProof?.takeIf { it.point === point }
        val previousState = proof?.state ?: checkedState
        fun accept(): Boolean {
            if (stop()) return false
            checkedState = state
            if (proof != null) pendingPointProof = null
            return true
        }
        if (state.model === previousState?.model) return accept()
        val previous = previousState?.model
        fun holds(column: Int, value: BigFraction): Boolean {
            stop.charge(2L)
            if (stop.pollStop()) return false
            val metadata = state.model.column(column)
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val bounds = metadata.bounds
            if (bounds.lower?.let { !arithmetic.admitted(it.number.value) } == true ||
                bounds.upper?.let { !arithmetic.admitted(it.number.value) } == true
            ) return false
            return bounds.lower?.let { side ->
                value > side.number.value || (value == side.number.value && !side.strict)
            } != false && bounds.upper?.let { side ->
                value < side.number.value || (value == side.number.value && !side.strict)
            } != false
        }

        // Every auxiliary column is defined by its source affine term; retraction changes only its bounds.
        fun acceptsColumn(column: Int): Boolean {
            if (column < pointColumns) return holds(column, point[column])
            stop.charge(2L)
            if (stop.pollStop()) return false
            val metadata = state.model.column(column)
            if (metadata.bounds.lower == null && metadata.bounds.upper == null) return true
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val term = terms.getOrNull(column - pointColumns) ?: appendedDefinitions[column] ?: return false
            val value = definitionPoint[column] ?: run {
                var negative = BigFraction.ZERO
                for (index in 0 until term.size) {
                    negative = arithmetic.subtractProduct(
                        negative,
                        term.coefficientAt(index),
                        point[term.columnAt(index)],
                    ) ?: return false
                }
                negative.negated().also { definitionPoint[column] = it }
            }
            return holds(column, value)
        }
        // A certified predecessor for this point covers unchanged sides, including reusable
        // affine definitions. Without an adjacent-state token every bounded column needs checking.
        val changed = previousState?.let { state.checkChangedBounds(it, ::acceptsColumn) }
        if (changed == false) return false
        if (changed == null) {
            for (column in point.indices) if (!acceptsColumn(column)) return false
            for (column in definitions.values) if (!acceptsColumn(column)) return false
        }
        return accept()
    }

    fun checkedPointSatisfies(
        comparison: ExactComparison,
        direction: LinearOp?,
        stop: ExecutionControl,
    ): Boolean {
        val point = checkedPoint ?: return false
        val ordered = comparison.ordered
        val arithmetic = MixedPointArithmetic(stop)
        if (!arithmetic.admitted(comparison.bound)) return false
        val value = sourcePoint[ordered] ?: ordered.valueAt(point, arithmetic)?.also { sourcePoint[ordered] = it }
            ?: return false
        return when (comparison.op) {
            LinearOp.LE -> if (comparison.strict) value < comparison.bound else value <= comparison.bound
            LinearOp.GE -> if (comparison.strict) value > comparison.bound else value >= comparison.bound
            LinearOp.EQ -> value == comparison.bound
            LinearOp.NE -> when (direction) {
                LinearOp.LE -> value < comparison.bound
                LinearOp.GE -> value > comparison.bound
                else -> value != comparison.bound
            }
        }
    }

    fun install(): Boolean {
        if (preparationStop()) return false
        val structural = sourceColumns.map { column ->
            ExactLpColumn(
                ExactLpBounds(
                    column.lower?.let { ExactLpSide(ExactLpNumber.of(it.value + column.origin.value)) },
                    column.upper?.let { ExactLpSide(ExactLpNumber.of(it.value + column.origin.value)) },
                ),
                integral = column.integral,
                tag = column.tag,
            )
        } + if (marginColumn == null) emptyList() else listOf(ExactLpColumn(
            ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.of(1L))),
            integral = false,
        ))
        val logical = List(terms.size) { ExactLpColumn(ExactLpBounds(), integral = false) }
        val entries = List(pointColumns) { ArrayList<ExactLpEntry>() }
        terms.forEachIndexed { row, term ->
            term.forEach { column, coefficient ->
                if (column in entries.indices && !coefficient.isZero) {
                    entries[column] += ExactLpEntry(row, ExactLpNumber.of(coefficient.negated()))
                }
            }
        }
        return lp.install(
            source,
            ExactLpModel(
                entries,
                List(terms.size) { ExactLpNumber.of(0L) },
                structural + logical,
                List(terms.size) { ExactLpRow() },
                ExactLpObjective(List(pointColumns + terms.size) {
                    ExactLpNumber.of(if (it == marginColumn) -1L else 0L)
                }),
            ),
        )
    }

    fun assertRow(row: ExactRationalInequality, premise: SearchAtomPremise): Boolean = assertTerms(
        ExactOrderedTerms(row.columns, row.coefficients),
        true,
        row.rhs,
        row.strict,
        premise,
    )

    fun assertComparison(comparison: ExactComparison, direction: LinearOp?, premise: SearchAtomPremise): Boolean {
        val rows = ArrayList<ExactRationalInequality>(2)
        comparison.integerTightened().rowsInto(rows, direction)
        for ((index, row) in rows.withIndex()) {
            val negated = comparison.op == LinearOp.GE ||
                (comparison.op == LinearOp.NE && direction == LinearOp.GE) ||
                (comparison.op == LinearOp.EQ && index == 1)
            val ordered = if (negated) comparison.ordered.negated() else comparison.ordered
            if (!assertTerms(ordered, true, row.rhs, row.strict, premise)) return false
        }
        return true
    }

    fun assertComparisons(
        comparisons: List<PremisedSmtComparison>,
        stop: ExecutionControl,
        committed: (Int) -> Unit,
    ): Boolean {
        if (stop() || lp.state == null) return false
        val batch = SmtSourceBoundBatch(lp, ::assertBounds, committed)
        for ((index, input) in comparisons.withIndex()) {
            if (stop.pollStop()) return false
            if (lp.state?.conflict != null) return true
            require(input.comparison.op != LinearOp.NE)
            if (!batchSourceBounds) {
                if (!assertComparison(input.comparison, null, input.premise)) return false
                committed(index)
                continue
            }
            // Direct source bounds can expose root fixings to the next comparison's normalization.
            if (lp.state?.depth == 0 && batch.hasBoundsBelow(pointColumns) && !batch.flush()) return batch.conflict
            val comparison = input.comparison
            val rows = ArrayList<ExactRationalInequality>(2)
            comparison.integerTightened().rowsInto(rows)
            for ((side, row) in rows.withIndex()) {
                if (stop.pollStop()) return false
                val negated = comparison.op == LinearOp.GE || (comparison.op == LinearOp.EQ && side == 1)
                val ordered = if (negated) comparison.ordered.negated() else comparison.ordered
                val bounds = prepareBounds(ordered, true, row.rhs, row.strict, input.premise,
                    { !stop() && batch.flush() })
                    ?: return batch.conflict
                val consistent = bounds.all(batch::add)
                if (!consistent) {
                    if (side == rows.lastIndex) batch.complete(index)
                    return !stop() && (batch.flush() || batch.conflict)
                }
            }
            batch.complete(index)
        }
        return !stop() && (batch.flush() || batch.conflict)
    }

    private fun preparedAffineSlot(ordered: ExactOrderedTerms): SmtTermSlot? {
        normalized[ordered]?.let { return it }
        if (definitions.isEmpty() || ordered.size < 2) return null
        val term = intern(ordered, declaredFixed)
        val column = definitions[term.ordered] ?: return null
        return SmtTermSlot(term).also {
            it.column = column
            normalized[ordered] = it
        }
    }

    fun affineInputSides(comparison: ExactComparison, stop: ExecutionControl): List<PartialLinearSide?>? {
        stop.charge(comparison.ordered.size.toLong() + 1L)
        if (stop.pollStop()) return null
        val slot = preparedAffineSlot(comparison.ordered)
        val column = slot?.let(::affineColumn)
        val state = lp.state ?: return null
        if (column == null) return EMPTY_AFFINE_INPUTS
        val lower = state.activeSide(column, false)
        val upper = state.activeSide(column, true)
        val retained = slot.inputSides
        if (retained != null && lower === slot.inputLower && upper === slot.inputUpper) return retained
        val sides = listOf(lower, upper).mapIndexed { index, active ->
            if (active == null) return@mapIndexed null
            val premise = lp.activeBoundPremise(column, index == 1) ?: return null
            if (premise === SearchAtomPremise.Unavailable) return null
            PartialLinearSide(active.side.number.value, active.side.strict)
        }
        slot.inputLower = lower
        slot.inputUpper = upper
        slot.inputSides = sides
        return sides
    }

    fun affineImplication(comparison: ExactComparison, stop: ExecutionControl): PartialLinearImplication? {
        stop.charge(comparison.ordered.size.toLong() + 1L)
        if (stop()) return null
        val slot = preparedAffineSlot(comparison.ordered) ?: return null
        val term = slot.term
        if (term.ordered.size < 2) return null
        stop.charge(term.ordered.size.toLong() + 1L)
        if (stop()) return null
        val column = affineColumn(slot) ?: return null
        val state = lp.state ?: return null
        val arithmetic = PartialImplicationArithmetic(stop)
        if (!arithmetic.admit(comparison.bound)) return null
        return partialLinearActivityImplication(comparison, { upper ->
            val columnUpper = if (term.scale.signum() > 0) upper else !upper
            val active = state.activeSide(column, columnUpper) ?: return@partialLinearActivityImplication null
            val value = arithmetic.affineValue(active.side.number.value, term.scale, term.offset)
                ?: return@partialLinearActivityImplication null
            val premise = lp.activeBoundPremise(column, columnUpper)
                ?: return@partialLinearActivityImplication null
            if (premise === SearchAtomPremise.Unavailable) return@partialLinearActivityImplication null
            ExplainedLinearBound(value, active.side.strict, term.premise(premise))
        }, stop)
    }

    private fun affineColumn(slot: SmtTermSlot): Int? = slot.column.takeIf { it >= pointColumns }
        ?: definitions[slot.term.ordered]?.also { slot.column = it }

    fun disequalitySide(comparison: ExactComparison): DerivedDisequalitySide? {
        val ordered = comparison.ordered
        val fixed = rootFixedColumns(ordered.columns)
        val slot = if (fixed.isEmpty()) {
            normalized[ordered] ?: run {
                val term = intern(ordered, declaredFixed)
                val resolved = term.ordered.takeIf { it.size == 1 }?.columnAt(0) ?: definitions[term.ordered]
                    ?: return null
                SmtTermSlot(term).also {
                    it.column = resolved
                    normalized[ordered] = it
                }
            }
        } else {
            SmtTermSlot(intern(ordered, declaredFixed + fixed))
        }
        val term = slot.term
        val column = slot.column.takeIf { it >= 0 }
            ?: term.ordered.takeIf { it.size == 1 }?.columnAt(0)
            ?: definitions[term.ordered] ?: return null
        val threshold = term.bound(comparison.bound)
        val state = lp.state ?: return null
        for (sourceUpper in listOf(true, false)) {
            val upper = if (term.scale.signum() < 0) !sourceUpper else sourceUpper
            val active = state.activeSide(column, upper) ?: continue
            val bound = active.side.number.value
            if (if (upper) bound > threshold else bound < threshold) continue
            val premise = lp.activeBoundPremise(column, upper) ?: return null
            return DerivedDisequalitySide(if (sourceUpper) LinearOp.LE else LinearOp.GE, term.premise(premise))
        }
        return null
    }

    // The premise of a live bound at least as strong as row, or null when the asserted state does not hold one.
    fun entailingPremise(row: ExactRationalInequality): SearchAtomPremise? {
        val state = lp.state ?: return null
        val ordered = ExactOrderedTerms(row.columns, row.coefficients)
        fun premise(term: NormalizedSmtTerm, column: Int?): SearchAtomPremise? {
            val threshold = term.bound(row.rhs)
            if (term.ordered.isEmpty()) {
                val holds = if (row.strict) threshold > BigFraction.ZERO else threshold >= BigFraction.ZERO
                return if (holds) term.premise(SearchAtomPremise.All(emptyList())) else null
            }
            val target = column ?: return null
            val upper = term.scale.signum() > 0
            val side = state.activeSide(target, upper)?.side ?: return null
            val value = side.number.value
            val holds = if (value == threshold) side.strict || !row.strict else (value < threshold) == upper
            return if (holds) lp.activeBoundPremise(target, upper)?.let(term::premise) else null
        }
        fun column(term: NormalizedSmtTerm): Int? =
            term.ordered.takeIf { it.size == 1 }?.columnAt(0) ?: definitions[term.ordered]
        val declared = normalized[ordered]?.term ?: intern(ordered, declaredFixed)
        premise(declared, column(declared))?.let { return it }
        // Root assertions substitute the columns fixed at the time, which can leave them on a shorter definition.
        val fixed = fixedColumns(ordered.columns, state)
        if (fixed.isEmpty()) return null
        val substituted = normalizeSmtTerm(ordered, declaredFixed + fixed)
        return premise(substituted, column(substituted))
    }

    fun assertAtom(atom: SourceBoundAtom, premise: SearchAtomPremise): Boolean {
        val terms = atom.terms
        val columns = IntArray(terms.size)
        val coefficients = MutableList(terms.size) { BigFraction.ZERO }
        // Canonical source terms sort each typed segment; LP columns place real coordinates first.
        var real = 0
        var integer = terms.count { it.source is SearchRealValue }
        for (term in terms) {
            val index: Int
            val column = when (val key = term.source) {
                is SearchIntValue -> {
                    if (key.variable !in 0 until source.numIntVars) return false
                    index = integer++
                    source.numRealVars + key.variable
                }

                is SearchRealValue -> {
                    if (key.variable !in 0 until source.numRealVars) return false
                    index = real++
                    key.variable
                }

                else -> return false
            }
            columns[index] = column
            coefficients[index] = term.coefficient
        }
        return assertTerms(
            ExactOrderedTerms(columns, coefficients),
            atom.upper,
            atom.threshold,
            atom.strict,
            premise,
        )
    }

    fun sourceTerms(atom: SourceBoundAtom): Map<Int, BigFraction>? {
        val expression = LinkedHashMap<Int, BigFraction>()
        for (term in atom.terms) {
            val column = when (val key = term.source) {
                is SearchIntValue -> if (key.variable in 0 until source.numIntVars) {
                    source.numRealVars + key.variable
                } else {
                    return null
                }

                is SearchRealValue -> if (key.variable in 0 until source.numRealVars) key.variable else return null

                else -> return null
            }
            expression[column] = term.coefficient
        }
        return expression
    }

    private fun assertTerms(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): Boolean {
        val bounds = prepareBounds(ordered, upper, threshold, strict, premise) ?: return false
        return assertBounds(bounds) !is LpBoundBatchResult.Declined
    }

    private fun assertBounds(bounds: List<LpPremisedBound>): LpBoundBatchResult =
        measureAssertion({ assertionCost.boundNs += it }) {
            if (observeAssertionCost && bounds.isNotEmpty()) {
                assertionCost.boundCalls++
                assertionCost.boundSides += bounds.size
            }
            lp.assertBounds(bounds)
        }

    private fun prepareBound(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
        beforeDefinition: () -> Boolean = { true },
    ): LpPremisedBound? {
        val fixed = rootFixedColumns(ordered.columns)
        val slot = if (fixed.isEmpty()) {
            normalized.getOrPut(ordered) { SmtTermSlot(intern(ordered, declaredFixed)) }
        } else {
            SmtTermSlot(intern(ordered, declaredFixed + fixed))
        }
        val term = slot.term
        val column = slot.column.takeIf { it >= 0 }
            ?: (definitionColumn(term.ordered, beforeDefinition) ?: return null)
        slot.column = column
        return LpPremisedBound(
            column,
            if (term.scale.signum() < 0) !upper else upper,
            ExactLpSide(ExactLpNumber.of(term.bound(threshold)), strict),
            term.premise(premise),
        )
    }

    private fun prepareBounds(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
        beforeDefinition: () -> Boolean = { true },
    ): List<LpPremisedBound>? {
        val original = prepareBound(ordered, upper, threshold, strict, premise, beforeDefinition) ?: return null
        val margin = marginColumn ?: return listOf(original)
        if (!strict) return listOf(original)
        val interior = ordered.withAppended(margin, if (upper) BigFraction.ONE else BigFraction.MINUS_ONE)
        val interiorBound = prepareBound(interior, upper, threshold, false, premise, beforeDefinition)
            ?: return null
        return listOf(original, interiorBound)
    }

    private fun definitionColumn(ordered: ExactOrderedTerms, beforeAppend: () -> Boolean): Int? =
        ordered.takeIf { it.size == 1 }?.columnAt(0) ?: definitions[ordered] ?: run {
            if (!beforeAppend()) return null
            val state = lp.state ?: return null
            val id = state.rows.lastId + 1L
            val next = state.model.numVars
            val appended = measureAssertion({ assertionCost.definitionNs += it }) {
                if (observeAssertionCost) assertionCost.definitionAppends++
                val terms = ExactLpRowTerms.Builder()
                ordered.forEach { column, coefficient -> terms.add(column, ExactLpNumber.of(coefficient.negated())) }
                lp.append(
                    LpScopedRow(
                        id,
                        terms.build(),
                        ExactLpNumber.of(0L),
                        ExactLpColumn(ExactLpBounds(), integral = false),
                    ),
                    scoped = false,
                )
            }
            if (!appended) return null
            appendedDefinitions.put(next, ordered)
            definitions[ordered] = next
            next
        }

    private inline fun <T> measureAssertion(record: (Long) -> Unit, action: () -> T): T {
        if (!observeAssertionCost) return action()
        val started = TimeSource.Monotonic.markNow()
        return try {
            action()
        } finally {
            record(started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun intern(ordered: ExactOrderedTerms, fixed: Map<Int, FixedSmtColumn>): NormalizedSmtTerm =
        intern(normalizeSmtTerm(ordered, fixed))

    private fun intern(term: NormalizedSmtTerm): NormalizedSmtTerm =
        term.copy(ordered = canonicalTerms.intern(term.ordered))

    private fun rootFixedColumns(columns: IntArray): Map<Int, FixedSmtColumn> {
        val state = lp.state ?: return emptyMap()
        return if (state.depth == 0) fixedColumns(columns, state) else emptyMap()
    }

    private fun fixedColumns(columns: IntArray, state: LpExactState): Map<Int, FixedSmtColumn> {
        val fixed = columns.filter { column ->
            if (column in declaredFixed) return@filter false
            val lower = state.activeSide(column, false)?.side ?: return@filter false
            val upper = state.activeSide(column, true)?.side ?: return@filter false
            !lower.strict && !upper.strict && lower.number.value == upper.number.value &&
                lower.premises == null && upper.premises == null
        }
        if (fixed.isEmpty()) return emptyMap()
        // Capture both immutable witnesses before asserting a bound that can depend on them.
        return fixed.associateWith { column ->
            FixedSmtColumn(
                checkNotNull(state.activeSide(column, false)).side.number.value,
                SearchAtomPremise.All(
                    listOf(
                        lp.activeBoundPremise(column, false) ?: SearchAtomPremise.Unavailable,
                        lp.activeBoundPremise(column, true) ?: SearchAtomPremise.Unavailable,
                    ),
                ),
            )
        }
    }
}

internal data class PremisedSmtComparison(val comparison: ExactComparison, val premise: SearchAtomPremise)

internal class SmtSourceAssertionCost {
    var definitionAppends = 0L
    var definitionNs = 0L
    var boundCalls = 0L
    var boundSides = 0L
    var boundNs = 0L
}

private class SmtSourceBoundBatch(
    private val lp: LpPropagator,
    private val assertBounds: (List<LpPremisedBound>) -> LpBoundBatchResult,
    private val committed: (Int) -> Unit,
) {
    private val bounds = ArrayList<LpPremisedBound>()
    private val completedComparisons = IntArrayList()
    private val completedBoundEnds = IntArrayList()
    private val lower = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    private val upper = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    private var leastColumn = Int.MAX_VALUE
    var conflict = false
        private set

    fun hasBoundsBelow(columns: Int): Boolean = leastColumn < columns

    private fun activeSide(column: Int, upperSide: Boolean): ExactLpSide? =
        (if (upperSide) upper[column] else lower[column]) ?: lp.state?.activeSide(column, upperSide)?.side

    fun add(bound: LpPremisedBound): Boolean {
        val column = bound.column
        val previous = activeSide(column, bound.upper)
        if (previous != null && !bound.side.strongerThan(previous, bound.upper)) return true
        bounds += bound
        val sides = if (bound.upper) upper else lower
        sides.put(column, bound.side)
        leastColumn = minOf(leastColumn, column)
        return ExactLpBounds(activeSide(column, false), activeSide(column, true)).consistent
    }

    fun complete(index: Int) {
        completedComparisons.add(index)
        completedBoundEnds.add(bounds.size)
    }

    fun flush(): Boolean {
        val result = assertBounds(bounds)
        if (result is LpBoundBatchResult.Declined) return false
        // Counts address strengthened sides, including both sides of an equality, rather than source rows.
        for (index in 0 until completedComparisons.size) {
            if (completedBoundEnds[index] > result.count) break
            committed(completedComparisons[index])
        }
        bounds.clear()
        completedComparisons.clear()
        completedBoundEnds.clear()
        lower.clear()
        upper.clear()
        leastColumn = Int.MAX_VALUE
        conflict = result is LpBoundBatchResult.Conflict
        return !conflict
    }
}

internal data class DerivedDisequalitySide(val direction: LinearOp, val premise: SearchAtomPremise)

private fun ExactOrderedTerms.valueAt(point: List<BigFraction>, arithmetic: MixedPointArithmetic): BigFraction? {
    var negative = BigFraction.ZERO
    for (index in 0 until size) {
        negative = arithmetic.subtractProduct(negative, coefficientAt(index), point[columnAt(index)]) ?: return null
    }
    return negative.negated()
}

private class SmtTermSlot(val term: NormalizedSmtTerm) {
    var column: Int = -1
    var inputLower: LpBoundAssertion? = null
    var inputUpper: LpBoundAssertion? = null
    var inputSides: List<PartialLinearSide?>? = null
}

private val EMPTY_AFFINE_INPUTS: List<PartialLinearSide?> = listOf(null, null)
