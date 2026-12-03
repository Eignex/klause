package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactRowForm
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
import com.eignex.klause.lp.engine.ExactLpSide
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
    val pointColumns = columns + if (strictMargin) 1 else 0
    val usesStrictMargin get() = marginColumn != null
    private val sourceColumns = source.exactLpSourceColumns()
    private val declaredFixed = sourceColumns.mapIndexedNotNull { index, column ->
        val lower = column.lower ?: return@mapIndexedNotNull null
        val upper = column.upper ?: return@mapIndexedNotNull null
        if (lower.value != upper.value) return@mapIndexedNotNull null
        index to FixedSmtColumn(lower.value + column.origin.value, SearchAtomPremise.All(emptyList()))
    }.toMap()
    private val canonicalTerms = HashMap<Map<Int, BigFraction>, Map<Int, BigFraction>>()
    private val initialTerms = HashSet<SmtTermKey>()
    private val preparedTerms = buildMap {
        val shared = HashMap<SmtTermKey, SmtRowKeys>()
        for ((factorIndex, forms) in rowForms.withIndex()) {
            val factor = source.factors[factorIndex]
            val rows = factor.linearRows
            for ((rowIndex, form) in forms.withIndex()) {
                preparationStop.charge(rows[rowIndex].size.toLong() + 1L)
                if (preparationStop.pollStop()) return@buildMap
                val comparison = form.comparison(true) { false }
                val positive = SmtTermKey(comparison.ordered.row(BigFraction.ZERO, false))
                val keys = shared.getOrPut(positive) {
                    SmtRowKeys(positive, SmtTermKey(comparison.ordered.negatedRow(BigFraction.ZERO, false)))
                }
                put(comparison.ordered, keys)
                val row = rows[rowIndex]
                if (marginColumn != null) {
                    keys.includeStrictSides(comparison)
                    if (row.activator != LinearRow.ALWAYS) keys.includeStrictSides(form.comparison(false) { false })
                }
                if (factor.linearForm !is LinearForm.Disjunction && row.activator == LinearRow.ALWAYS &&
                    (0 until row.size).none { Term.isBool(row.ref(it)) }
                ) {
                    initialTerms += keys.positive
                }
            }
        }
    }
    private val normalized = HashMap<SmtTermKey, SmtTermSlot>().apply {
        for (keys in preparedTerms.values) {
            preparationStop.charge(1L)
            if (preparationStop.pollStop()) return@apply
            getOrPut(keys.positive) {
                preparationStop.charge(16L * (keys.positive.columns.size + 1L))
                SmtTermSlot(intern(keys.positive.expression(), declaredFixed))
            }
        }
    }
    private val terms = buildList {
        addAll(normalized.filterKeys { strictMargin || it in initialTerms }.values.map { it.term.coefficients })
        if (marginColumn != null) {
            val installed = HashSet<SmtTermKey>()
            for (keys in preparedTerms.values) {
                preparationStop.charge(1L)
                if (preparationStop.pollStop()) return@buildList
                for (key in keys.strictSides()) {
                    if (!installed.add(key)) continue
                    preparationStop.charge(16L * (key.columns.size + 1L))
                    if (preparationStop.pollStop()) return@buildList
                    val interior = key.withMargin(marginColumn, true)
                    val slot = normalized.getOrPut(interior) {
                        SmtTermSlot(intern(interior.expression(), declaredFixed))
                    }
                    interior.slot = slot
                    add(slot.term.coefficients)
                }
            }
        }
    }.filter { it.size != 1 }.distinct()
    private val appendedDefinitions = HashMap<Int, Map<Int, BigFraction>>()
    private val definitions = terms.withIndex().associate { (index, term) ->
        term to pointColumns + index
    }.toMutableMap()
    var batchSourceBounds = true
    var observeAssertionCost = false
    val assertionCost = SmtSourceAssertionCost()
    private var checkedPoint: List<BigFraction>? = null
    private var checkedState: LpExactState? = null
    private var definitionPoint = HashMap<Int, BigFraction>()
    private var sourcePoint = HashMap<SmtTermKey, BigFraction>()

    fun releasePoint() {
        checkedPoint = null
        checkedState = null
        definitionPoint = HashMap()
        sourcePoint = HashMap()
    }

    fun hasPositiveMargin(point: List<BigFraction>?): Boolean = marginColumn?.let {
        point?.getOrNull(it)?.signum()?.let { sign -> sign > 0 } == true
    } ?: (point != null)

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
        if (state.model === checkedState?.model) {
            val accepted = !stop()
            if (accepted) checkedState = state
            return accepted
        }
        fun holds(column: Int, value: BigFraction): Boolean {
            stop.charge(2L)
            if (stop.pollStop()) return false
            val metadata = state.model.column(column)
            val previous = checkedState?.model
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
            val previous = checkedState?.model
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val term = terms.getOrNull(column - pointColumns) ?: appendedDefinitions[column] ?: return false
            val value = definitionPoint[column] ?: run {
                var negative = BigFraction.ZERO
                for ((sourceColumn, coefficient) in term) {
                    negative = arithmetic.subtractProduct(negative, coefficient, point[sourceColumn]) ?: return false
                }
                negative.negated().also { definitionPoint[column] = it }
            }
            return holds(column, value)
        }
        val changed = checkedState?.let { previous -> state.checkChangedBounds(previous, ::acceptsColumn) }
        if (changed == false) return false
        if (changed == null) {
            for (column in point.indices) if (!acceptsColumn(column)) return false
            for (column in definitions.values) if (!acceptsColumn(column)) return false
        }
        val accepted = !stop()
        if (accepted) checkedState = state
        return accepted
    }

    fun checkedPointSatisfies(
        comparison: ExactComparison,
        direction: LinearOp?,
        stop: ExecutionControl,
    ): Boolean {
        val point = checkedPoint ?: return false
        val key = preparedTerms[comparison.ordered]?.positive ?: return false
        val arithmetic = MixedPointArithmetic(stop)
        if (!arithmetic.admitted(comparison.bound)) return false
        val value = sourcePoint[key] ?: key.valueAt(point, arithmetic)?.also { sourcePoint[key] = it } ?: return false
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
            for ((column, coefficient) in term) {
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
        SmtTermKey(row.columns, row.coefficients),
        true,
        row.rhs,
        row.strict,
        premise,
    )

    fun assertComparison(comparison: ExactComparison, direction: LinearOp?, premise: SearchAtomPremise): Boolean {
        // Only source layouts are retained; transient comparisons must not grow a search-wide cache.
        val keys = preparedTerms[comparison.ordered] ?: SmtRowKeys(comparison)
        val rows = ArrayList<ExactRationalInequality>(2)
        comparison.rowsInto(rows, direction)
        for ((index, row) in rows.withIndex()) {
            val negated = comparison.op == LinearOp.GE ||
                (comparison.op == LinearOp.NE && direction == LinearOp.GE) ||
                (comparison.op == LinearOp.EQ && index == 1)
            val key = if (negated) keys.negative else keys.positive
            if (!assertTerms(key, true, row.rhs, row.strict, premise)) return false
        }
        return true
    }

    fun assertComparisons(
        comparisons: List<PremisedSmtComparison>,
        stop: ExecutionControl,
        committed: (Int) -> Unit,
    ): Boolean {
        val depth = lp.state?.depth ?: -1
        val before = assertionCost.copy()
        val wasObserved = observeAssertionCost
        val started = TimeSource.Monotonic.markNow()
        observeAssertionCost = true
        var committedCount = 0
        try {
            return assertComparisonsWithin(comparisons, stop) { index ->
                committed(index)
                committedCount++
            }
        } finally {
            observeAssertionCost = wasObserved
            assertionCost.emitComparisons(before, depth, comparisons.size, committedCount,
                started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun assertComparisonsWithin(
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
            val comparison = input.comparison
            // Direct source bounds can expose root fixings to the next comparison's normalization.
            if (lp.state?.depth == 0 && batch.hasBoundsBelow(pointColumns)) {
                if (observeAssertionCost) {
                    assertionCost.rootBarriers++
                    val readsPending = comparison.terms.keys.any(batch::hasPending) ||
                        (comparison.strict && marginColumn?.let(batch::hasPending) == true)
                    if (readsPending) assertionCost.relatedRootBarriers++
                }
                if (!batch.flush()) return batch.conflict
            }
            val keys = preparedTerms[comparison.ordered] ?: SmtRowKeys(comparison)
            val rows = ArrayList<ExactRationalInequality>(2)
            comparison.rowsInto(rows)
            for ((side, row) in rows.withIndex()) {
                if (stop.pollStop()) return false
                val negated = comparison.op == LinearOp.GE || (comparison.op == LinearOp.EQ && side == 1)
                val bounds = prepareBounds(if (negated) keys.negative else keys.positive,
                    true, row.rhs, row.strict, input.premise, { !stop() && batch.flush() })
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

    fun affineInputSides(comparison: ExactComparison, stop: ExecutionControl): List<PartialLinearSide?>? {
        stop.charge(comparison.terms.size.toLong() + 1L)
        if (stop.pollStop()) return null
        val key = preparedTerms[comparison.ordered]?.positive
        val slot = key?.let { it.slot ?: normalized[it] }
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
        stop.charge(comparison.terms.size.toLong() + 1L)
        if (stop()) return null
        val key = preparedTerms[comparison.ordered]?.positive ?: return null
        val slot = key.slot ?: normalized[key] ?: return null
        val term = slot.term
        if (term.coefficients.size < 2) return null
        stop.charge(term.coefficients.size.toLong() + 1L)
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
        ?: definitions[slot.term.coefficients]?.also { slot.column = it }

    fun disequalitySide(comparison: ExactComparison): DerivedDisequalitySide? {
        val key = preparedTerms[comparison.ordered]?.positive ?: SmtTermKey.of(comparison.terms)
        val fixed = rootFixedColumns(key.columns)
        val slot = if (fixed.isEmpty()) {
            key.slot ?: normalized[key] ?: return null
        } else {
            SmtTermSlot(intern(key.expression(), declaredFixed + fixed))
        }
        val term = slot.term
        val column = slot.column.takeIf { it >= 0 } ?: term.coefficients.keys.singleOrNull()
            ?: definitions[term.coefficients] ?: return null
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
        return assertTerms(SmtTermKey(columns, coefficients), atom.upper, atom.threshold, atom.strict, premise)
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
        key: SmtTermKey,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): Boolean {
        val bounds = prepareBounds(key, upper, threshold, strict, premise) ?: return false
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
        key: SmtTermKey,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
        beforeDefinition: () -> Boolean = { true },
    ): LpPremisedBound? {
        val fixed = rootFixedColumns(key.columns)
        val slot = if (fixed.isEmpty()) {
            key.slot ?: normalized.getOrPut(key) { SmtTermSlot(intern(key.expression(), declaredFixed)) }
                .also { key.slot = it }
        } else {
            SmtTermSlot(intern(key.expression(), declaredFixed + fixed))
        }
        val term = slot.term
        val column = slot.column.takeIf { it >= 0 }
            ?: (definitionColumn(term.coefficients, beforeDefinition) ?: return null)
        slot.column = column
        return LpPremisedBound(
            column,
            if (term.scale.signum() < 0) !upper else upper,
            ExactLpSide(ExactLpNumber.of(term.bound(threshold)), strict),
            term.premise(premise),
        )
    }

    private fun prepareBounds(
        key: SmtTermKey,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
        beforeDefinition: () -> Boolean = { true },
    ): List<LpPremisedBound>? {
        val original = prepareBound(key, upper, threshold, strict, premise, beforeDefinition) ?: return null
        val margin = marginColumn ?: return listOf(original)
        if (!strict) return listOf(original)
        val interior = prepareBound(key.withMargin(margin, upper), upper, threshold, false, premise, beforeDefinition)
            ?: return null
        return listOf(original, interior)
    }

    private fun definitionColumn(coefficients: Map<Int, BigFraction>, beforeAppend: () -> Boolean): Int? =
        coefficients.keys.singleOrNull() ?: definitions[coefficients] ?: run {
            if (!beforeAppend()) return null
            val state = lp.state ?: return null
            val id = state.rows.lastId + 1L
            val next = state.model.numVars
            val appended = measureAssertion({ assertionCost.definitionNs += it }) {
                if (observeAssertionCost) assertionCost.definitionAppends++
                lp.append(
                    LpScopedRow(
                        id,
                        coefficients.map { it.key to ExactLpNumber.of(it.value.negated()) },
                        ExactLpNumber.of(0L),
                        ExactLpColumn(ExactLpBounds(), integral = false),
                    ),
                    scoped = false,
                )
            }
            if (!appended) return null
            appendedDefinitions[next] = coefficients
            definitions[coefficients] = next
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

    private fun intern(expression: Map<Int, BigFraction>, fixed: Map<Int, FixedSmtColumn>): NormalizedSmtTerm {
        val term = normalizeSmtTerm(expression, fixed)
        return term.copy(coefficients = canonicalTerms.getOrPut(term.coefficients) { term.coefficients })
    }

    private fun rootFixedColumns(columns: IntArray): Map<Int, FixedSmtColumn> {
        val state = lp.state ?: return emptyMap()
        if (state.depth != 0) return emptyMap()
        return measureAssertion({ assertionCost.rootFixNs += it }) {
            val fixed = findRootFixedColumns(state, columns)
            if (observeAssertionCost) {
                assertionCost.rootFixCalls++
                assertionCost.rootFixInputs += columns.size
                assertionCost.rootFixFound += fixed.size
            }
            fixed
        }
    }

    private fun findRootFixedColumns(state: LpExactState, columns: IntArray): Map<Int, FixedSmtColumn> {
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

internal data class SmtSourceAssertionCost(
    var definitionAppends: Long = 0,
    var definitionNs: Long = 0,
    var boundCalls: Long = 0,
    var boundSides: Long = 0,
    var boundNs: Long = 0,
    var rootFixCalls: Long = 0,
    var rootFixInputs: Long = 0,
    var rootFixFound: Long = 0,
    var rootFixNs: Long = 0,
    var rootBarriers: Long = 0,
    var relatedRootBarriers: Long = 0,
) {
    fun emitComparisons(before: SmtSourceAssertionCost, depth: Int, requested: Int, committed: Int, elapsed: Long) {
        println(
            "SOURCE_COMPARISON_COST depth=$depth requested=$requested committed=$committed elapsedNs=$elapsed " +
                "definitions=${definitionAppends - before.definitionAppends} " +
                "definitionNs=${definitionNs - before.definitionNs} boundCalls=${boundCalls - before.boundCalls} " +
                "boundSides=${boundSides - before.boundSides} boundNs=${boundNs - before.boundNs} " +
                "rootFixCalls=${rootFixCalls - before.rootFixCalls} rootFixInputs=${rootFixInputs - before.rootFixInputs} " +
                "rootFixFound=${rootFixFound - before.rootFixFound} rootFixNs=${rootFixNs - before.rootFixNs} " +
                "rootBarriers=${rootBarriers - before.rootBarriers} relatedRootBarriers=${relatedRootBarriers - before.relatedRootBarriers}",
        )
    }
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

    fun hasPending(column: Int): Boolean = lower.containsKey(column) || upper.containsKey(column)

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

// A term as a lookup key: columns ascending, with the hash taken once, since every theory check reasserts the same
// rows and a map-keyed lookup pays a hash probe per entry to compare.
private class SmtTermKey(val columns: IntArray, private val coefficients: List<BigFraction>) {
    constructor(row: ExactRationalInequality) : this(row.columns, row.coefficients)

    private val hash = 31 * columns.contentHashCode() + coefficients.hashCode()
    var slot: SmtTermSlot? = null
    private var upperMargin: SmtTermKey? = null
    private var lowerMargin: SmtTermKey? = null

    fun withMargin(column: Int, upper: Boolean): SmtTermKey = if (upper) {
        upperMargin ?: of(expression() + (column to BigFraction.ONE)).also { upperMargin = it }
    } else {
        lowerMargin ?: of(expression() + (column to BigFraction.MINUS_ONE)).also { lowerMargin = it }
    }

    fun expression(): Map<Int, BigFraction> = columns.indices.associate { columns[it] to coefficients[it] }

    fun valueAt(point: List<BigFraction>, arithmetic: MixedPointArithmetic): BigFraction? {
        var negative = BigFraction.ZERO
        for (index in columns.indices) {
            negative = arithmetic.subtractProduct(negative, coefficients[index], point[columns[index]]) ?: return null
        }
        return negative.negated()
    }

    override fun hashCode(): Int = hash

    override fun equals(other: Any?): Boolean = other is SmtTermKey && hash == other.hash &&
        columns.contentEquals(other.columns) && coefficients == other.coefficients

    companion object {
        fun of(expression: Map<Int, BigFraction>): SmtTermKey {
            val entries = expression.entries.sortedBy { it.key }
            return SmtTermKey(IntArray(entries.size) { entries[it].key }, entries.map { it.value })
        }
    }
}

private class SmtRowKeys(val positive: SmtTermKey, val negative: SmtTermKey) {
    constructor(comparison: ExactComparison) : this(
        SmtTermKey(comparison.ordered.row(BigFraction.ZERO, false)),
        SmtTermKey(comparison.ordered.negatedRow(BigFraction.ZERO, false)),
    )

    private val strict = ArrayList<SmtTermKey>(2)

    fun includeStrictSides(comparison: ExactComparison) {
        if (positive.columns.isEmpty()) return
        fun include(key: SmtTermKey) {
            if (key !in strict) strict += key
        }
        when (comparison.op) {
            LinearOp.LE -> if (comparison.strict) include(positive)
            LinearOp.GE -> if (comparison.strict) include(negative)
            LinearOp.NE -> if (comparison.hasReals) {
                include(positive)
                include(negative)
            }
            LinearOp.EQ -> Unit
        }
    }

    fun strictSides(): List<SmtTermKey> = strict
}

private class SmtTermSlot(val term: NormalizedSmtTerm) {
    var column: Int = -1
    var inputLower: LpBoundAssertion? = null
    var inputUpper: LpBoundAssertion? = null
    var inputSides: List<PartialLinearSide?>? = null
}

private val EMPTY_AFFINE_INPUTS: List<PartialLinearSide?> = listOf(null, null)
