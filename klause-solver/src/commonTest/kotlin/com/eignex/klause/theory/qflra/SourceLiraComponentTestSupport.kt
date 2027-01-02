package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchModelKey
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchTheoryAtom
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.linearTheoryModel
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertIs
import kotlin.test.assertNotNull

// This factor with its linear form replaced; everything else stays with the receiver.
internal fun Factor.withLinearForm(form: LinearForm): Factor = object : Factor by this {
    override val linearForm: LinearForm = form
}

internal fun Factor.withRows(vararg rows: LinearRow): Factor =
    withLinearForm(LinearForm.Conjunction(rows.asList()))

// A session that registers no source atoms and accepted its root.
internal fun sessionWithoutAtoms(component: SearchComponent): SearchSession {
    val session = SearchSession(listOf(component))
    assertIs<ComponentResult.Consistent>(session.initialize())
    return session
}

// The branch on the sum of the first `columns` integer columns at `value`.
internal fun SearchContext.integerSplit(value: BigFraction = BigFraction.ZERO, columns: Int = 1): SearchTheoryAtom {
    val terms = List(columns) { SourceBoundTerm(SearchIntValue(it), BigFraction.ONE) }
    return assertNotNull(SourceBoundAtom.integerSplit(this, terms, value))
}

// The branch on the first real column at `threshold`.
internal fun SearchContext.realSplit(
    threshold: BigFraction = BigFraction.ZERO,
    strict: Boolean = false,
): SearchTheoryAtom {
    val terms = listOf(SourceBoundTerm(SearchRealValue(0), BigFraction.ONE))
    return assertNotNull(SourceBoundAtom.rationalSplit(this, terms, threshold, strict))
}

private val sourceAssignment = SearchModelKey(ExactLiraAssignment::class)

// Where a component from [sourceComponent] puts its assignment in a session's model.
@Suppress("UnusedReceiverParameter")
internal val SourceLiraComponent.assignmentKey: SearchModelKey<ExactLiraAssignment> get() = sourceAssignment

// The model as the linear route hands it over, with one-way guards stated as rows.
private fun encoded(model: Problem): Problem =
    assertNotNull(model.selectedEncoderProjections().linearTheoryModel(EncodingTarget.LINEAR))

internal fun sourceComponent(model: Problem): SourceLiraComponent =
    assertNotNull(prepareExactLiraSource(encoded(model), ExecutionControl.Never)).open { assignment, values ->
        values.contribute(sourceAssignment, assignment)
    }
