package com.eignex.klause.bench.target

import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CorpusSelection

internal data class SelectedProblem(val suite: String, val ref: ProblemRef, val defaultPerFamily: Int? = null) {
    // The provider's own grouping, kept apart per suite.
    val family: String get() = "$suite:${ref.family ?: ref.name.substringBefore('/')}"
}

// The `collection` klause-lab files reference results under.
internal fun collectionOf(ref: ProblemRef): String = when (val s = ref.source) {
    is ProblemSource.Prepared -> "prepared"
    is ProblemSource.External -> s.collection.id
    is ProblemSource.Vendored -> s.workspaceRelPath.substringBeforeLast('/', "vendored")
}

internal object BenchSelection {
    fun select(
        candidates: List<SelectedProblem>,
        perFamily: Int?,
        seed: Long?,
        maxInstances: Int? = null,
        balanceFormats: Boolean = false,
        accept: (ProblemRef) -> Boolean = { true },
    ): List<SelectedProblem> = CorpusSelection.sample(
        candidates,
        CorpusSelection.Selection(perFamily, maxInstances, seed),
        SelectedProblem::family,
        SelectedProblem::defaultPerFamily,
        balance = if (balanceFormats) { candidate -> candidate.ref.format } else null,
        accept = { accept(it.ref) },
    )
}
