package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.completedSearchSample
import com.eignex.klause.stats.SolveStatsSink

@InternalKlauseApi
interface BacktrackCompletion {
    val searchResource: BacktrackSearchResource? get() = null

    fun addTo(components: MutableList<SearchComponent>)

    fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample

    fun resetQuery() = Unit

    fun updateSink(sink: SolveStatsSink?) = Unit

    @InternalKlauseApi
    data object Discrete : BacktrackCompletion {
        override fun addTo(components: MutableList<SearchComponent>) = Unit

        override fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample =
            model.valueOf(completedSearchSample) ?: checkNotNull(model.valueOf(cp.assignmentKey))
    }

    // Without a continuous leaf completer, any discrete assignment leaves continuous coordinates undecided.
    @InternalKlauseApi
    data object UnsupportedReal : BacktrackCompletion {
        private val rejector = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Indeterminate
        }

        override fun addTo(components: MutableList<SearchComponent>) {
            components += rejector
        }

        override fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample =
            error("unsupported real completion never surfaces a model")
    }
}
