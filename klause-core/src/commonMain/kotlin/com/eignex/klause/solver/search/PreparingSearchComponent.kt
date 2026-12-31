package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
interface PreparingSearchComponent : SearchComponent {
    fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?>
}
