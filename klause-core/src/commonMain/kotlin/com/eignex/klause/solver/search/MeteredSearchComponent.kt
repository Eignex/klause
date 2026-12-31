package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

// A search component whose native arithmetic or theory work counts toward backtrack slice budgets.

@InternalKlauseApi
interface MeteredSearchComponent : SearchComponent {
    val nativeWork: Long
}
