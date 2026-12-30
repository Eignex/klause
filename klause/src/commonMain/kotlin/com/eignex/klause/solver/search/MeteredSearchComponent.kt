package com.eignex.klause.solver.search

// A search component whose native arithmetic or theory work counts toward backtrack slice budgets.
internal interface MeteredSearchComponent : SearchComponent {
    val nativeWork: Long
}
