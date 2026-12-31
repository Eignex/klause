package com.eignex.klause.simplex.basis

import com.eignex.klause.InternalKlauseApi

// The caller funds ordinary source/workspace construction separately from this additional factor-copy work.
@InternalKlauseApi
interface BasisFactorCopy {
    val dimension: Int
    val entries: Long
    val additionalWork: Long

    fun create(
        columns: IntArray,
        unitRows: IntArray,
        policy: LuPivotPolicy,
        work: Long,
    ): BasisSolver?
}
