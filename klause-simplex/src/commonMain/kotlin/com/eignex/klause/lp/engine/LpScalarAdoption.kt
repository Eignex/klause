package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun interface LpScalarAdoption {
    fun commit()
}

@InternalKlauseApi
interface LpScalarAdoptionFactory {
    fun prepareScalarAdoption(
        source: LpSolver,
        previous: LpModel,
        next: LpModel,
        token: ExecutionControl,
        staging: LpComponentStaging,
    ): LpScalarAdoption? = (source as? RevisedSimplex)?.prepareScalarAdoption(previous, next, token, staging)
}
