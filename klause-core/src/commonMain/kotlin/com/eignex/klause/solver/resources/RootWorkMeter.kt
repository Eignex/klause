package com.eignex.klause.solver.resources

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter

@InternalKlauseApi
interface RootWorkMeter : WorkMeter {
    fun admitsNativeConstruction(problem: Problem, token: ExecutionControl): Boolean = true
    fun construction(entries: Long)
    fun propagation(units: Long)
}

@InternalKlauseApi
fun Problem.rootConstructionEntries(
    factorEntries: Long = numFactors.toLong() + factors.sumOf { it.structuralKeyWeight.toLong() },
): Long = numBoolVars.toLong() + numIntVars + numRealVars + factorEntries
