package com.eignex.klause.solver.objective
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem

/** Minimise one integer variable, with coefficients sized to this problem. */
fun Problem.minimizeInt(intVar: Int): LinearObjective =
    LinearObjective(intCoefficients = unitCoefficients("intVar", intVar, numIntVars, 1L))

/** Maximise one integer variable as a -1 coefficient, since optimizers minimise. */
fun Problem.maximizeInt(intVar: Int): LinearObjective =
    LinearObjective(intCoefficients = unitCoefficients("intVar", intVar, numIntVars, -1L))

@InternalKlauseApi
fun Problem.minimizeBool(boolVar: Int): LinearObjective =
    LinearObjective(boolWeights = unitCoefficients("boolVar", boolVar, numBoolVars, 1L))

@InternalKlauseApi
fun Problem.maximizeBool(boolVar: Int): LinearObjective =
    LinearObjective(boolWeights = unitCoefficients("boolVar", boolVar, numBoolVars, -1L))

private fun unitCoefficients(kind: String, variable: Int, count: Int, coefficient: Long): LongArray {
    require(variable in 0 until count) { "$kind $variable out of [0, $count)" }
    return LongArray(count).also { it[variable] = coefficient }
}
