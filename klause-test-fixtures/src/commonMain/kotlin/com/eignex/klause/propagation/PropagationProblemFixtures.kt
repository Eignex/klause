package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intColumns
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem

// `2x + y <= z` and `2x <= y` over x in 0..6, y in 0..12 and z in 0..24. Holding z at 7 or below makes x >= 2 a
// conflict that only the combination of both rows explains. [columns] and [factors] follow the ones above.
@InternalKlauseApi
fun doublingProblem(
    numBoolVars: Int = 0,
    z: IntDomain = IntDomain(0, 24),
    columns: Array<IntDomain> = emptyArray(),
    factors: List<Factor> = emptyList(),
) = Problem(numBoolVars, 3 + columns.size, arrayOf(IntDomain(0, 6), IntDomain(0, 12), z, *columns),
    listOf<Factor>(
        Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
    ) + factors)

@InternalKlauseApi
fun twoIntVars(): Problem = intColumns(IntDomain(0, 5), IntDomain(0, 5))
