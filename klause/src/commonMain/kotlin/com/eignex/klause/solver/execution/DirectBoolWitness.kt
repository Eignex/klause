package com.eignex.klause.solver.execution

// Directly resolved pure-Boolean factor groups joined alongside projected block assignments.
internal class DirectBoolWitness(
    val factors: IntArray,
    val bools: IntArray,
    val values: BooleanArray,
)
