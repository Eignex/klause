package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
enum class SimplexPhase { DUAL, BOXED_DUAL, PRIMAL_FEASIBILITY, PRIMAL_OBJECTIVE }

@InternalKlauseApi
data class SimplexProgressSample(val phase: SimplexPhase, val violatedBasics: Int)

@InternalKlauseApi
class SimplexProgressTrace {
    private val iterations = mutableMapOf<SimplexPhase, Int>()
    val samples = mutableListOf<SimplexProgressSample>()

    fun iteration(phase: SimplexPhase): Boolean {
        val count = iterations.getOrElse(phase) { 0 }
        iterations[phase] = count + 1
        return count % 16 == 0 && samples.size < 256
    }
}
