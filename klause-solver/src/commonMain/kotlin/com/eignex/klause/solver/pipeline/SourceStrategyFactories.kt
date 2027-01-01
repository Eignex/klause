package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.theory.completion.DefaultContinuousLocalSupport

/** Select this strategy with shared source preparation and exact witness completion. */
fun BacktrackSolver.Companion.source(problem: Problem): SourceStrategy = SourceStrategy(problem, FiniteEngine.BACKTRACK)

/** Select this strategy with shared source preparation and exact witness completion. */
fun LocalSearchSolver.Companion.source(problem: Problem): SourceStrategy =
    SourceStrategy(problem, FiniteEngine.LOCAL_SEARCH)

/** Attach default LP/theory continuous completion and segment moves to this local-search solver. */
fun LocalSearchSolver.withContinuousSupport(): LocalSearchSolver =
    withContinuousSupport(DefaultContinuousLocalSupport(::TranscendentalArithmetic))
