package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.CompiledSchema
import com.eignex.klause.compile.compile
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.theory.completion.DefaultContinuousLocalSupport

/** Select this strategy with shared source preparation and exact witness completion. */
fun BacktrackSolver.Companion.source(problem: Problem): SourceStrategy = SourceStrategy(problem, FiniteEngine.BACKTRACK)

/** Select this strategy for the original compiled source, including continuous products. */
fun BacktrackSolver.Companion.source(compiled: CompiledSchema): SourceStrategy =
    SourceStrategy(compiled.sourceBinding.originalProblem, FiniteEngine.BACKTRACK, compiled)

/** Compile once and select this strategy for the resulting original source. */
fun BacktrackSolver.Companion.source(schema: VariableSchema): SourceStrategy = source(schema.compile())

/** Select this strategy with shared source preparation and exact witness completion. */
fun LocalSearchSolver.Companion.source(problem: Problem): SourceStrategy =
    SourceStrategy(problem, FiniteEngine.LOCAL_SEARCH)

/** Select this strategy for the original compiled source, including continuous products. */
fun LocalSearchSolver.Companion.source(compiled: CompiledSchema): SourceStrategy =
    SourceStrategy(compiled.sourceBinding.originalProblem, FiniteEngine.LOCAL_SEARCH, compiled)

/** Compile once and select this strategy for the resulting original source. */
fun LocalSearchSolver.Companion.source(schema: VariableSchema): SourceStrategy = source(schema.compile())

/** Attach default LP/theory continuous completion and segment moves to this local-search solver. */
fun LocalSearchSolver.withContinuousSupport(): LocalSearchSolver =
    withContinuousSupport(DefaultContinuousLocalSupport(::TranscendentalArithmetic))
