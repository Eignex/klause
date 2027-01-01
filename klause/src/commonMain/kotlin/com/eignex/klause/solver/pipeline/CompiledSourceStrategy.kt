package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.CompiledSchema
import com.eignex.klause.compile.compile
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solver.plan.FiniteEngine

/** Captured schema names and typed source locations, when constructed from a schema or compilation. */
val SourceStrategy.compiledSchema: CompiledSchema?
    get() = compiledBinding?.owner as? CompiledSchema

/** Select this strategy for the original compiled source, including continuous products. */
fun BacktrackSolver.Companion.source(compiled: CompiledSchema): SourceStrategy =
    SourceStrategy(compiled.problem, FiniteEngine.BACKTRACK, compiled.asSourceBinding())

/** Compile once and select this strategy for the resulting original source. */
fun BacktrackSolver.Companion.source(schema: VariableSchema): SourceStrategy = source(schema.compile())

/** Select this strategy for the original compiled source, including continuous products. */
fun LocalSearchSolver.Companion.source(compiled: CompiledSchema): SourceStrategy =
    SourceStrategy(compiled.problem, FiniteEngine.LOCAL_SEARCH, compiled.asSourceBinding())

/** Compile once and select this strategy for the resulting original source. */
fun LocalSearchSolver.Companion.source(schema: VariableSchema): SourceStrategy = source(schema.compile())

private fun CompiledSchema.asSourceBinding(): CompiledSourceBinding =
    CompiledSourceBinding(problem, this, ::sourceObjective, ::openObjective)
