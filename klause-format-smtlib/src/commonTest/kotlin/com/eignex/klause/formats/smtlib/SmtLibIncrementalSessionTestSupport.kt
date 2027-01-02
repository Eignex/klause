package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertEquals

internal fun solveIncrementalSnapshot(
    snapshot: SmtSessionSnapshot,
    cancellation: ExecutionControl = ExecutionControl.Never,
): SmtSessionResult {
    val problem = snapshot.parse().admit()
    val session = (problem.source.formula as AttachedSourceFormula.Session).session
    val sense = session.embeddedObjectiveSense
    val exec = session.solve(TheoryParams(cancellation = cancellation), sense != null, sense == ObjectiveSense.MAXIMIZE)
    return when (exec) {
        is OpenTheoryExecution.Satisfy -> when (val result = exec.result) {
            is OpenTheoryResult.Sat -> SmtSessionResult(
                "sat",
                problem.reconstructSessionModel(result.assignment, cancellation),
            )
            is OpenTheoryResult.Unsat -> SmtSessionResult("unsat")
            is OpenTheoryResult.Unknown -> SmtSessionResult("unknown")
        }
        is OpenTheoryExecution.Optimize -> when (val result = exec.result) {
            is OpenTheoryOptimum.Optimal -> SmtSessionResult(
                "sat", problem.reconstructSessionModel(result.assignment, cancellation),
                observations = listOf("optimizationStatus=optimal"),
            )
            is OpenTheoryOptimum.ExactOptimal -> SmtSessionResult(
                "sat", problem.reconstructSessionModel(result.assignment, cancellation),
                observations = listOf("optimizationStatus=optimal"),
            )
            is OpenTheoryOptimum.Unbounded -> SmtSessionResult(
                "sat", problem.reconstructSessionModel(result.witness, cancellation),
                objectiveValue = if (sense == ObjectiveSense.MAXIMIZE) "oo" else "(- oo)",
            )
            is OpenTheoryOptimum.Bounded -> {
                val obs = exec.evidence.limitBound?.let { limit ->
                    val bound = if (sense == ObjectiveSense.MAXIMIZE) limit.negated() else limit
                    val status = if (sense == ObjectiveSense.MAXIMIZE) "unattained-supremum" else "unattained-infimum"
                    listOf("objectiveBound=$bound", "optimizationStatus=$status")
                }.orEmpty()
                SmtSessionResult(
                    if (result.incumbent != null) "sat" else "unknown",
                    result.incumbent?.let { problem.reconstructSessionModel(it, cancellation) },
                    observations = obs,
                )
            }
            is OpenTheoryOptimum.Infeasible -> SmtSessionResult("unsat")
        }
    }
}

internal fun nativeReplies(script: String, cancellation: ExecutionControl = ExecutionControl.Never): List<String> {
    val (fallbackCalls, replies) = runSession(script, cancellation = cancellation) {
        error("snapshot fallback must not run for this script")
    }
    assertEquals(0, fallbackCalls)
    return replies
}

// The incremental path decides what it accepts here, so an `unknown` reply comes from the fallback.
internal fun repliesWithUnknownFallback(script: String): List<String> =
    runSession(script) { SmtSessionResult("unknown") }.second

internal fun runSession(
    script: String,
    handoffLimits: SmtProbeLimits = SmtProbeLimits.Handoff,
    enumerates: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
    fallback: () -> SmtSessionResult,
): Pair<Int, List<String>> {
    var fallbackCalls = 0
    val replies = ArrayList<String>()
    SmtLibSession.forSnapshots(
        handoffLimits = handoffLimits,
        solve = { snap ->
            if (snap.isIncremental) {
                solveIncrementalSnapshot(snap, cancellation)
            } else {
                fallbackCalls++
                fallback()
            }
        },
        respond = replies::add,
        cancellation = cancellation,
        persistent = true,
        enumerates = enumerates,
    ).use { it.execute(SExprReader(script)) }
    return fallbackCalls to replies
}

// Every pigeon takes a hole of its own. One decision neither refutes four in three holes nor seats three.
internal fun pigeonScript(pigeons: Int, holes: Int): String = buildString {
    appendLine("(declare-const n Int) (assert (< 0 n 9))")
    for (pigeon in 0 until pigeons) {
        for (hole in 0 until holes) appendLine("(declare-const p_${pigeon}_$hole Bool)")
        appendLine((0 until holes).joinToString(" ", "(assert (or ", "))") { "p_${pigeon}_$it" })
    }
    for (hole in 0 until holes) {
        for (first in 0 until pigeons) {
            for (second in first + 1 until pigeons) {
                appendLine("(assert (or (not p_${first}_$hole) (not p_${second}_$hole)))")
            }
        }
    }
}
