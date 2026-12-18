package com.eignex.klause.cli.driver

import com.eignex.klause.cli.stats.printPresolveDiagnostics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.pipeline.variablePartition
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.util.process.printErrorLine
import com.eignex.util.runtime.diagnostics.sampleHeap
import kotlin.time.Duration

// Heap figures are reported in MiB, the unit `-Xmx` is set in.
private const val MIB = 1024L * 1024L

internal fun printPresolved(
    original: Problem,
    presolved: Problem,
    stats: PresolveStats?,
    elapsed: Duration,
    loadElapsedMs: Long?,
    constructionBakeElapsed: Duration,
    emit: (String) -> Unit = ::printErrorLine,
) {
    val passes = stats?.passes.orEmpty()
    emit("presolve dry-run:")
    printPresolveDiagnostics(stats, emit)
    // A large gap between peak and retained heap points at a structure materialized and dropped.
    sampleHeap()?.let { heap ->
        val peak = heap.peakBytes?.let { "peak: ${it / MIB}MiB, " }.orEmpty()
        emit(
            "  heap retained: ${heap.retainedBytes / MIB}MiB, " +
                "$peak" +
                "committed: ${heap.committedBytes / MIB}MiB",
        )
    }
    // The bake ran either in the pipeline (stats.bakeElapsed) or while constructing the source problem;
    // only one is non-zero.
    val stepZeroBake = stats?.bakeElapsed ?: Duration.ZERO
    val bake = constructionBakeElapsed + stepZeroBake
    loadElapsedMs?.let { load ->
        emit("  parse: ${(load - constructionBakeElapsed.inWholeMilliseconds).coerceAtLeast(0)}ms")
        emit("  bake (step 0): $bake")
    }
    // A deferred bake is part of the presolve phase's elapsed time.
    emit("  elapsed: ${elapsed - stepZeroBake}")
    emit("  passes fired: ${if (passes.isEmpty()) "(none)" else passes.joinToString(", ")}")
    emit("  bool vars: ${presolved.numBoolVars}, int vars: ${presolved.numIntVars}")
    emit("  factors: ${original.factors.size} -> ${presolved.factors.size}")
    emit("  int-domain span: ${spanText(original)} -> ${spanText(presolved)}")
    emit("  open columns: ${openText(original)} -> ${openText(presolved)}")
    emit("  theory-eligible columns: ${theoryText(original)} -> ${theoryText(presolved)}")
    val before = factorHistogram(original)
    val after = factorHistogram(presolved)
    for (kind in (before.keys + after.keys).sorted()) {
        val b = before[kind] ?: 0
        val a = after[kind] ?: 0
        emit("  $kind: $b -> $a")
    }
    stats?.lpHarvest?.let { lp ->
        val dims = "relaxation ${lp.relaxationCols} cols / ${lp.relaxationRows} rows / ${lp.relaxationNnz} nnz"
        if (lp.skipped) {
            emit("  lp-harvest: skipped ($dims over the size budget)")
        } else {
            val parts = buildList {
                if (lp.rootInfeasible) add("root-infeasible")
                if (lp.boundsShaved > 0) add("shaved ${lp.boundsShaved} bound(s)")
                if (lp.objectiveLbRaised) add("raised objective lb")
                if (lp.constraintsRemoved > 0) add("removed ${lp.constraintsRemoved} redundant constraint(s)")
                if (lp.equalitiesAdded > 0) add("added ${lp.equalitiesAdded} implied equality(ies)")
            }
            emit("  lp-harvest: ${parts.joinToString(", ")} ($dims)")
        }
    }
    if (stats?.componentProofRefuted == true) emit("  presolve-component-proof: root-infeasible")
    // Asking the problem for its own `baked` would force a fresh root fixpoint on a rebuilt problem.
    if (stats?.infeasible == true) {
        emit("  INFEASIBLE: presolve proved the problem unsatisfiable")
    }
}

// Saturates at Long.MAX_VALUE on overflow or any open side.
private fun domainSpan(problem: Problem): Long {
    val bounds = problem.intBounds
    var span = 0L
    for (v in 0 until problem.numIntVars) {
        if (bounds.isOpen(v)) return Long.MAX_VALUE
        // The declared value set is what the search enumerates; a column stating bounds alone has only the hull.
        val declared = problem.intDomainOrNull(v)
        val width = if (declared != null) {
            declared.max - declared.min
        } else {
            bounds.upper(v) - bounds.lower(v)
        }
        if (width < 0L) return Long.MAX_VALUE
        span += width
        if (span < 0L) return Long.MAX_VALUE
    }
    return span
}

// A column is open when either source bound is absent, regardless of any finite search box.
private fun openText(problem: Problem): String {
    val bounds = problem.intBounds
    var open = 0
    for (v in 0 until problem.numIntVars) {
        if (bounds.isOpen(v)) open++
    }
    return "$open of ${problem.numIntVars}"
}

private fun IntBounds.isOpen(v: Int): Boolean = isOpenLower(v) || isOpenUpper(v)

// Eligible is not decidable: an all-`Linear` model reads as fully eligible yet its integers still need
// search. The actionable figure is the eligible columns with an open source side.
private fun theoryText(problem: Problem): String {
    val partition = problem.variablePartition()
    var openAndEligible = 0
    val bounds = problem.intBounds
    for (v in 0 until partition.size) {
        if (!partition.isTheoryEligible(v)) continue
        if (bounds.isOpen(v)) openAndEligible++
    }
    return "${partition.theoryEligibleCount} of ${partition.size}, $openAndEligible of them open"
}

private fun spanText(problem: Problem): String =
    domainSpan(problem).let { if (it == Long.MAX_VALUE) "unbounded" else it.toString() }

private fun factorHistogram(problem: Problem): Map<String, Int> =
    problem.factors.groupingBy { it::class.simpleName ?: "?" }.eachCount()
