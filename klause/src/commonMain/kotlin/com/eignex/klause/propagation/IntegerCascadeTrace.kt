package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit

internal class IntegerCascadeTrace(private val work: () -> Long, private val emit: (String) -> Unit) {
    private val rows = mutableMapOf<IntegerConflictRow, Int>()
    private val pins = IntArray(16)
    private var ordinal = 0
    private var firstLate: Int? = null
    private var branches = 0
    private var slices = 0
    private var recordingResumed = false
    private val resumed = ArrayList<String>()
    private var omitted = 0

    fun beginSlice() {
        recordingResumed = slices++ == 1
    }

    fun endSlice() {
        if (!recordingResumed) return
        emit("resume-size|${resumed.size}|$omitted")
        resumed.chunked(32).forEach { emit("resume-batch|" + it.joinToString("~")) }
        resumed.clear()
        recordingResumed = false
    }

    fun choice(
        state: PropagationState,
        conflict: PropagationResult.Unsat,
        parent: IntegerConflictRow,
        row: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow,
        chosen: ConflictAnalyzer.AnalysisResult.LearnedConstraint,
        sharedLevel: Int,
        late: Boolean,
    ): Int? {
        if (ordinal >= pins.size) return null
        val id = ordinal++
        if (late && firstLate == null) firstLate = id
        if (chosen === row) rows[row.row] = id
        val atoms = state.atoms
        val fallback = row.fallbackClause.literals.joinToString(",") {
            val variable = Lit.variable(it)
            val index = variable - state.problem.numBoolVars
            val sign = if (Lit.isPositive(it)) "+" else "-"
            if (index in 0 until atoms.intVar.size) {
                "$sign${atoms.intVar[index]}:${atoms.kind[index]}:${atoms.threshold[index]}"
            } else "$sign$variable"
        }
        emit("choice id=$id work=${work()} native=${state.work} level=${state.currentLevel} " +
            "nativeTarget=${row.backjumpLevel} sharedTarget=$sharedLevel rowChosen=${chosen === row} late=$late " +
            "factors=${conflict.conflictFactors.joinToString(",")} parent=${description(parent)} " +
            "row=${description(row.row)} fallback=$fallback")
        return id
    }

    fun branch(state: PropagationState, kind: String, decision: String) {
        val first = firstLate ?: return
        if (recordingResumed) {
            if (resumed.size >= 8192) {
                omitted++
                return
            }
        } else if (branches >= 64) return
        var domain = 1L
        for (box in state.intDomains) {
            domain = (domain xor box.min) * 1099511628211L
            domain = (domain xor box.max) * 1099511628211L
            domain = (domain xor box.holeCount) * 1099511628211L
            box.forEachHole { domain = (domain xor it) * 1099511628211L }
        }
        if (recordingResumed) {
            resumed.add("${resumed.size}|$kind|${work()}|${state.work}|${state.currentLevel}|${state.undoTop}|" +
                "$domain|$decision")
            return
        }
        emit("branch id=$first index=${branches++} kind=$kind work=${work()} native=${state.work} " +
            "level=${state.currentLevel} undo=${state.undoTop} domain=$domain decision=$decision")
    }

    private fun description(row: IntegerConflictRow): String =
        "${row.guard};${row.bound};" + row.variables.indices.joinToString(",") {
            "${row.variables[it]}:${row.coefficients[it]}"
        }

    fun applied(id: Int, result: PropagationResult, state: PropagationState) {
        val observation = when (result) {
            is PropagationResult.Implied -> {
                fun bounds(ids: IntArray, values: LongArray): String =
                    ids.indices.joinToString(",") { "${ids[it]}:${values[it]}" }
                "implied ints=${bounds(result.intKeys, result.intValues)} " +
                    "lower=${bounds(result.intMinKeys, result.intMinValues)} " +
                    "upper=${bounds(result.intMaxKeys, result.intMaxValues)}"
            }
            is PropagationResult.Unsat -> "conflict factors=${result.conflictFactors.joinToString(",")}"
        }
        emit("applied id=$id work=${work()} native=${state.work} level=${state.currentLevel} $observation")
    }

    fun pin(state: PropagationState, factor: Int, variable: Int, lower: Boolean, bound: Long) {
        if (rows.isEmpty() || factor !in state.baseFactorCount until state.totalFactorCount) return
        val row = (state.factorAt(factor) as? LearnedIntegerPropagator)?.row ?: return
        val id = rows[row] ?: return
        if (pins[id]++ >= 24) return
        emit("pin id=$id work=${work()} native=${state.work} level=${state.currentLevel} " +
            "factor=$factor variable=$variable lower=$lower bound=$bound")
    }

    fun incumbent(score: Double) {
        emit("incumbent work=${work()} objective=$score")
    }
}
