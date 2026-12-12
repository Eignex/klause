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
    private val firstSlice = ArrayList<String>()
    private var firstOmitted = 0
    private var lastBounds: LongArray? = null
    private var matchedPinAttempt = false
    private var visitedPin = false
    private var subtreeRow: LearnedIntegerPropagator? = null
    private var scopeUndoFloor = -1
    private var sawPostScopeFire = false
    private val suspendSubtree = false

    fun observesSelector(): Boolean = slices == 1 && firstLate != null

    fun selector(state: PropagationState, detail: String) {
        if (observesSelector()) recordFirst(state, "selector", detail)
    }

    fun observeNode(): Boolean = observesSelector() && work() in 2055L..2082L

    fun node(state: PropagationState, detail: String) {
        if (observeNode()) recordFirst(state, "node", detail)
    }

    fun skipSelectedPin(state: PropagationState, variable: Int, bound: Long): Boolean {
        if (!matchedPinAttempt || visitedPin || !observesSelector() || variable != 251 || bound != 1L ||
            work() != 2067L || state.currentLevel != 19 || state.currentFactor != 168 ||
            state.intDomains[variable].min != 0L || state.intDomains[variable].max != 1L
        ) return false
        val factor = state.factorAt(state.currentFactor) as? LearnedIntegerPropagator ?: return false
        val selected = firstLate ?: return false
        if (rows[factor.row] != selected) return false
        visitedPin = true
        val skip = true
        recordFirst(state, "pin-intervention", "factor=168 variable=251 lower=true bound=1 skip=$skip")
        if (state.undoTop == 30 && undoIsAnchor(state)) {
            subtreeRow = factor
            scopeUndoFloor = state.undoTop
            recordFirst(state, "scope-open", "factor=168 variable=247 lower=1 undoFloor=$scopeUndoFloor")
        }
        return skip
    }

    private fun undoIsAnchor(state: PropagationState): Boolean =
        !state.undoIsBoolAt(state.undoTop - 1) && state.undoVarAt(state.undoTop - 1) == 247 &&
            state.intDomains[247].min == 1L

    fun skipSelectedSubtreeFire(state: PropagationState, factor: LearnedIntegerPropagator, factorId: Int): Boolean {
        if (subtreeRow !== factor) return false
        if (scopeUndoFloor >= 0) {
            check(state.undoTop >= scopeUndoFloor && state.intDomains[247].min == 1L)
            recordFirst(state, "scope-fire", "factor=$factorId undoFloor=$scopeUndoFloor skip=$suspendSubtree")
            return suspendSubtree
        }
        if (!sawPostScopeFire) {
            sawPostScopeFire = true
            recordFirst(state, "scope-resume", "factor=$factorId")
        }
        return false
    }

    fun subtreeRestored(state: PropagationState) {
        if (scopeUndoFloor < 0 || state.undoTop >= scopeUndoFloor && state.intDomains[247].min == 1L) return
        recordFirst(state, "scope-exit", "factor=168 undoFloor=$scopeUndoFloor")
        scopeUndoFloor = -1
    }

    fun beginSlice() {
        recordingResumed = slices++ == 1
    }

    fun endSlice() {
        if (slices == 1) {
            emit("first-size|${firstSlice.size}|$firstOmitted")
            firstSlice.chunked(24).forEach { emit("first-batch|" + it.joinToString("~")) }
            firstSlice.clear()
            lastBounds = null
        }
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
        recordFirst(state, kind, decision)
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

    fun firstConflict(state: PropagationState, kind: String, detail: String) {
        if (firstLate != null) recordFirst(state, kind, detail)
    }

    private fun recordFirst(state: PropagationState, kind: String, detail: String) {
        if (slices != 1) return
        if (firstSlice.size >= 16384) {
            firstOmitted++
            return
        }
        val previous = lastBounds
        val bounds = previous ?: LongArray(state.intDomains.size * 2).also { lastBounds = it }
        var domain = 1L
        val changes = buildString {
            for ((variable, box) in state.intDomains.withIndex()) {
                domain = (domain xor box.min) * 1099511628211L
                domain = (domain xor box.max) * 1099511628211L
                domain = (domain xor box.holeCount) * 1099511628211L
                box.forEachHole { domain = (domain xor it) * 1099511628211L }
                val index = variable * 2
                if (previous != null && bounds[index] == box.min && bounds[index + 1] == box.max) continue
                bounds[index] = box.min
                bounds[index + 1] = box.max
                if (isNotEmpty()) append(',')
                append("$variable:${box.min}:${box.max}")
            }
        }
        firstSlice.add("${firstSlice.size}|$kind|${work()}|${state.work}|${state.currentLevel}|${state.undoTop}|" +
            "$domain|$changes|$detail")
        if (kind == "attempt") matchedPinAttempt = work() == 2066L && state.currentLevel == 0 &&
            state.undoTop == 29 && domain == -679063690082841348L &&
            detail == "IntAtLeast(variable=247, lower=1)"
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
        if (firstLate != null) recordFirst(state, "applied", "id=$id $observation")
    }

    fun pin(state: PropagationState, factor: Int, variable: Int, lower: Boolean, bound: Long) {
        if (rows.isEmpty() || factor !in state.baseFactorCount until state.totalFactorCount) return
        val row = (state.factorAt(factor) as? LearnedIntegerPropagator)?.row ?: return
        val id = rows[row] ?: return
        if (id == firstLate) recordFirst(state, "pin", "factor=$factor variable=$variable lower=$lower bound=$bound")
        if (pins[id]++ >= 24) return
        emit("pin id=$id work=${work()} native=${state.work} level=${state.currentLevel} " +
            "factor=$factor variable=$variable lower=$lower bound=$bound")
    }

    fun incumbent(score: Double) {
        emit("incumbent work=${work()} objective=$score")
    }
}
