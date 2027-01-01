package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

@InternalKlauseApi
class MatrixBinarySubResult(
    val changed: Boolean,
    val substitutedColumns: Int,
    val interrupted: Boolean,
    val preservesRootFixpoint: Boolean = false,
)

// Substitutes each `{0, 1}` integer column with a Boolean literal, so its rows become `Clause`,
// `Cardinality` or `PseudoBoolean`. The gain is the lane: conflict analysis learns only from those
// propagators, so as `Linear` rows the model gets no division-based learning, clique merging or
// coefficient strengthening over literals.
// The column is substituted outright rather than channelled: a reified `x = 1 ⟺ b` per column would add a
// factor each, and comparison-clause folding consumes single-variable indicators, stranding them.
// A column qualifies only when every factor mentioning it is an integer-core non-`≠` `Linear` whose
// positive-weight normalisation fits `Long` and whose columns all qualify (a fixpoint), or a
// single-variable reified relation whose truth differs at 0 and 1, which becomes the literal itself.
// Objective columns stay protected unless their costs move exactly onto Boolean literals.
// The substituted column is pinned to 0 so search never branches on it; that keeps the transform a
// bijection on solutions, so it needs no solution-set-sensitivity gate.
@InternalKlauseApi
object BinaryColumnSubstitution {

    // Substitutes eligible {0, 1} integer columns into Boolean literals directly on PresolveMatrix,
    // growing Boolean columns in place, pinning substituted integer columns to 0, updating matrix.objective
    // when its costs move onto literals, and pushing RebuildStep.IntegerFromLiteral onto matrix rebuilds.
    fun substituteOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixBinarySubResult {
        if (matrix.infeasible || matrix.numIntVars == 0) {
            return MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = false)
        }
        val interrupted = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
        if (control()) return interrupted
        val sourceBoolVars = matrix.numBoolVars
        val slotCountBeforeObjective = matrix.slotCount
        val pinsBefore = matrix.columns.newBoolPinCount
        val outcome = matrix.runTransaction(control) {
            val currentObjective = matrix.objective
            val objectiveChanged = if (currentObjective == null) false else {
                moveObjectiveOntoLiterals(matrix, currentObjective, control) ?: return@runTransaction null
            }
            val protected = if (objectiveChanged) emptySet() else objectiveIntVars
            if (control() || (!objectiveChanged && matrix.numBoolVars > sourceBoolVars)) return@runTransaction null

            fun objectiveOnly(): MatrixBinarySubResult {
                if (objectiveChanged && matrix.numBoolVars > sourceBoolVars) {
                    matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
                }
                val noNewLiveSlots = (slotCountBeforeObjective until matrix.slotCount).none { matrix.isLive(it) }
                return MatrixBinarySubResult(
                    changed = objectiveChanged,
                    substitutedColumns = 0,
                    interrupted = false,
                    preservesRootFixpoint = noNewLiveSlots &&
                        matrix.columns.newBoolPinCount == pinsBefore &&
                        !matrix.infeasible,
                )
            }

            val elig = eligibilityOnMatrix(matrix, protected, control)
            if (elig == null) {
                if (control()) return@runTransaction null
                return@runTransaction objectiveOnly()
            }

            val numInts = matrix.numIntVars
            val slotCountBefore = matrix.slotCount
            val valueLiterals = IntArray(numInts) { Lit.NONE }
            for (slot in 0 until slotCountBefore) {
                control.charge(1L)
                if ((slot and 63) == 0 && control()) return@runTransaction null
                val ch = elig.channels[slot]
                if (ch == Lit.NONE) continue
                val row = matrix.rowOrNull(slot) ?: continue
                val v = Term.intVar(row.refs[0])
                if (elig.substitutable[v] && valueLiterals[v] == Lit.NONE) valueLiterals[v] = ch
            }
            val columns = IntArrayList()
            var fresh = 0
            for (v in 0 until numInts) {
                control.charge(1L)
                if ((v and 63) == 0 && control()) return@runTransaction null
                if (!elig.substitutable[v] || matrix.occurrences.intDegree(v) == 0) continue
                if (valueLiterals[v] == Lit.NONE) {
                    valueLiterals[v] = Lit.make(matrix.numBoolVars + fresh++, true)
                }
                columns.add(v)
            }
            if (columns.isEmpty()) return@runTransaction objectiveOnly()
            if (!matrix.tryAppendBoolColumns(fresh, control)) return@runTransaction null

            var preservesRootFixpoint = true
            for (slot in 0 until slotCountBefore) {
                control.charge(1L)
                if ((slot and 63) == 0 && control()) return@runTransaction null
                if (!elig.rewritable[slot] || !matrix.isLive(slot)) continue
                val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow
                if (row == null) {
                    val factor = matrix.factorOrNull(slot) as? Linear ?: continue
                    if (factor.vars.any { valueLiterals[it] == Lit.NONE }) continue
                    preservesRootFixpoint = false
                    val wasImplied = matrix.isImplied(slot)
                    matrix.tombstone(slot, control)
                    if (!ingestLowered(matrix, lowerImpliedLinear(factor, valueLiterals), wasImplied, control)) {
                        return@runTransaction null
                    }
                    continue
                }
                var allMapped = true
                for (k in 0 until row.size) {
                    if (valueLiterals[Term.intVar(row.refs[k])] == Lit.NONE) {
                        allMapped = false
                        break
                    }
                }
                if (!allMapped) continue
                val wasImplied = matrix.isImplied(slot)
                val ch = elig.channels[slot]
                matrix.tombstone(slot, control)
                if (ch != Lit.NONE) {
                    val value = valueLiterals[Term.intVar(row.refs[0])]
                    if (slot < slotCountBeforeObjective || ch != value) preservesRootFixpoint = false
                    if (ch != value) {
                        matrix.addFactor(
                            Clause(intArrayOf(Lit.negate(ch), value)),
                            implied = wasImplied,
                            control = control,
                        )
                        matrix.addFactor(
                            Clause(intArrayOf(ch, Lit.negate(value))),
                            implied = wasImplied,
                            control = control,
                        )
                    }
                } else {
                    val lowered = lowerMatrixRow(row, valueLiterals)
                    if (preservesRootFixpoint && !lowered.all(::isQuiescentOverFreshBools)) {
                        preservesRootFixpoint = false
                    }
                    if (!ingestLowered(matrix, lowered, wasImplied, control)) {
                        return@runTransaction null
                    }
                }
            }

            for (k in 0 until columns.size) {
                val v = columns[k]
                if (Lit.variable(valueLiterals[v]) < sourceBoolVars) preservesRootFixpoint = false
                matrix.tightenIntLower(v, 0L, control)
                matrix.tightenIntUpper(v, 0L, control)
            }
            if (preservesRootFixpoint) {
                for (slot in slotCountBeforeObjective until slotCountBefore) {
                    if (matrix.isLive(slot)) {
                        preservesRootFixpoint = false
                        break
                    }
                }
                if (matrix.columns.newBoolPinCount != pinsBefore || matrix.infeasible) {
                    preservesRootFixpoint = false
                }
            }
            matrix.objective?.let { obj ->
                finalizeSubstitutedObjective(matrix, obj)?.let(matrix::setObjective)
            }
            val steps = List(columns.size) { k ->
                val v = columns[k]
                RebuildStep.IntegerFromLiteral(v, valueLiterals[v])
            }
            matrix.pushRebuild(SourceRebuilds(steps, sourceBoolVars = sourceBoolVars))
            MatrixBinarySubResult(
                changed = true,
                substitutedColumns = columns.size,
                interrupted = false,
                preservesRootFixpoint = preservesRootFixpoint,
            )
        }
        return outcome ?: interrupted
    }

    private fun finalizeSubstitutedObjective(
        matrix: PresolveMatrix,
        objective: LinearObjective,
    ): LinearObjective? {
        val resized = if (objective.boolWeightValues.size < matrix.numBoolVars) {
            objective.copy(boolWeights = objective.boolWeightValues.copyOf(matrix.numBoolVars))
        } else {
            objective
        }
        val updated = if (resized.binaryIntegerSource == null &&
            matrix.numRealVars == 0 &&
            resized.realCoefficientValues.none { it != 0.0 } &&
            resized.intCoefficientValues.none { it != 0L } &&
            resized.boolWeightValues.none { it != 0L }
        ) {
            (if (resized === objective) resized.copy() else resized)
                .captureBinaryIntegerView(matrix.source, objective)
        } else {
            resized
        }
        return updated.takeIf { it !== objective }
    }

    private fun ingestLowered(
        matrix: PresolveMatrix,
        lowered: List<Factor>,
        implied: Boolean,
        control: ExecutionControl,
    ): Boolean {
        for (factor in lowered) {
            PresolveMatrixCodec.ingestFactor(
                matrix = matrix,
                factor = factor,
                isImplied = implied,
                scan = control,
                foldSingleVar = false,
                markAsModified = true,
            ) {
                return false
            }
        }
        return true
    }

    fun substitutableColumnsOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        control: ExecutionControl = ExecutionControl.Never,
    ): BooleanArray? = eligibilityOnMatrix(matrix, objectiveIntVars, control)?.substitutable

    private class MatrixEligibility(
        val substitutable: BooleanArray,
        val rewritable: BooleanArray,
        val channels: IntArray,
    )

    private fun eligibilityOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        control: ExecutionControl,
    ): MatrixEligibility? {
        val scan = ScanMeter(control)
        try {
            val numInts = matrix.numIntVars
            val columns = matrix.columns
            val substitutable = BooleanArray(numInts)
            var anySubstitutable = false
            for (v in 0 until numInts) {
                if (!scan.visit(1L)) return null
                if (columns.isIntBinary(v) && v !in objectiveIntVars) {
                    substitutable[v] = true
                    anySubstitutable = true
                }
            }
            if (!anySubstitutable) return null

            val slotCount = matrix.slotCount
            val rewritable = BooleanArray(slotCount)
            val channels = IntArray(slotCount) { Lit.NONE }
            val pending = IntArrayList()

            fun disqualify(v: Int) {
                if (!substitutable[v]) return
                substitutable[v] = false
                pending.add(v)
            }

            fun disqualifyRow(row: MatrixRow) {
                for (k in 0 until row.size) {
                    val ref = row.refs[k]
                    if (Term.isInt(ref)) disqualify(Term.intVar(ref))
                }
            }

            for (slot in 0 until slotCount) {
                if (!scan.visit(1L)) return null
                if (!matrix.isLive(slot)) continue
                if (matrix.isNonLinear(slot)) {
                    val f = matrix.factorOrNull(slot) ?: continue
                    if (f is Linear && isRewritableImpliedLinear(f) && f.vars.all { substitutable[it] }) {
                        if (f.vars.isNotEmpty() && !scan.visit(f.vars.size.toLong())) return null
                        rewritable[slot] = true
                        continue
                    }
                    val intVars = f.intVars
                    if (intVars.isNotEmpty() && !scan.visit(intVars.size.toLong())) return null
                    for (v in intVars) disqualify(v)
                    continue
                }
                val row = matrix.rowOrNull(slot) ?: continue
                if (!row.hasInts) continue
                if (row.size > 0 && !scan.visit(row.size.toLong())) return null
                val ch = binaryChannelLiteral(row)
                if (ch != Lit.NONE) {
                    val v = Term.intVar(row.refs[0])
                    if (substitutable[v]) {
                        channels[slot] = ch
                        rewritable[slot] = true
                    } else {
                        disqualify(v)
                    }
                    continue
                }
                if (isRewritableMatrixRow(row) && allIntRefsSubstitutable(row, substitutable)) {
                    rewritable[slot] = true
                } else {
                    disqualifyRow(row)
                }
            }

            while (!pending.isEmpty()) {
                if (!scan.visit(1L)) return null
                val v = pending.last()
                pending.truncateTo(pending.size - 1)
                matrix.occurrences.forEachIntSlot(v, matrix, control) { slot ->
                    if (slot < slotCount && rewritable[slot]) {
                        rewritable[slot] = false
                        val row = matrix.rowOrNull(slot)
                        if (row != null) {
                            disqualifyRow(row)
                        } else {
                            val factor = matrix.factorOrNull(slot)
                            if (factor is Linear) {
                                for (iv in factor.vars) disqualify(iv)
                            }
                        }
                    }
                    true
                }
            }
            return MatrixEligibility(substitutable, rewritable, channels)
        } finally {
            scan.flush()
            if (scan.stopped) control()
        }
    }

    private fun allIntRefsSubstitutable(row: MatrixRow, substitutable: BooleanArray): Boolean {
        for (k in 0 until row.size) {
            val ref = row.refs[k]
            if (Term.isInt(ref) && !substitutable[Term.intVar(ref)]) return false
        }
        return true
    }

    internal fun binaryChannelLiteral(row: MatrixRow): Int {
        if (row !is MatrixRow.LongRow || row.isUnconditional || !row.isIntOnly || row.size != 1) return Lit.NONE
        if (!row.hasPlainSides) return Lit.NONE
        val relation = row.relation ?: return Lit.NONE
        val bound = if (relation == LinearOp.LE) row.upper else row.lower
        return channelLiteral(row.activator, relation, row.coeffs[0], bound)
    }

    private fun isRewritableImpliedLinear(factor: Linear): Boolean {
        if (!factor.isImpliedIntegerRow) return false
        val c = factor.integerConstants ?: return false
        if (factor.vars.size <= 1) return true
        return when (factor.op) {
            LinearOp.LE -> normalizedSideBound(c.coeffs, c.bound, flip = true) != null
            LinearOp.GE -> normalizedSideBound(c.coeffs, c.bound, flip = false) != null
            LinearOp.EQ -> normalizedSideBound(c.coeffs, c.bound, flip = false) != null &&
                normalizedSideBound(c.coeffs, c.bound, flip = true) != null
            LinearOp.NE -> false
        }
    }

    private fun lowerImpliedLinear(factor: Linear, valueLiterals: IntArray): List<Factor> {
        val c = factor.integerConstants ?: return emptyList()
        val guard = factor.activatorLit
        val negGuard = Lit.negate(guard)
        if (factor.vars.isEmpty()) {
            val holds = factor.op.holds(0L, c.bound)
            return if (holds) emptyList() else listOf(Clause(intArrayOf(negGuard)))
        }
        if (factor.vars.size == 1) {
            val holdsZero = factor.op.holds(0L, c.bound)
            val holdsOne = factor.op.holds(c.coeff(0), c.bound)
            if (holdsZero && holdsOne) return emptyList()
            if (!holdsZero && !holdsOne) return listOf(Clause(intArrayOf(negGuard)))
            val lit = valueLiterals[factor.vars[0]]
            val req = if (holdsOne) lit else Lit.negate(lit)
            return when (req) {
                guard -> emptyList()
                negGuard -> listOf(Clause(intArrayOf(negGuard)))
                else -> listOf(Clause(intArrayOf(negGuard, req)))
            }
        }
        return when (factor.op) {
            LinearOp.LE -> lowerImpliedSide(factor.vars, c.coeffs, c.bound, flip = true, guard, valueLiterals)
            LinearOp.GE -> lowerImpliedSide(factor.vars, c.coeffs, c.bound, flip = false, guard, valueLiterals)
            LinearOp.EQ -> lowerImpliedSide(factor.vars, c.coeffs, c.bound, flip = false, guard, valueLiterals) +
                lowerImpliedSide(factor.vars, c.coeffs, c.bound, flip = true, guard, valueLiterals)
            LinearOp.NE -> emptyList()
        }
    }

    // Appends one row term as a positive weight, negating the literal of a term whose sign is negative.
    private fun addLiteralTerm(
        coeff: Long,
        value: Int,
        flip: Boolean,
        weights: LongArrayList,
        literals: IntArrayList,
    ) {
        val a = if (flip) -coeff else coeff
        if (a == 0L) return
        weights.add(if (a < 0L) -a else a)
        literals.add(if (a > 0L) value else Lit.negate(value))
    }

    private fun lowerImpliedSide(
        vars: IntArray,
        coeffs: LongArray,
        rhs: Long,
        flip: Boolean,
        guard: Int,
        valueLiterals: IntArray,
    ): List<Factor> {
        val bound = normalizedSideBound(coeffs, rhs, flip) ?: return emptyList()
        if (bound <= 0L) return emptyList()
        val negGuard = Lit.negate(guard)
        val weights = LongArrayList(vars.size + 1)
        val literals = IntArrayList(vars.size + 1)
        for (i in vars.indices) addLiteralTerm(coeffs[i], valueLiterals[vars[i]], flip, weights, literals)
        if (literals.isEmpty()) return listOf(Clause(intArrayOf(negGuard)))
        var unit = true
        for (i in 0 until weights.size) {
            if (weights[i] != 1L) {
                unit = false
                break
            }
        }
        if (unit && bound == 1L) {
            var hasNegGuard = false
            for (i in 0 until literals.size) {
                if (literals[i] == guard) return emptyList()
                if (literals[i] == negGuard) hasNegGuard = true
            }
            if (!hasNegGuard) literals.add(negGuard)
            return listOf(Clause(literals.toIntArray()))
        }
        weights.add(bound)
        literals.add(negGuard)
        return listOf(PseudoBoolean(weights.toLongArray(), literals.toIntArray(), PbOp.GE, bound))
    }

    private fun isRewritableMatrixRow(row: MatrixRow): Boolean {
        if (row !is MatrixRow.LongRow || !row.isUnconditional || !row.isIntOnly || row.excluded || row.size == 0 ||
            !row.hasPlainSides
        ) {
            return false
        }
        if (row.hasLower && normalizedSideBound(row.coeffs, row.lower, flip = false) == null) return false
        if (row.hasUpper && normalizedSideBound(row.coeffs, row.upper, flip = true) == null) return false
        return row.hasLower || row.hasUpper
    }

    private fun normalizedSideBound(coeffs: LongArray, rhs: Long, flip: Boolean): Long? {
        var bound = if (flip) negateOrNull(rhs) ?: return null else rhs
        for (i in coeffs.indices) {
            val a = if (flip) negateOrNull(coeffs[i]) ?: return null else coeffs[i]
            if (a < 0L) bound = addExactOrNull(bound, negateOrNull(a) ?: return null) ?: return null
        }
        return bound
    }

    private fun lowerMatrixRow(row: MatrixRow.LongRow, valueLiterals: IntArray): List<Factor> {
        if (row.hasLower && row.hasUpper && row.lower == row.upper) {
            val bound = normalizedSideBound(row.coeffs, row.lower, flip = false) ?: return emptyList()
            return lowerSide(row.refs, row.coeffs, LinearOp.EQ, bound, valueLiterals)
        }
        val out = ArrayList<Factor>(2)
        if (row.hasLower) {
            val bound = normalizedSideBound(row.coeffs, row.lower, flip = false)
            if (bound != null) out.addAll(lowerSide(row.refs, row.coeffs, LinearOp.GE, bound, valueLiterals))
        }
        if (row.hasUpper) {
            val bound = normalizedSideBound(row.coeffs, row.upper, flip = true)
            if (bound != null) out.addAll(lowerSide(row.refs, row.coeffs, LinearOp.LE, bound, valueLiterals))
        }
        return out
    }

    private fun lowerSide(
        refs: IntArray,
        coeffs: LongArray,
        op: LinearOp,
        bound: Long,
        valueLiterals: IntArray,
    ): List<Factor> {
        val flip = op == LinearOp.LE
        val weights = LongArrayList(refs.size)
        val literals = IntArrayList(refs.size)
        for (i in refs.indices) {
            addLiteralTerm(coeffs[i], valueLiterals[Term.intVar(refs[i])], flip, weights, literals)
        }
        if (literals.isEmpty()) return emptyList()
        val lits = literals.toIntArray()
        val ws = weights.toLongArray()
        val n = lits.size
        val unit = ws.all { it == 1L }
        return when {
            op == LinearOp.EQ -> when {
                unit && bound in 0..n.toLong() -> listOf(Cardinality(lits, bound.toInt(), bound.toInt()))
                else -> listOf(PseudoBoolean(ws, lits, PbOp.EQ, bound))
            }
            bound <= 0L -> emptyList()
            unit && bound == 1L -> listOf(Clause(lits))
            unit && bound == n - 1L -> listOf(Cardinality(IntArray(n) { Lit.negate(lits[it]) }, 0, 1))
            unit && bound <= n.toLong() -> listOf(Cardinality(lits, bound.toInt(), n))
            else -> listOf(PseudoBoolean(ws, lits, PbOp.GE, bound))
        }
    }

    // Moves every integer cost of the objective onto Boolean literals and the constant, or leaves the objective
    // unchanged when some cost sits on a column that is not {0, 1}. Null aborts an unfunded growth.
    private fun moveObjectiveOntoLiterals(
        matrix: PresolveMatrix,
        objective: LinearObjective,
        control: ExecutionControl,
    ): Boolean? {
        val columns = matrix.columns
        if (matrix.numRealVars > 0 ||
            objective.realCoefficientValues.any { it != 0.0 } ||
            objective.boolWeightValues.size > matrix.numBoolVars ||
            objective.intCoefficientValues.none { it != 0L }
        ) return false
        val scan = ScanMeter(control)
        try {
            for (v in objective.intCoefficientValues.indices) {
                if (!scan.visit(1L)) return false
                if (objective.intCoefficientValues[v] == 0L) continue
                if (v >= matrix.numIntVars) return false
                if (!columns.isIntClosed(v) || columns.intLower(v) < 0L || columns.intUpper(v) > 1L) return false
            }
            val literals = IntArray(matrix.numIntVars) { Lit.NONE }
            for (slot in 0 until matrix.slotCount) {
                if (!scan.visit(1L)) return false
                val row = matrix.rowOrNull(slot) ?: continue
                val ch = binaryChannelLiteral(row)
                if (ch != Lit.NONE) literals[Term.intVar(row.refs[0])] = ch
            }
            val weights = MutableList(matrix.numBoolVars) { bigIntOf(objective.boolWeightValues.getOrElse(it) { 0L }) }
            val channels = IntArrayList()
            var constant = bigIntOf(objective.constant)
            for (v in objective.intCoefficientValues.indices) {
                if (!scan.visit(1L)) return false
                val rawCoeff = objective.intCoefficientValues[v]
                if (rawCoeff == 0L) continue
                val coefficient = bigIntOf(rawCoeff)
                if (columns.intUpper(v) == 0L) continue
                val shifted = constant + coefficient
                if (columns.intLower(v) == 1L && shifted.fitsLong()) {
                    constant = shifted
                    continue
                }
                val literal = literals[v]
                val id = if (literal == Lit.NONE) -1 else Lit.variable(literal)
                val positive = literal != Lit.NONE && Lit.isPositive(literal)
                val merged = when {
                    id < 0 -> coefficient
                    positive -> weights[id] + coefficient
                    else -> weights[id] - coefficient
                }
                if (id >= 0 && merged.fitsLong() && (positive || shifted.fitsLong())) {
                    weights[id] = merged
                    if (!positive) constant = shifted
                } else {
                    channels.add(v)
                    weights.add(coefficient)
                }
            }
            if (!scan.check()) return null
            val start = matrix.numBoolVars
            if (!matrix.tryAppendBoolColumns(channels.size, control)) return null
            for (i in 0 until channels.size) {
                if (!scan.visit(1L)) return null
                val channel = Linear.reified(
                    Lit.make(start + i, true), longArrayOf(1), intArrayOf(channels[i]), LinearOp.EQ, 1,
                )
                matrix.addRow(
                    row = PresolveMatrixCodec.rowFromLinear(channel),
                    origin = channel,
                    foldSingleVar = false,
                    control = control,
                )
            }
            if (!scan.check()) return null
            val projected = objective.copy(
                boolWeights = LongArray(weights.size) { weights[it].toLongExact() },
                intCoefficients = LongArray(objective.intCoefficientValues.size),
                constant = constant.toLongExact(),
            ).captureBinaryIntegerView(matrix.source, objective)
            for (b in 0 until matrix.numBoolVars) {
                matrix.markInitialBoolPinConsumed(b)
            }
            matrix.setObjective(projected)
            return true
        } finally {
            scan.flush()
            if (scan.stopped) control()
        }
    }

    // Whether a lowered factor over distinct unfixed fresh Booleans is already quiescent at level 0.
    private fun isQuiescentOverFreshBools(factor: Factor): Boolean = when (factor) {
        is Clause -> factor.tautological || (factor.literals.size >= 2 && factor.literals.size == factor.boolVars.size)
        is Cardinality -> !factor.hasRepeatedLiterals &&
            factor.distinctLiterals.size == factor.boolVars.size &&
            factor.min < factor.literalCount &&
            factor.max > 0
        is PseudoBoolean -> isQuiescentPseudoBoolean(factor)
        else -> false
    }

    private fun isQuiescentPseudoBoolean(factor: PseudoBoolean): Boolean {
        if (factor.literals.size < 2 ||
            factor.literals.size != factor.boolVars.size ||
            factor.integerConstants == null
        ) {
            return false
        }
        var sum = 0L
        var maxWeight = 0L
        for (w in factor.weights) {
            if (w <= 0L) return false
            sum = addExactOrNull(sum, w) ?: return false
            if (w > maxWeight) maxWeight = w
        }
        val b = factor.bound
        return when (factor.op) {
            PbOp.GE -> b <= 0L || (b <= sum && sum - maxWeight >= b)
            PbOp.LE -> b >= sum || (b >= 0L && maxWeight <= b)
            PbOp.EQ -> b in 0L..sum && maxWeight <= b && sum - maxWeight >= b
        }
    }

    private fun negateOrNull(a: Long): Long? = if (a == Long.MIN_VALUE) null else -a
}

@InternalKlauseApi
fun Factor.binaryChannelLiteral(): Int {
    val channel = (this as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: return Lit.NONE
    val row = channel.integerConstants ?: return Lit.NONE
    if (channel.vars.size != 1) return Lit.NONE
    return channelLiteral(channel.activatorBoolVar, channel.op, row.coeff(0), row.bound)
}

// The literal of [activator] that states a 0/1 column is one, when `coeff * column op bound` separates its two values.
private fun channelLiteral(activator: Int, op: LinearOp, coeff: Long, bound: Long): Int {
    val atZero = op.holds(0L, bound)
    val atOne = op.holds(coeff, bound)
    return if (atZero == atOne) Lit.NONE else Lit.make(activator, atOne)
}
