package com.eignex.klause.presolve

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
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

internal class MatrixBinarySubResult(
    val changed: Boolean,
    val substitutedColumns: Int,
    val interrupted: Boolean,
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
// Objective columns stay protected unless `BinaryObjectiveView` gives an exact Boolean view.
// The substituted column is pinned to 0 so search never branches on it; that keeps the transform a
// bijection on solutions, so it needs no solution-set-sensitivity gate.
internal object BinaryColumnSubstitution {

    // Substitutes eligible {0, 1} integer columns into Boolean literals directly on PresolveMatrix,
    // growing Boolean columns in place, pinning substituted integer columns to 0, updating matrix.objective
    // when BinaryObjectiveView applies, and pushing RebuildStep.IntegerFromLiteral onto matrix rebuilds.
    fun substituteOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int> = emptySet(),
        allowMixedObjective: Boolean = false,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixBinarySubResult {
        if (matrix.infeasible || matrix.numIntVars == 0) {
            return MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = false)
        }
        if (control()) {
            return MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
        }
        val sourceBoolVars = matrix.numBoolVars
        val outcome = matrix.runTransaction(control) {
            var objectiveChanged = false
            val protected: Set<Int>
            val currentObjective = matrix.objective
            if (currentObjective != null) {
                val projected = projectBinaryObjectiveOnMatrix(matrix, currentObjective, allowMixedObjective, control)
                if (projected != null) {
                    objectiveChanged = true
                    protected = if (!allowMixedObjective) {
                        emptySet()
                    } else {
                        buildSet {
                            val coeffs = projected.intCoefficientValues
                            for (v in coeffs.indices) {
                                if (coeffs[v] != 0L) add(v)
                            }
                        }
                    }
                } else {
                    protected = objectiveIntVars
                }
            } else {
                protected = objectiveIntVars
            }
            if (control()) return@runTransaction MatrixBinarySubResult(false, 0, true)

            val elig = eligibilityOnMatrix(matrix, protected, control)
            if (elig == null) {
                if (control()) return@runTransaction MatrixBinarySubResult(false, 0, true)
                if (objectiveChanged) {
                    if (matrix.numBoolVars > sourceBoolVars) {
                        matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
                    }
                    return@runTransaction MatrixBinarySubResult(
                        changed = true,
                        substitutedColumns = 0,
                        interrupted = false,
                    )
                }
                return@runTransaction MatrixBinarySubResult(
                    changed = false,
                    substitutedColumns = 0,
                    interrupted = false,
                )
            }

            val numInts = matrix.numIntVars
            val slotCountBefore = matrix.slotCount
            val valueLiterals = IntArray(numInts) { Lit.NONE }
            for (slot in 0 until slotCountBefore) {
                control.charge(1L)
                if ((slot and 63) == 0 && control()) {
                    return@runTransaction MatrixBinarySubResult(false, 0, true)
                }
                val ch = elig.channels[slot]
                if (ch == Lit.NONE) continue
                val row = matrix.rowOrNull(slot) ?: continue
                val v = Term.intVar(row.refs[0])
                if (elig.substitutable[v] && valueLiterals[v] == Lit.NONE) valueLiterals[v] = ch
            }
            val columns = IntArrayList()
            for (v in 0 until numInts) {
                control.charge(1L)
                if ((v and 63) == 0 && control()) {
                    return@runTransaction MatrixBinarySubResult(false, 0, true)
                }
                if (!elig.substitutable[v] || matrix.occurrences.intDegree(v) == 0) continue
                if (valueLiterals[v] == Lit.NONE) {
                    val freshBool = matrix.addBoolColumn(control)
                    valueLiterals[v] = Lit.make(freshBool, true)
                }
                columns.add(v)
            }
            if (columns.isEmpty()) {
                if (objectiveChanged) {
                    if (matrix.numBoolVars > sourceBoolVars) {
                        matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
                    }
                    return@runTransaction MatrixBinarySubResult(
                        changed = true,
                        substitutedColumns = 0,
                        interrupted = false,
                    )
                }
                return@runTransaction MatrixBinarySubResult(
                    changed = false,
                    substitutedColumns = 0,
                    interrupted = false,
                )
            }

            for (slot in 0 until slotCountBefore) {
                control.charge(1L)
                if ((slot and 63) == 0 && control()) {
                    return@runTransaction MatrixBinarySubResult(false, 0, true)
                }
                if (!elig.rewritable[slot] || !matrix.isLive(slot)) continue
                val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow
                if (row == null) {
                    val factor = matrix.factorOrNull(slot) as? Linear ?: continue
                    if (factor.vars.any { valueLiterals[it] == Lit.NONE }) continue
                    val wasImplied = matrix.isImplied(slot)
                    matrix.tombstone(slot, control)
                    val lowered = lowerImpliedLinear(factor, valueLiterals)
                    for (lf in lowered) {
                        PresolveMatrixCodec.ingestFactor(
                            matrix = matrix,
                            factor = lf,
                            isImplied = wasImplied,
                            scan = control,
                            foldSingleVar = false,
                            markAsModified = true,
                        )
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
                    for (lf in lowered) {
                        PresolveMatrixCodec.ingestFactor(
                            matrix = matrix,
                            factor = lf,
                            isImplied = wasImplied,
                            scan = control,
                            foldSingleVar = false,
                            markAsModified = true,
                        )
                    }
                }
            }

            for (k in 0 until columns.size) {
                val v = columns[k]
                matrix.tightenIntLower(v, 0L, control)
                matrix.tightenIntUpper(v, 0L, control)
            }
            matrix.objective?.let { obj ->
                if (obj.boolWeightValues.size < matrix.numBoolVars) {
                    matrix.setObjective(obj.copy(boolWeights = obj.boolWeightValues.copyOf(matrix.numBoolVars)))
                }
            }
            val steps = List(columns.size) { k ->
                val v = columns[k]
                RebuildStep.IntegerFromLiteral(v, valueLiterals[v])
            }
            matrix.pushRebuild(SourceRebuilds(steps, sourceBoolVars = sourceBoolVars))
            MatrixBinarySubResult(changed = true, substitutedColumns = columns.size, interrupted = false)
        }
        return outcome ?: MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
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
                if (columns.isIntClosed(v) && columns.intLower(v) == 0L && columns.intUpper(v) == 1L &&
                    v !in objectiveIntVars
                ) {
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
                    for (k in 0 until row.size) {
                        val ref = row.refs[k]
                        if (Term.isInt(ref)) disqualify(Term.intVar(ref))
                    }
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
                            for (k in 0 until row.size) {
                                val ref = row.refs[k]
                                if (Term.isInt(ref)) disqualify(Term.intVar(ref))
                            }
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
        if (row.lowerStrict || row.upperStrict || row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) {
            return Lit.NONE
        }
        val c = row.coeffs[0]
        val holdsZero: Boolean
        val holdsOne: Boolean
        when {
            row.excluded -> {
                holdsZero = 0L != row.lower
                holdsOne = c != row.lower
            }
            row.hasLower && row.hasUpper && row.lower == row.upper -> {
                holdsZero = 0L == row.lower
                holdsOne = c == row.lower
            }
            row.hasUpper && !row.hasLower -> {
                holdsZero = 0L <= row.upper
                holdsOne = c <= row.upper
            }
            row.hasLower && !row.hasUpper -> {
                holdsZero = 0L >= row.lower
                holdsOne = c >= row.lower
            }
            else -> return Lit.NONE
        }
        return if (holdsZero == holdsOne) Lit.NONE else Lit.make(row.activator, holdsOne)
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
            val holds = when (factor.op) {
                LinearOp.LE -> 0L <= c.bound
                LinearOp.GE -> 0L >= c.bound
                LinearOp.EQ -> 0L == c.bound
                LinearOp.NE -> 0L != c.bound
            }
            return if (holds) emptyList() else listOf(Clause(intArrayOf(negGuard)))
        }
        if (factor.vars.size == 1) {
            val coeff = c.coeff(0)
            val b = c.bound
            val holdsZero = when (factor.op) {
                LinearOp.LE -> 0L <= b
                LinearOp.GE -> 0L >= b
                LinearOp.EQ -> 0L == b
                LinearOp.NE -> 0L != b
            }
            val holdsOne = when (factor.op) {
                LinearOp.LE -> coeff <= b
                LinearOp.GE -> coeff >= b
                LinearOp.EQ -> coeff == b
                LinearOp.NE -> coeff != b
            }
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
        for (i in vars.indices) {
            val raw = coeffs[i]
            val a = if (flip) -raw else raw
            if (a == 0L) continue
            weights.add(if (a < 0L) -a else a)
            val value = valueLiterals[vars[i]]
            literals.add(if (a > 0L) value else Lit.negate(value))
        }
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
        if (row !is MatrixRow.LongRow || !row.isUnconditional || !row.isIntOnly || row.excluded || row.size == 0) {
            return false
        }
        if (row.lowerStrict || row.upperStrict || row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) {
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
            val raw = coeffs[i]
            val a = if (flip) -raw else raw
            if (a == 0L) continue
            weights.add(if (a < 0L) -a else a)
            val value = valueLiterals[Term.intVar(refs[i])]
            literals.add(if (a > 0L) value else Lit.negate(value))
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

    private fun projectBinaryObjectiveOnMatrix(
        matrix: PresolveMatrix,
        objective: LinearObjective,
        allowMixedObjective: Boolean,
        control: ExecutionControl,
    ): LinearObjective? {
        val columns = matrix.columns
        if (matrix.numRealVars > 0 || columns.semantics.relaxesFeasibility ||
            objective.realCoefficientValues.any { it != 0.0 } ||
            objective.boolWeightValues.size > matrix.numBoolVars ||
            objective.intCoefficientValues.none { it != 0L }
        ) return null
        val scan = ScanMeter(control)
        try {
            var hasBinaryCost = false
            var hasNonbinaryCost = false
            for (v in objective.intCoefficientValues.indices) {
                if (!scan.visit(1L)) return null
                if (objective.intCoefficientValues[v] == 0L) continue
                if (v >= matrix.numIntVars) return null
                if (columns.isIntClosed(v) && columns.intLower(v) >= 0L && columns.intUpper(v) <= 1L) {
                    hasBinaryCost = true
                } else {
                    if (!allowMixedObjective) return null
                    hasNonbinaryCost = true
                }
            }
            if (!hasBinaryCost) return null
            val literals = IntArray(matrix.numIntVars) { Lit.NONE }
            for (slot in 0 until matrix.slotCount) {
                if (!scan.visit(1L)) return null
                val row = matrix.rowOrNull(slot) ?: continue
                val ch = binaryChannelLiteral(row)
                if (ch != Lit.NONE) literals[Term.intVar(row.refs[0])] = ch
            }
            val weights = MutableList(matrix.numBoolVars) { bigIntOf(objective.boolWeightValues.getOrElse(it) { 0L }) }
            var constant = bigIntOf(objective.constant)
            val retainedCosts = objective.intCoefficientValues.copyOf()
            var changed = false
            for (v in objective.intCoefficientValues.indices) {
                if (!scan.visit(1L)) return null
                val rawCoeff = objective.intCoefficientValues[v]
                if (rawCoeff == 0L) continue
                if (hasNonbinaryCost &&
                    (!columns.isIntClosed(v) || columns.intLower(v) < 0L || columns.intUpper(v) > 1L)
                ) continue
                val coefficient = bigIntOf(rawCoeff)
                if (columns.intUpper(v) == 0L) {
                    retainedCosts[v] = 0L
                    changed = true
                    continue
                }
                val shifted = constant + coefficient
                if (columns.intLower(v) == 1L && shifted.fitsLong()) {
                    constant = shifted
                    retainedCosts[v] = 0L
                    changed = true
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
                    if (hasNonbinaryCost) continue
                    val freshBool = matrix.addBoolColumn(control)
                    val channelFactor = Linear.reified(
                        Lit.make(freshBool, true), longArrayOf(1), intArrayOf(v), LinearOp.EQ, 1,
                    )
                    matrix.addRow(
                        row = PresolveMatrixCodec.rowFromLinear(channelFactor),
                        implied = false,
                        origin = channelFactor,
                        foldSingleVar = false,
                        markAsModified = true,
                        control = control,
                    )
                    weights.add(coefficient)
                }
                retainedCosts[v] = 0L
                changed = true
            }
            if (!changed || !scan.check()) return null
            val projected = objective.copy(
                boolWeights = LongArray(weights.size) { weights[it].toLongExact() },
                intCoefficients = retainedCosts,
                constant = constant.toLongExact(),
            )
            val finalObj = if (hasNonbinaryCost) {
                projected
            } else {
                projected.captureBinaryIntegerView(matrix.source, objective)
            }
            for (b in 0 until matrix.numBoolVars) {
                matrix.markInitialBoolPinConsumed(b)
            }
            matrix.setObjective(finalObj)
            return finalObj
        } finally {
            scan.flush()
            if (scan.stopped) control()
        }
    }

    private fun negateOrNull(a: Long): Long? = if (a == Long.MIN_VALUE) null else -a
}
