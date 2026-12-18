package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.RealLinearInterval
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.arithmetic.ReifiedRealLinear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.ExactSearchRow
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Single boundary adapter between immutable Problem factors and session-owned PresolveMatrix.
// Isolates all linear factor subclass ingestion and materialization in one file.
internal object PresolveMatrixCodec {
    private const val MAX_REIFIED_CARDINALITY_WEIGHT = 65_536L
    private const val INGEST_STOPPED = Int.MIN_VALUE

    // Ingests Problem into a session-owned PresolveMatrix, folding unconditional 0/1-var rows when
    // foldSingleVar is true. Returns null if control stops before load completes; charged work stays on control.
    fun load(
        problem: Problem,
        objective: LinearObjective? = null,
        control: ExecutionControl = ExecutionControl.Never,
        foldSingleVar: Boolean = true,
        seedUnitClauses: Boolean = true,
    ): PresolveMatrix? = PresolveScan(control).use { scan ->
        if (!chargeColumns(problem, scan)) return null
        val columns = MatrixColumns.fromProblem(problem)
        val matrix = PresolveMatrix(problem, columns, objective)
        val mask = problem.impliedFactorMask
        for (i in problem.factors.indices) {
            if (scan.poll()) return null
            val factor = problem.factors[i]
            val isImplied = mask?.get(i) == true
            if (ingestFactor(matrix, factor, isImplied, scan, foldSingleVar, seedUnitClauses) == INGEST_STOPPED) {
                return null
            }
        }
        matrix
    }

    // Ingests BakedProblem using its root-propagated domains and Boolean pins.
    // Returns null if control stops before load completes; charged work stays on control.
    fun loadFinite(
        problem: BakedProblem,
        objective: LinearObjective? = null,
        control: ExecutionControl = ExecutionControl.Never,
        foldSingleVar: Boolean = true,
    ): PresolveMatrix? = PresolveScan(control).use { scan ->
        if (!chargeColumns(problem, scan)) return null
        val columns = MatrixColumns.fromBakedProblem(problem)
        val matrix = PresolveMatrix(problem, columns, objective)
        val mask = problem.impliedFactorMask
        for (i in problem.factors.indices) {
            if (scan.poll()) return null
            val factor = problem.factors[i]
            val isImplied = mask?.get(i) == true
            if (ingestFactor(matrix, factor, isImplied, scan, foldSingleVar = foldSingleVar) == INGEST_STOPPED) {
                return null
            }
        }
        matrix
    }

    private fun chargeColumns(problem: Problem, scan: PresolveScan): Boolean {
        var remaining = problem.numBoolVars.toLong() + problem.numIntVars + problem.numRealVars
        while (remaining > 0L) {
            val avail = scan.admission?.quotaAvailable
            if (avail != null && avail <= 0L) {
                scan.isCancelled()
                return false
            }
            val step = minOf(remaining, 64L, avail ?: 64L)
            scan.charge(step)
            remaining -= step
            if (remaining > 0L && scan.poll()) return false
        }
        return true
    }

    // Materializes surviving factors and updated column bounds into a Problem.
    // Returns the original Problem reference when nothing changed, or null if control stops early.
    fun materialize(
        matrix: PresolveMatrix,
        control: ExecutionControl = ExecutionControl.Never,
        reuseUnmodifiedOrigins: Boolean = true,
    ): Problem? {
        if (!matrix.modified && reuseUnmodifiedOrigins) return matrix.source
        return PresolveScan(control).use { scan ->
            val columns = matrix.columns
            val outFactors = ArrayList<Factor>(matrix.liveSlotCount)
            val outImplied = DynamicBits(matrix.liveSlotCount)
            var anyImplied = false
            val coveredBoolPins = Bits(columns.numBoolVars)

            for (slot in 0 until matrix.slotCount) {
                if (!matrix.isLive(slot)) continue
                scan.charge(1L)
                if (scan.poll()) return null
                val isImplied = matrix.isImplied(slot)
                if (matrix.isNonLinear(slot)) {
                    val factor = checkNotNull(matrix.factorOrNull(slot))
                    if (factor is Clause && factor.literals.size == 1) {
                        val lit = factor.literals[0]
                        val v = Lit.variable(lit)
                        if (columns.isBoolPinned(v) && columns.boolValueOrNull(v) == Lit.isPositive(lit)) {
                            coveredBoolPins.set(v)
                        }
                    }
                    outFactors.add(factor)
                    outImplied.add(isImplied)
                    if (isImplied) anyImplied = true
                } else {
                    val origin = if (reuseUnmodifiedOrigins) matrix.originOrNull(slot) else null
                    if (origin != null) {
                        outFactors.add(origin)
                        outImplied.add(isImplied)
                        if (isImplied) anyImplied = true
                    } else {
                        val row = checkNotNull(matrix.rowOrNull(slot))
                        scan.charge(row.size.toLong())
                        val emitted = materializeRow(row)
                        for (f in emitted) {
                            outFactors.add(f)
                            outImplied.add(isImplied)
                            if (isImplied) anyImplied = true
                        }
                    }
                }
            }

            for (b in 0 until columns.numBoolVars) {
                if (!coveredBoolPins[b] && !columns.isBoolEliminated(b) &&
                    (columns.isNewlyPinnedBool(b) || columns.isInitialBoolPinConsumed(b))
                ) {
                    scan.charge(1L)
                    if (scan.poll()) return null
                    val value = checkNotNull(columns.boolValueOrNull(b))
                    outFactors.add(Clause(intArrayOf(Lit.make(b, value))))
                    outImplied.add(false)
                }
            }

            val source = matrix.source
            scan.charge(columns.numIntVars.toLong() + columns.numRealVars)
            if (scan.poll()) return null
            val newIntDomains = columns.buildIntDomains(source.declaredIntDomains)
            val newRealLower = if (columns.realColumnsModified) columns.copyRealLower() else source.realLower
            val newRealUpper = if (columns.realColumnsModified) columns.copyRealUpper() else source.realUpper
            val newMask = if (anyImplied) BooleanArray(outFactors.size) { outImplied[it] } else null
            Problem(
                numBoolVars = columns.numBoolVars,
                numIntVars = source.numIntVars,
                declaredIntDomains = newIntDomains,
                factors = outFactors.toTypedArray(),
                impliedFactorMask = newMask,
                hasSymmetryBreaking = source.hasSymmetryBreaking,
                numRealVars = source.numRealVars,
                realLower = newRealLower,
                realUpper = newRealUpper,
                settings = source.settings,
                semantics = source.semantics,
            )
        }
    }

    internal fun ingestFactor(
        matrix: PresolveMatrix,
        factor: Factor,
        isImplied: Boolean,
        scan: ExecutionControl,
        foldSingleVar: Boolean = true,
        seedUnitClauses: Boolean = true,
        markAsModified: Boolean = false,
    ): Int {
        val columns = matrix.columns
        return when (factor) {
            is Clause -> {
                if (!scan.fitsPresolveWork(1L + factor.literals.size)) return INGEST_STOPPED
                if (seedUnitClauses && factor.literals.size == 1) {
                    val lit = factor.literals[0]
                    if (markAsModified) {
                        matrix.pinBool(Lit.variable(lit), Lit.isPositive(lit), scan)
                    } else {
                        columns.seedInitialBoolPin(Lit.variable(lit), Lit.isPositive(lit))
                    }
                }
                matrix.addFactor(factor, implied = isImplied, markAsModified = markAsModified, control = scan)
            }

            is Linear -> if (factor.isImplied) {
                val lit = factor.activatorLit
                val boolVar = Lit.variable(lit)
                val pinned = columns.boolValueOrNull(boolVar)
                when {
                    foldSingleVar && pinned != null && pinned == Lit.isPositive(lit) -> {
                        matrix.addRow(
                            row = rowFromLinearUnconditional(factor),
                            implied = isImplied,
                            origin = null,
                            foldSingleVar = true,
                            markAsModified = true,
                            control = scan,
                        )
                    }
                    foldSingleVar && pinned != null && pinned != Lit.isPositive(lit) -> {
                        scan.charge(1L)
                        matrix.markModified()
                        -1
                    }
                    else -> matrix.addFactor(
                        factor, implied = isImplied, markAsModified = markAsModified, control = scan,
                    )
                }
            } else {
                matrix.addRow(
                    row = rowFromLinear(factor),
                    implied = isImplied,
                    origin = factor,
                    foldSingleVar = foldSingleVar,
                    markAsModified = markAsModified,
                    control = scan,
                )
            }

            is ExactLinear -> matrix.addRow(
                row = rowFromExactLinear(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is ExactLinearInterval -> matrix.addRow(
                row = rowFromExactLinearInterval(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is RealLinearInterval -> matrix.addRow(
                row = rowFromRealLinearInterval(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is ReifiedLinear -> matrix.addRow(
                row = rowFromReifiedLinear(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is ReifiedRealLinear -> matrix.addRow(
                row = rowFromReifiedRealLinear(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is PseudoBoolean -> matrix.addRow(
                row = rowFromPseudoBoolean(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is ReifiedPseudoBoolean -> matrix.addRow(
                row = rowFromReifiedPseudoBoolean(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is Cardinality -> matrix.addRow(
                row = rowFromCardinality(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is ReifiedCardinality -> matrix.addRow(
                row = rowFromReifiedCardinality(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            is LinearIndicator -> {
                val trigger = if (factor.whenOne) 1L else 0L
                when {
                    foldSingleVar && columns.isIntFixed(factor.indicator) &&
                        columns.intFixedValue(factor.indicator) == trigger -> {
                        matrix.addRow(
                            row = rowFromExactLinear(factor.row),
                            implied = isImplied,
                            origin = null,
                            foldSingleVar = true,
                            markAsModified = true,
                            control = scan,
                        )
                    }
                    foldSingleVar && columns.isIntValueExcluded(factor.indicator, trigger) -> {
                        scan.charge(1L)
                        matrix.markModified()
                        -1
                    }
                    else -> matrix.addFactor(
                        factor, implied = isImplied, markAsModified = markAsModified, control = scan,
                    )
                }
            }

            is LinearIntervalIndicator -> {
                val trigger = if (factor.whenOne) 1L else 0L
                when {
                    foldSingleVar && columns.isIntFixed(factor.indicator) &&
                        columns.intFixedValue(factor.indicator) == trigger -> {
                        matrix.addRow(
                            row = rowFromExactLinearInterval(factor.row),
                            implied = isImplied,
                            origin = null,
                            foldSingleVar = true,
                            markAsModified = true,
                            control = scan,
                        )
                    }
                    foldSingleVar && columns.isIntValueExcluded(factor.indicator, trigger) -> {
                        scan.charge(1L)
                        matrix.markModified()
                        -1
                    }
                    else -> matrix.addFactor(
                        factor, implied = isImplied, markAsModified = markAsModified, control = scan,
                    )
                }
            }

            is ExactSearchRow -> matrix.addRow(
                row = rowFromLinearRow(factor),
                implied = isImplied,
                origin = factor,
                foldSingleVar = foldSingleVar,
                markAsModified = markAsModified,
                control = scan,
            )

            else -> {
                val singleRow = (factor.linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull()
                if (singleRow != null) {
                    val mRow = rowFromLinearRowOrNull(singleRow, scan) ?: return INGEST_STOPPED
                    matrix.addRow(
                        row = mRow,
                        implied = isImplied,
                        origin = factor,
                        foldSingleVar = foldSingleVar,
                        markAsModified = markAsModified,
                        control = scan,
                    )
                } else {
                    matrix.addFactor(factor, implied = isImplied, markAsModified = markAsModified, control = scan)
                }
            }
        }
    }

    internal fun rowFromLinear(factor: Linear): MatrixRow {
        val activator = if (factor.isEquivalent) factor.activatorBoolVar else LinearRow.ALWAYS
        return rowFromLinearWithActivator(factor, activator)
    }

    internal fun rowFromLinearUnconditional(factor: Linear): MatrixRow =
        rowFromLinearWithActivator(factor, LinearRow.ALWAYS)

    private fun rowFromLinearWithActivator(factor: Linear, activator: Int): MatrixRow {
        val n = factor.size
        val refs = IntArray(n) { factor.ref(it) }
        return when (val s = factor.storage) {
            is LinearStorage.Int64 -> {
                val coeffs = LongArray(n) { s.coefficients.at(it) }
                when (val a = s.accepted) {
                    is LinearRowSet.Excluded -> MatrixRow.ofLong(
                        refs, coeffs, hasLower = false, lower = a.point, hasUpper = false, upper = 0L,
                        excluded = true, activator = activator,
                        lowerDivisor = s.lowerDivisor, upperDivisor = s.upperDivisor,
                    )
                    is LinearRowSet.Interval -> MatrixRow.ofLong(
                        refs, coeffs,
                        hasLower = a.lower != null, lower = a.lower ?: 0L,
                        hasUpper = a.upper != null, upper = a.upper ?: 0L,
                        lowerStrict = a.lowerStrict, upperStrict = a.upperStrict,
                        activator = activator,
                        lowerDivisor = s.lowerDivisor, upperDivisor = s.upperDivisor,
                    )
                }
            }

            is LinearStorage.Wide -> {
                val coeffs = Array(n) { s.coefficients.at(it) }
                when (val a = s.accepted) {
                    is LinearRowSet.Excluded -> MatrixRow.ofWide(
                        refs, coeffs, lower = a.point, upper = null,
                        excluded = true, activator = activator,
                        lowerDivisor = s.lowerDivisor, upperDivisor = s.upperDivisor,
                    )
                    is LinearRowSet.Interval -> MatrixRow.ofWide(
                        refs, coeffs, lower = a.lower, upper = a.upper,
                        lowerStrict = a.lowerStrict, upperStrict = a.upperStrict,
                        activator = activator,
                        lowerDivisor = s.lowerDivisor, upperDivisor = s.upperDivisor,
                    )
                }
            }

            is LinearStorage.Float64 -> {
                val discCount = s.discreteCoefficients.size
                val coeffs = DoubleArray(n) { k ->
                    if (k < discCount) s.discreteCoefficients.at(k) else s.realCoefficients.at(k - discCount)
                }
                when (val a = s.accepted) {
                    is LinearRowSet.Excluded -> MatrixRow.ofDouble(
                        refs, coeffs, lower = a.point, upper = Double.POSITIVE_INFINITY,
                        excluded = true, activator = activator,
                    )
                    is LinearRowSet.Interval -> MatrixRow.ofDouble(
                        refs, coeffs,
                        lower = a.lower ?: Double.NEGATIVE_INFINITY,
                        upper = a.upper ?: Double.POSITIVE_INFINITY,
                        lowerStrict = a.lowerStrict, upperStrict = a.upperStrict,
                        activator = activator,
                    )
                }
            }
        }
    }

    internal fun rowFromExactLinear(factor: ExactLinear): MatrixRow = rowFromLinearRow(factor)

    internal fun rowFromReifiedLinear(factor: ReifiedLinear): MatrixRow {
        val refs = IntArray(factor.vars.size) { Term.ofIntVar(factor.vars[it]) }
        return rowFromConstants(refs, factor.constants, factor.op, strict = false, activator = factor.auxBoolVar)
    }

    internal fun rowFromReifiedRealLinear(factor: ReifiedRealLinear): MatrixRow {
        val intCount = factor.vars.size
        val realCount = factor.realVars.size
        val refs = IntArray(intCount + realCount) { k ->
            if (k < intCount) Term.ofIntVar(factor.vars[k]) else Term.ofRealVar(factor.realVars[k - intCount])
        }
        return rowFromConstants(refs, factor.constants, factor.op, strict = factor.strict, activator = factor.aux)
    }

    internal fun rowFromPseudoBoolean(factor: PseudoBoolean): MatrixRow = rowFromLinearRow(factor)

    internal fun rowFromReifiedPseudoBoolean(factor: ReifiedPseudoBoolean): MatrixRow = rowFromLinearRow(factor)

    internal fun rowFromCardinality(factor: Cardinality): MatrixRow {
        val lits = factor.literals
        val refs = IntArray(lits.size) { Term.ofLit(lits[it]) }
        val coeffs = LongArray(lits.size) { 1L }
        return MatrixRow.ofLong(
            refs = refs,
            coeffs = coeffs,
            hasLower = true,
            lower = factor.min.toLong(),
            hasUpper = true,
            upper = factor.max.toLong(),
            activator = LinearRow.ALWAYS,
        )
    }

    internal fun rowFromReifiedCardinality(factor: ReifiedCardinality): MatrixRow {
        val lits = factor.literals
        val refs = IntArray(lits.size) { Term.ofLit(lits[it]) }
        val coeffs = LongArray(lits.size) { 1L }
        return MatrixRow.ofLong(
            refs = refs,
            coeffs = coeffs,
            hasLower = true,
            lower = factor.min.toLong(),
            hasUpper = true,
            upper = factor.max.toLong(),
            activator = factor.auxBoolVar,
        )
    }

    internal fun rowFromExactLinearInterval(factor: ExactLinearInterval): MatrixRow {
        val n = factor.size
        val refs = IntArray(n) { factor.ref(it) }
        val interval = factor.interval
        val lower = interval.lower
        val upper = interval.upper
        val storage = factor.coefficientStorage
        if (storage is IntegerConstants && (lower == null || lower.fitsLong()) && (upper == null || upper.fitsLong())) {
            return MatrixRow.ofLong(
                refs = refs,
                coeffs = LongArray(n) { storage.coeff(it) },
                hasLower = lower != null,
                lower = lower?.toLongExact() ?: 0L,
                hasUpper = upper != null,
                upper = upper?.toLongExact() ?: 0L,
                lowerStrict = interval.lowerStrict,
                upperStrict = interval.upperStrict,
                activator = LinearRow.ALWAYS,
                lowerDivisor = factor.lowerDivisor,
                upperDivisor = factor.upperDivisor,
            )
        }
        return MatrixRow.ofWide(
            refs = refs,
            coeffs = Array(n) { factor.coefficient(it) },
            lower = lower,
            upper = upper,
            lowerStrict = interval.lowerStrict,
            upperStrict = interval.upperStrict,
            activator = LinearRow.ALWAYS,
            lowerDivisor = factor.lowerDivisor,
            upperDivisor = factor.upperDivisor,
        )
    }

    internal fun rowFromRealLinearInterval(factor: RealLinearInterval): MatrixRow {
        val realVars = factor.realVars
        val coeffs = factor.realCoefficients
        val refs = IntArray(realVars.size) { Term.ofRealVar(realVars[it]) }
        val vals = DoubleArray(realVars.size) { coeffs.at(it) }
        val interval = factor.interval
        return MatrixRow.ofDouble(
            refs = refs,
            coeffs = vals,
            lower = interval.lower ?: Double.NEGATIVE_INFINITY,
            upper = interval.upper ?: Double.POSITIVE_INFINITY,
            lowerStrict = interval.lowerStrict,
            upperStrict = interval.upperStrict,
            activator = LinearRow.ALWAYS,
        )
    }

    internal fun rowFromLinearRow(row: LinearRow): MatrixRow {
        val refs = IntArray(row.size) { row.ref(it) }
        return rowFromConstants(refs, row.constants, row.relation, row.strict, row.activator)
    }

    private fun rowFromLinearRowOrNull(row: LinearRow, control: ExecutionControl): MatrixRow? {
        val n = row.size
        val refs = IntArray(n)
        val scan = control as? PresolveScan
        for (k in 0 until n) {
            if (k > 0 && (k and 63) == 0 && (scan?.isCancelled() ?: control())) return null
            control.charge(1L)
            refs[k] = row.ref(k)
        }
        return rowFromConstants(refs, row.constants, row.relation, row.strict, row.activator)
    }

    private fun rowFromConstants(
        refs: IntArray,
        constants: LinearConstants,
        op: LinearOp,
        strict: Boolean,
        activator: Int,
    ): MatrixRow = when (constants) {
        is IntegerConstants -> {
            val coeffs = LongArray(refs.size) { constants.coeff(it) }
            val b = constants.bound
            when (op) {
                LinearOp.LE -> MatrixRow.ofLong(
                    refs, coeffs, hasLower = false, lower = 0L, hasUpper = true, upper = b,
                    upperStrict = strict, activator = activator,
                )
                LinearOp.GE -> MatrixRow.ofLong(
                    refs, coeffs, hasLower = true, lower = b, hasUpper = false, upper = 0L,
                    lowerStrict = strict, activator = activator,
                )
                LinearOp.EQ -> MatrixRow.ofLong(
                    refs, coeffs, hasLower = true, lower = b, hasUpper = true, upper = b,
                    activator = activator,
                )
                LinearOp.NE -> MatrixRow.ofLong(
                    refs, coeffs, hasLower = false, lower = b, hasUpper = false, upper = 0L,
                    excluded = true, activator = activator,
                )
            }
        }

        is WideConstants -> {
            val coeffs = Array(refs.size) { constants.exactCoeff(it) }
            val b = constants.bound
            when (op) {
                LinearOp.LE -> MatrixRow.ofWide(
                    refs, coeffs, lower = null, upper = b, upperStrict = strict, activator = activator,
                )
                LinearOp.GE -> MatrixRow.ofWide(
                    refs, coeffs, lower = b, upper = null, lowerStrict = strict, activator = activator,
                )
                LinearOp.EQ -> MatrixRow.ofWide(
                    refs, coeffs, lower = b, upper = b, activator = activator,
                )
                LinearOp.NE -> MatrixRow.ofWide(
                    refs, coeffs, lower = b, upper = null, excluded = true, activator = activator,
                )
            }
        }

        is RealConstants -> {
            val intSize = constants.intCoefficients.size
            val coeffs = DoubleArray(refs.size) { k ->
                if (k < intSize) constants.intCoefficients.at(k) else constants.realCoefficients.at(k - intSize)
            }
            val b = constants.bound
            when (op) {
                LinearOp.LE -> MatrixRow.ofDouble(
                    refs, coeffs, lower = Double.NEGATIVE_INFINITY, upper = b,
                    upperStrict = strict, activator = activator,
                )
                LinearOp.GE -> MatrixRow.ofDouble(
                    refs, coeffs, lower = b, upper = Double.POSITIVE_INFINITY,
                    lowerStrict = strict, activator = activator,
                )
                LinearOp.EQ -> MatrixRow.ofDouble(
                    refs, coeffs, lower = b, upper = b, activator = activator,
                )
                LinearOp.NE -> MatrixRow.ofDouble(
                    refs, coeffs, lower = b, upper = Double.POSITIVE_INFINITY,
                    excluded = true, activator = activator,
                )
            }
        }
    }

    // Materializes a single canonical MatrixRow back into one or more immutable IR Factors.
    fun materializeRow(row: MatrixRow): List<Factor> = when {
        row.size == 0 -> materializeEmptyRow(row)
        row.isBoolOnly && row !is MatrixRow.DoubleRow -> materializeBoolRow(row)
        row.isIntOnly -> materializeIntRow(row)
        !row.hasBools -> materializeIntRealRow(row)
        else -> materializeMixedRow(row)
    }

    private fun emptyExactRow(op: LinearOp, rhs: BigFraction, strict: Boolean, activator: Int): Factor =
        ExactLinear.of(emptyIntArray(), emptyList(), op, rhs, strict, activator)

    private fun materializeEmptyRow(row: MatrixRow): List<Factor> = when (row) {
        is MatrixRow.LongRow -> {
            val act = row.activator
            if (row.excluded) {
                listOf(emptyExactRow(LinearOp.NE, BigFraction.ofLong(row.lower), false, act))
            } else if (row.hasLower && row.hasUpper && row.lower == row.upper) {
                listOf(emptyExactRow(LinearOp.EQ, BigFraction.ofLong(row.lower), false, act))
            } else {
                buildList {
                    if (row.hasLower) {
                        add(emptyExactRow(LinearOp.GE, BigFraction.ofLong(row.lower), row.lowerStrict, act))
                    }
                    if (row.hasUpper) {
                        add(emptyExactRow(LinearOp.LE, BigFraction.ofLong(row.upper), row.upperStrict, act))
                    }
                }
            }
        }
        is MatrixRow.WideRow -> {
            val act = row.activator
            if (row.excluded) {
                listOf(emptyExactRow(LinearOp.NE, BigFraction.of(checkNotNull(row.lower), BIG_ONE), false, act))
            } else if (row.hasLower && row.hasUpper && row.lower == row.upper) {
                listOf(emptyExactRow(LinearOp.EQ, BigFraction.of(checkNotNull(row.lower), BIG_ONE), false, act))
            } else {
                buildList {
                    row.lower?.let {
                        add(emptyExactRow(LinearOp.GE, BigFraction.of(it, BIG_ONE), row.lowerStrict, act))
                    }
                    row.upper?.let {
                        add(emptyExactRow(LinearOp.LE, BigFraction.of(it, BIG_ONE), row.upperStrict, act))
                    }
                }
            }
        }
        is MatrixRow.DoubleRow -> {
            val act = row.activator
            if (act != LinearRow.ALWAYS) {
                val op = if (row.hasLower && !row.hasUpper) LinearOp.GE else LinearOp.LE
                val bound = if (op == LinearOp.GE) row.lower else row.upper
                val strict = if (op == LinearOp.GE) row.lowerStrict else row.upperStrict
                listOf(
                    ReifiedRealLinear(
                        act, emptyIntArray(), emptyDoubleArray(), emptyIntArray(), emptyDoubleArray(),
                        op, bound, strict,
                    ),
                )
            } else {
                buildList {
                    if (row.excluded) {
                        add(emptyExactRow(LinearOp.NE, checkNotNull(BigFraction.ofDouble(row.lower)), false, act))
                    } else if (row.hasLower && row.hasUpper && row.lower == row.upper &&
                        !row.lowerStrict && !row.upperStrict
                    ) {
                        add(emptyExactRow(LinearOp.EQ, checkNotNull(BigFraction.ofDouble(row.lower)), false, act))
                    } else {
                        if (row.hasLower) {
                            val rhs = checkNotNull(BigFraction.ofDouble(row.lower))
                            add(emptyExactRow(LinearOp.GE, rhs, row.lowerStrict, act))
                        }
                        if (row.hasUpper) {
                            val rhs = checkNotNull(BigFraction.ofDouble(row.upper))
                            add(emptyExactRow(LinearOp.LE, rhs, row.upperStrict, act))
                        }
                    }
                }
            }
        }
    }

    // Converts negative Boolean weights back to complemented literals with positive weights so
    // Cardinality, ReifiedCardinality, PseudoBoolean and ReifiedPseudoBoolean receive non-negative weights.
    private fun materializeBoolRow(row: MatrixRow): List<Factor> {
        val n = row.size
        val lits = IntArray(n)
        var longOk = row is MatrixRow.LongRow
        var shift = 0L
        val longWeights = if (longOk) LongArray(n) else null
        var allUnit = true
        if (row is MatrixRow.LongRow && longWeights != null) {
            for (k in 0 until n) {
                val v = Lit.variable(Term.lit(row.refs[k]))
                val c = row.coeffs[k]
                if (c < 0L) {
                    if (c == Long.MIN_VALUE) {
                        longOk = false
                        break
                    }
                    val w = -c
                    val nextShift = addExactOrNull(shift, w)
                    if (nextShift == null) {
                        longOk = false
                        break
                    }
                    shift = nextShift
                    lits[k] = Lit.make(v, false)
                    longWeights[k] = w
                    if (w != 1L) allUnit = false
                } else {
                    lits[k] = Lit.make(v, true)
                    longWeights[k] = c
                    if (c != 1L) allUnit = false
                }
            }
            if (longOk) {
                val lo = if (row.hasLower || row.excluded) addExactOrNull(row.lower, shift) else 0L
                val hi = if (row.hasUpper) addExactOrNull(row.upper, shift) else 0L
                if (((row.hasLower || row.excluded) && lo == null) || (row.hasUpper && hi == null)) {
                    longOk = false
                } else {
                    return emitBoolLongFactors(
                        lits = lits,
                        weights = longWeights,
                        allUnit = allUnit,
                        hasLower = row.hasLower,
                        lower = lo ?: 0L,
                        hasUpper = row.hasUpper,
                        upper = hi ?: 0L,
                        excluded = row.excluded,
                        activator = row.activator,
                    )
                }
            }
        }

        // Wide fallback when input is WideRow or Long shift overflows.
        val wide = if (row is MatrixRow.WideRow) row else (row as MatrixRow.LongRow).toWide()
        var wideShift = BIG_ZERO
        val wideWeights = Array(n) { k ->
            val v = Lit.variable(Term.lit(wide.refs[k]))
            val c = wide.coeffs[k]
            if (c.signum() < 0) {
                val w = -c
                wideShift += w
                lits[k] = Lit.make(v, false)
                w
            } else {
                lits[k] = Lit.make(v, true)
                c
            }
        }
        val lo = wide.lower?.let { it + wideShift }
        val hi = wide.upper?.let { it + wideShift }
        return emitBoolWideFactors(
            lits = lits,
            weights = wideWeights,
            lower = lo,
            upper = hi,
            excluded = wide.excluded,
            activator = wide.activator,
        )
    }

    private fun emitBoolLongFactors(
        lits: IntArray,
        weights: LongArray,
        allUnit: Boolean,
        hasLower: Boolean,
        lower: Long,
        hasUpper: Boolean,
        upper: Long,
        excluded: Boolean,
        activator: Int,
    ): List<Factor> {
        if (excluded) {
            return listOf(
                ExactSearchRow.of(
                    IntArray(lits.size) { Term.ofLit(lits[it]) },
                    List(weights.size) { BigFraction.ofLong(weights[it]) },
                    LinearOp.NE,
                    BigFraction.ofLong(lower),
                ),
            )
        }
        val n = lits.size
        if (allUnit && hasLower && hasUpper && lower in 0L..n.toLong() && upper in lower..n.toLong()) {
            return if (activator == LinearRow.ALWAYS) {
                listOf(Cardinality(lits, lower.toInt(), upper.toInt()))
            } else {
                listOf(ReifiedCardinality(activator, lits, lower.toInt(), upper.toInt()))
            }
        }
        if (activator != LinearRow.ALWAYS) {
            val activatorInBody = lits.any { Lit.variable(it) == activator }
            if (!activatorInBody) {
                if (hasLower && hasUpper && lower == upper) {
                    return listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.EQ, lower))
                }
                if (hasLower && !hasUpper) {
                    return listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.GE, lower))
                }
                if (hasUpper && !hasLower) {
                    return listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.LE, upper))
                }
            }
            val lo = if (hasLower) lower else 0L
            val hi = if (hasUpper) upper else Long.MAX_VALUE
            return emitReifiedBoolInterval(activator, lits, weights, lo, hi)
        }
        if (hasLower && hasUpper && lower == upper) {
            return listOf(PseudoBoolean(weights, lits, PbOp.EQ, lower))
        }
        return buildList {
            if (hasLower) add(PseudoBoolean(weights, lits, PbOp.GE, lower))
            if (hasUpper) add(PseudoBoolean(weights, lits, PbOp.LE, upper))
        }
    }

    private fun emitReifiedBoolInterval(
        activator: Int,
        lits: IntArray,
        weights: LongArray,
        lower: Long,
        upper: Long,
    ): List<Factor> {
        var totalWeight = 0L
        var overflow = false
        for (w in weights) {
            val next = addExactOrNull(totalWeight, w)
            if (next == null) {
                overflow = true
                break
            }
            totalWeight = next
        }
        if (lower > upper || upper < 0L || (!overflow && lower > totalWeight)) {
            return listOf(Clause(intArrayOf(Lit.make(activator, false))))
        }
        if (!overflow && lower <= 0L && upper >= totalWeight) {
            return listOf(Clause(intArrayOf(Lit.make(activator, true))))
        }
        val minClamped = lower.coerceAtLeast(0L)
        val maxClamped = if (overflow) upper else upper.coerceAtMost(totalWeight)
        val activatorInBody = lits.any { Lit.variable(it) == activator }
        if (!overflow && totalWeight <= MAX_REIFIED_CARDINALITY_WEIGHT) {
            val expanded = IntArray(totalWeight.toInt())
            var pos = 0
            for (k in lits.indices) {
                val count = weights[k].toInt()
                expanded.fill(lits[k], pos, pos + count)
                pos += count
            }
            return listOf(ReifiedCardinality(activator, expanded, minClamped.toInt(), maxClamped.toInt()))
        }
        if (!activatorInBody) {
            if (minClamped == maxClamped) {
                return listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.EQ, minClamped))
            }
            if (minClamped == 0L) {
                return listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.LE, maxClamped))
            }
            if (!overflow && maxClamped == totalWeight) {
                return listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.GE, minClamped))
            }
        }
        error("cannot materialize reified two-sided Boolean interval with weight sum $totalWeight")
    }

    private fun emitBoolWideFactors(
        lits: IntArray,
        weights: Array<BigInt>,
        lower: BigInt?,
        upper: BigInt?,
        excluded: Boolean,
        activator: Int,
    ): List<Factor> {
        if (excluded) {
            return listOf(
                ExactSearchRow.of(
                    IntArray(lits.size) { Term.ofLit(lits[it]) },
                    List(weights.size) { BigFraction.of(weights[it], BIG_ONE) },
                    LinearOp.NE,
                    BigFraction.of(checkNotNull(lower), BIG_ONE),
                ),
            )
        }
        if (activator != LinearRow.ALWAYS) {
            return when {
                lower != null && upper != null && lower == upper ->
                    listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.EQ, lower))
                lower != null && upper == null ->
                    listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.GE, lower))
                upper != null && lower == null ->
                    listOf(ReifiedPseudoBoolean(activator, weights, lits, PbOp.LE, upper))
                else -> error("cannot materialize reified two-sided wide Boolean interval")
            }
        }
        if (lower != null && upper != null && lower == upper) {
            return listOf(PseudoBoolean(weights, lits, PbOp.EQ, lower))
        }
        return buildList {
            lower?.let { add(PseudoBoolean(weights, lits, PbOp.GE, it)) }
            upper?.let { add(PseudoBoolean(weights, lits, PbOp.LE, it)) }
        }
    }

    private fun materializeIntRow(row: MatrixRow): List<Factor> = when (row) {
        is MatrixRow.LongRow -> {
            val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
            val coeffs = row.coeffs
            if (row.activator != LinearRow.ALWAYS) {
                val (op, bound) = singleOpLong(row)
                listOf(ReifiedLinear(row.activator, coeffs, vars, op, bound))
            } else if (row.excluded) {
                listOf(Linear(coeffs, vars, LinearOp.NE, row.lower))
            } else if ((row.hasLower && row.hasUpper && row.lower != row.upper) ||
                row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE
            ) {
                listOf(
                    ExactLinearInterval.of(
                        row.refs,
                        List(row.size) { BigFraction.ofLong(coeffs[it]) },
                        if (row.hasLower) BigFraction.ofLong(row.lower) else null,
                        if (row.hasUpper) BigFraction.ofLong(row.upper) else null,
                        row.lowerDivisor to row.upperDivisor,
                    ),
                )
            } else if (row.hasLower && row.hasUpper) {
                listOf(Linear(coeffs, vars, LinearOp.EQ, row.lower))
            } else if (row.hasUpper) {
                listOf(Linear(coeffs, vars, LinearOp.LE, row.upper))
            } else {
                listOf(Linear(coeffs, vars, LinearOp.GE, row.lower))
            }
        }

        is MatrixRow.WideRow -> {
            val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
            val coeffs = row.coeffs
            if (row.activator != LinearRow.ALWAYS) {
                val (op, bound) = singleOpWide(row)
                listOf(ReifiedLinear(row.activator, vars, coeffs, op, bound))
            } else if (row.excluded) {
                listOf(Linear(vars, coeffs, LinearOp.NE, checkNotNull(row.lower)))
            } else if ((row.hasLower && row.hasUpper && row.lower != row.upper) ||
                row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE
            ) {
                listOf(
                    ExactLinearInterval.of(
                        row.refs,
                        List(row.size) { BigFraction.of(coeffs[it], BIG_ONE) },
                        row.lower?.let { BigFraction.of(it, BIG_ONE) },
                        row.upper?.let { BigFraction.of(it, BIG_ONE) },
                        row.lowerDivisor to row.upperDivisor,
                    ),
                )
            } else if (row.hasLower && row.hasUpper) {
                listOf(Linear(vars, coeffs, LinearOp.EQ, checkNotNull(row.lower)))
            } else if (row.hasUpper) {
                listOf(Linear(vars, coeffs, LinearOp.LE, checkNotNull(row.upper)))
            } else {
                listOf(Linear(vars, coeffs, LinearOp.GE, checkNotNull(row.lower)))
            }
        }

        is MatrixRow.DoubleRow -> {
            val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
            if (row.activator != LinearRow.ALWAYS) {
                if (row.hasLower && !row.hasUpper) {
                    listOf(
                        ReifiedRealLinear(
                            row.activator, vars, row.coeffs, emptyIntArray(), emptyDoubleArray(),
                            LinearOp.GE, row.lower, row.lowerStrict,
                        ),
                    )
                } else {
                    listOf(
                        ReifiedRealLinear(
                            row.activator, vars, row.coeffs, emptyIntArray(), emptyDoubleArray(),
                            LinearOp.LE, row.upper, row.upperStrict,
                        ),
                    )
                }
            } else {
                // Linear with RealConstants requires realVars.isNotEmpty(), so emit ExactLinear/ExactLinearInterval.
                val coeffs = List(row.size) { checkNotNull(BigFraction.ofDouble(row.coeffs[it])) }
                if (row.excluded) {
                    listOf(
                        ExactLinear.of(
                            row.refs, coeffs, LinearOp.NE,
                            checkNotNull(BigFraction.ofDouble(row.lower)), false,
                        ),
                    )
                } else if (row.hasLower && row.hasUpper && row.lower == row.upper && !row.lowerStrict &&
                    !row.upperStrict) {
                    listOf(
                        ExactLinear.of(
                            row.refs, coeffs, LinearOp.EQ,
                            checkNotNull(BigFraction.ofDouble(row.lower)), false,
                        ),
                    )
                } else if (row.hasLower && row.hasUpper && !row.lowerStrict && !row.upperStrict) {
                    listOf(
                        ExactLinearInterval.of(
                            row.refs, coeffs,
                            checkNotNull(BigFraction.ofDouble(row.lower)),
                            checkNotNull(BigFraction.ofDouble(row.upper)),
                        ),
                    )
                } else {
                    buildList {
                        if (row.hasLower) {
                            add(
                                ExactLinear.of(
                                    row.refs, coeffs, LinearOp.GE,
                                    checkNotNull(BigFraction.ofDouble(row.lower)), row.lowerStrict,
                                ),
                            )
                        }
                        if (row.hasUpper) {
                            add(
                                ExactLinear.of(
                                    row.refs, coeffs, LinearOp.LE,
                                    checkNotNull(BigFraction.ofDouble(row.upper)), row.upperStrict,
                                ),
                            )
                        }
                    }
                }
            }
        }
    }

    private fun materializeIntRealRow(row: MatrixRow): List<Factor> = when (row) {
        is MatrixRow.LongRow -> {
            val coeffs = List(row.size) { BigFraction.ofLong(row.coeffs[it]) }
            emitExactIntRealFactors(
                refs = row.refs,
                coeffs = coeffs,
                lower = if (row.hasLower || row.excluded) BigFraction.ofLong(row.lower) else null,
                upper = if (row.hasUpper) BigFraction.ofLong(row.upper) else null,
                lowerStrict = row.lowerStrict,
                upperStrict = row.upperStrict,
                excluded = row.excluded,
                activator = row.activator,
                lowerDivisor = row.lowerDivisor,
                upperDivisor = row.upperDivisor,
            )
        }

        is MatrixRow.WideRow -> {
            val coeffs = List(row.size) { BigFraction.of(row.coeffs[it], BIG_ONE) }
            emitExactIntRealFactors(
                refs = row.refs,
                coeffs = coeffs,
                lower = row.lower?.let { BigFraction.of(it, BIG_ONE) },
                upper = row.upper?.let { BigFraction.of(it, BIG_ONE) },
                lowerStrict = row.lowerStrict,
                upperStrict = row.upperStrict,
                excluded = row.excluded,
                activator = row.activator,
                lowerDivisor = row.lowerDivisor,
                upperDivisor = row.upperDivisor,
            )
        }

        is MatrixRow.DoubleRow -> {
            val intCount = row.intCount
            val realCount = row.realCount
            val intVars = IntArray(intCount) { Term.intVar(row.refs[it]) }
            val intCoeffs = DoubleArray(intCount) { row.coeffs[it] }
            val realVars = IntArray(realCount) { Term.realVar(row.refs[intCount + it]) }
            val realCoeffs = DoubleArray(realCount) { row.coeffs[intCount + it] }
            if (row.activator != LinearRow.ALWAYS) {
                if (row.hasLower && !row.hasUpper) {
                    listOf(
                        ReifiedRealLinear(
                            row.activator, intVars, intCoeffs, realVars, realCoeffs,
                            LinearOp.GE, row.lower, row.lowerStrict,
                        ),
                    )
                } else {
                    listOf(
                        ReifiedRealLinear(
                            row.activator, intVars, intCoeffs, realVars, realCoeffs,
                            LinearOp.LE, row.upper, row.upperStrict,
                        ),
                    )
                }
            } else if (intCount == 0 && row.hasLower && row.hasUpper && row.lower < row.upper &&
                !row.lowerStrict && !row.upperStrict
            ) {
                listOf(RealLinearInterval.of(realVars, realCoeffs, row.lower, row.upper))
            } else if (row.excluded) {
                listOf(Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.NE, row.lower, strict = false))
            } else if (row.hasLower && row.hasUpper && row.lower == row.upper && !row.lowerStrict && !row.upperStrict) {
                listOf(Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.EQ, row.lower, strict = false))
            } else {
                buildList {
                    if (row.hasLower) {
                        add(Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.GE, row.lower, row.lowerStrict))
                    }
                    if (row.hasUpper) {
                        add(Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.LE, row.upper, row.upperStrict))
                    }
                }
            }
        }
    }

    private fun emitExactIntRealFactors(
        refs: IntArray,
        coeffs: List<BigFraction>,
        lower: BigFraction?,
        upper: BigFraction?,
        lowerStrict: Boolean,
        upperStrict: Boolean,
        excluded: Boolean,
        activator: Int,
        lowerDivisor: BigInt,
        upperDivisor: BigInt,
    ): List<Factor> {
        if (excluded) {
            return listOf(ExactLinear.of(refs, coeffs, LinearOp.NE, checkNotNull(lower), false, activator))
        }
        if (activator == LinearRow.ALWAYS && !lowerStrict && !upperStrict &&
            ((lower != null && upper != null && lower != upper) ||
                lowerDivisor != BIG_ONE || upperDivisor != BIG_ONE)
        ) {
            return listOf(ExactLinearInterval.of(refs, coeffs, lower, upper, lowerDivisor to upperDivisor))
        }
        if (lower != null && upper != null && lower == upper && !lowerStrict && !upperStrict) {
            return listOf(ExactLinear.of(refs, coeffs, LinearOp.EQ, lower, false, activator))
        }
        return buildList {
            if (lower != null) add(ExactLinear.of(refs, coeffs, LinearOp.GE, lower, lowerStrict, activator))
            if (upper != null) add(ExactLinear.of(refs, coeffs, LinearOp.LE, upper, upperStrict, activator))
        }
    }

    private fun materializeMixedRow(row: MatrixRow): List<Factor> {
        require(row.activator == LinearRow.ALWAYS) {
            "cannot materialize activated mixed linear row into unconditional ExactSearchRow"
        }
        val coeffs: List<BigFraction> = when (row) {
            is MatrixRow.LongRow -> List(row.size) { BigFraction.ofLong(row.coeffs[it]) }
            is MatrixRow.WideRow -> List(row.size) { BigFraction.of(row.coeffs[it], BIG_ONE) }
            is MatrixRow.DoubleRow -> List(row.size) { checkNotNull(BigFraction.ofDouble(row.coeffs[it])) }
        }
        val lower: BigFraction? = when (row) {
            is MatrixRow.LongRow -> if (row.hasLower || row.excluded) BigFraction.ofLong(row.lower) else null
            is MatrixRow.WideRow -> row.lower?.let { BigFraction.of(it, BIG_ONE) }
            is MatrixRow.DoubleRow -> if (row.hasLower ||
                row.excluded) checkNotNull(BigFraction.ofDouble(row.lower)) else null
        }
        val upper: BigFraction? = when (row) {
            is MatrixRow.LongRow -> if (row.hasUpper) BigFraction.ofLong(row.upper) else null
            is MatrixRow.WideRow -> row.upper?.let { BigFraction.of(it, BIG_ONE) }
            is MatrixRow.DoubleRow -> if (row.hasUpper) checkNotNull(BigFraction.ofDouble(row.upper)) else null
        }
        if (row.excluded) {
            return listOf(ExactSearchRow.of(row.refs, coeffs, LinearOp.NE, checkNotNull(lower), false))
        }
        if (lower != null && upper != null && lower == upper && !row.lowerStrict && !row.upperStrict) {
            return listOf(ExactSearchRow.of(row.refs, coeffs, LinearOp.EQ, lower, false))
        }
        return buildList {
            if (lower != null) add(ExactSearchRow.of(row.refs, coeffs, LinearOp.GE, lower, row.lowerStrict))
            if (upper != null) add(ExactSearchRow.of(row.refs, coeffs, LinearOp.LE, upper, row.upperStrict))
        }
    }

    // Materializes a single live slot back into one or more immutable IR Factors.
    internal fun materializeSlot(matrix: PresolveMatrix, slot: Int): List<Factor> {
        matrix.factorOrNull(slot)?.let { return listOf(it) }
        matrix.originOrNull(slot)?.let { return listOf(it) }
        val row = matrix.rowOrNull(slot) ?: return emptyList()
        return materializeRow(row)
    }

    // Extracts a SourceDelta from a one-shot PresolveMatrix loaded with foldSingleVar = false (1-to-1 slots).
    internal fun extractSourceDelta(
        problem: Problem,
        matrix: PresolveMatrix,
        initialObjective: LinearObjective? = null,
        extraClippedValueSets: Map<Int, IntDomain> = emptyMap(),
        preserveClippedBounds: Boolean = false,
    ): SourceDelta {
        if (matrix.infeasible) return SourceDelta(infeasible = true)
        val origCount = problem.factors.size
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val coveredPins = Bits(matrix.numBoolVars)
        fun recordPin(f: Factor) {
            if (f is Clause && f.literals.size == 1) {
                val lit = f.literals[0]
                val b = Lit.variable(lit)
                if (b in 0 until matrix.numBoolVars && matrix.columns.boolValueOrNull(b) == Lit.isPositive(lit)) {
                    coveredPins.set(b)
                }
            }
        }
        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
            } else {
                val emitted = materializeSlot(matrix, slot)
                if (emitted.size == 1 && emitted[0] === problem.factors[slot]) {
                    recordPin(emitted[0])
                    continue
                }
                dropped.add(slot)
                for (f in emitted) {
                    recordPin(f)
                    added.add(f)
                }
            }
        }
        for (slot in origCount until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            for (f in materializeSlot(matrix, slot)) {
                recordPin(f)
                added.add(f)
            }
        }
        for (b in 0 until matrix.numBoolVars) {
            if (!coveredPins[b] && !matrix.columns.isBoolEliminated(b) &&
                (matrix.columns.isNewlyPinnedBool(b) || matrix.columns.isInitialBoolPinConsumed(b))
            ) {
                val value = checkNotNull(matrix.columns.boolValueOrNull(b))
                added.add(Clause(intArrayOf(Lit.make(b, value))))
            }
        }

        var tightening: IntBounds.Tightening? = null
        var clippedValueSets: MutableMap<Int, IntDomain>? = null
        val curBounds = problem.intBounds
        val canClipStated = !curBounds.hasOpenSides ||
            (curBounds.size > 0 && problem.declaredIntDomains.statedOrNull(0) != null)
        for (v in 0 until matrix.numIntVars) {
            if (matrix.columns.hasIntLower(v)) {
                val lo = matrix.columns.intLower(v)
                if (!curBounds.hasLower(v) || lo > curBounds.lower(v)) {
                    (tightening ?: curBounds.tightening().also { tightening = it }).atLeast(v, lo)
                }
            }
            if (matrix.columns.hasIntUpper(v)) {
                val hi = matrix.columns.intUpper(v)
                if (!curBounds.hasUpper(v) || hi < curBounds.upper(v)) {
                    (tightening ?: curBounds.tightening().also { tightening = it }).atMost(v, hi)
                }
            }
            val nextDom = matrix.columns.intDomainOrNull(v)
            if (nextDom != null && nextDom.holeCount > 0L) {
                val prevDom = problem.intDomainOrNull(v)
                if (prevDom == null || nextDom != prevDom) {
                    if (canClipStated && curBounds.hasLower(v) && curBounds.hasUpper(v)) {
                        (clippedValueSets ?: LinkedHashMap<Int, IntDomain>().also { clippedValueSets = it })[v] =
                            nextDom
                    } else {
                        var cur = nextDom.min + 1L
                        val limit = nextDom.max
                        while (cur < limit) {
                            if (cur !in nextDom && (prevDom == null || cur in prevDom)) {
                                added.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.NE, cur))
                            }
                            cur++
                        }
                    }
                }
            }
        }
        var bounds = tightening?.build()
        val clips = when {
            extraClippedValueSets.isEmpty() -> clippedValueSets ?: emptyMap()
            clippedValueSets == null -> extraClippedValueSets
            else -> LinkedHashMap<Int, IntDomain>(clippedValueSets).apply { putAll(extraClippedValueSets) }
        }
        if (preserveClippedBounds && bounds == null && (dropped.size > 0 || added.isNotEmpty())) {
            bounds = problem.intBounds
        }
        var realLo: DoubleArray? = null
        var realHi: DoubleArray? = null
        if (matrix.columns.realColumnsModified) {
            val candLo = matrix.columns.copyRealLower()
            val candHi = matrix.columns.copyRealUpper()
            if (!candLo.contentEquals(problem.realLower)) realLo = candLo
            if (!candHi.contentEquals(problem.realUpper)) realHi = candHi
        }
        val rebuild = matrix.composedRebuilds()
        val nextObj = matrix.objective.takeIf { it !== initialObjective }
        if (dropped.size == 0 && added.isEmpty() && bounds == null && clips.isEmpty() &&
            realLo == null && realHi == null && rebuild.isEmpty && nextObj == null
        ) {
            return SourceDelta()
        }
        return SourceDelta(
            droppedIndices = dropped.toIntArray(),
            addedFactors = added,
            bounds = bounds,
            rebuild = rebuild,
            clippedValueSets = clips,
            realLower = realLo,
            realUpper = realHi,
        ).also { it.objective = nextObj }
    }

    // Extracts a PassDelta from a one-shot finite PresolveMatrix loaded with foldSingleVar = false (1-to-1 slots).
    internal fun extractFiniteDelta(
        problem: BakedProblem,
        matrix: PresolveMatrix,
        initialObjective: LinearObjective? = null,
        extraReconstruct: ((Sample) -> Sample)? = null,
    ): PassDelta {
        if (matrix.infeasible) return PassDelta(infeasible = true)
        val origCount = problem.factors.size
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val coveredPins = Bits(matrix.numBoolVars)
        fun recordPin(f: Factor) {
            if (f is Clause && f.literals.size == 1) {
                val lit = f.literals[0]
                val b = Lit.variable(lit)
                if (b in 0 until matrix.numBoolVars && matrix.columns.boolValueOrNull(b) == Lit.isPositive(lit)) {
                    coveredPins.set(b)
                }
            }
        }
        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
            } else {
                val emitted = materializeSlot(matrix, slot)
                if (emitted.size == 1 && emitted[0] === problem.factors[slot]) {
                    recordPin(emitted[0])
                    continue
                }
                dropped.add(slot)
                for (f in emitted) {
                    recordPin(f)
                    added.add(f)
                }
            }
        }
        for (slot in origCount until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            for (f in materializeSlot(matrix, slot)) {
                recordPin(f)
                added.add(f)
            }
        }
        for (b in 0 until matrix.numBoolVars) {
            if (!coveredPins[b] && !matrix.columns.isBoolEliminated(b) &&
                (matrix.columns.isNewlyPinnedBool(b) || matrix.columns.isInitialBoolPinConsumed(b))
            ) {
                val value = checkNotNull(matrix.columns.boolValueOrNull(b))
                added.add(Clause(intArrayOf(Lit.make(b, value))))
            }
        }
        var domains: Array<IntDomain>? = null
        val curDomains = problem.rootIntDomainsInPlace
        for (v in 0 until matrix.numIntVars) {
            val next = matrix.columns.closedIntDomainOrNull(v) ?: continue
            val prev = curDomains[v]
            if (next.min != prev.min || next.max != prev.max || next.holeCount != prev.holeCount ||
                (next.holeCount > 0L && next != prev)
            ) {
                (domains ?: curDomains.copyOf().also { domains = it })[v] = next
            }
        }
        var realLo: DoubleArray? = null
        var realHi: DoubleArray? = null
        if (matrix.columns.realColumnsModified) {
            val candLo = matrix.columns.copyRealLower()
            val candHi = matrix.columns.copyRealUpper()
            if (!candLo.contentEquals(problem.realLower)) realLo = candLo
            if (!candHi.contentEquals(problem.realUpper)) realHi = candHi
        }
        val rebuild = matrix.composedRebuilds()
        val nextObj = matrix.objective.takeIf { it !== initialObjective }
        val stages = listOfNotNull(rebuild.asSampleLift(), extraReconstruct)
        val reconstruct = if (stages.isEmpty()) null else PresolveRoundEngine.compose(stages)
        if (dropped.size == 0 && added.isEmpty() && domains == null && realLo == null && realHi == null &&
            rebuild.isEmpty && reconstruct == null && nextObj == null
        ) {
            return PassDelta()
        }
        return PassDelta(
            droppedIndices = dropped.toIntArray(),
            addedFactors = added,
            domains = domains,
            reconstruct = reconstruct,
        ).also {
            it.rebuild = rebuild
            it.objective = nextObj
            it.realLower = realLo
            it.realUpper = realHi
        }
    }

    private fun singleOpLong(row: MatrixRow.LongRow): Pair<LinearOp, Long> = when {
        row.excluded -> LinearOp.NE to row.lower
        row.hasLower && row.hasUpper && row.lower == row.upper -> LinearOp.EQ to row.lower
        row.hasUpper && !row.hasLower -> LinearOp.LE to row.upper
        row.hasLower && !row.hasUpper -> LinearOp.GE to row.lower
        else -> error("reified integer row requires a single comparison")
    }

    private fun singleOpWide(row: MatrixRow.WideRow): Pair<LinearOp, BigInt> = when {
        row.excluded -> LinearOp.NE to checkNotNull(row.lower)
        row.hasLower && row.hasUpper && row.lower == row.upper -> LinearOp.EQ to checkNotNull(row.lower)
        row.hasUpper && !row.hasLower -> LinearOp.LE to checkNotNull(row.upper)
        row.hasLower && !row.hasUpper -> LinearOp.GE to checkNotNull(row.lower)
        else -> error("reified integer row requires a single comparison")
    }
}
