package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.CountedLiterals
import com.eignex.klause.factor.bool.toPbOp
import com.eignex.klause.ir.Factor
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
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Single boundary adapter between immutable Problem factors and session-owned PresolveMatrix.
// Isolates all linear factor subclass ingestion and materialization in one file.
internal object PresolveMatrixCodec {
    internal const val INGEST_STOPPED = Int.MIN_VALUE

    // Ingests Problem into a session-owned PresolveMatrix, folding unconditional 0/1-var rows when
    // foldSingleVar is true. Returns null if control stops before load completes; charged work stays on control.
    fun load(
        problem: Problem,
        objective: LinearObjective? = null,
        control: ExecutionControl = ExecutionControl.Never,
        foldSingleVar: Boolean = true,
        seedUnitClauses: Boolean = true,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): PresolveMatrix? = PresolveScan(control).use { scan ->
        ingest(problem, objective, scan, foldSingleVar, seedUnitClauses, tuning) { MatrixColumns.fromProblem(problem) }
    }

    // Ingests BakedProblem using its root-propagated domains and Boolean pins.
    // Returns null if control stops before load completes; charged work stays on control.
    fun loadFinite(
        problem: BakedProblem,
        objective: LinearObjective? = null,
        control: ExecutionControl = ExecutionControl.Never,
        foldSingleVar: Boolean = true,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): PresolveMatrix? = PresolveScan(control).use { scan ->
        ingest(problem, objective, scan, foldSingleVar, tuning = tuning) { MatrixColumns.fromBakedProblem(problem) }
    }

    private inline fun ingest(
        problem: Problem,
        objective: LinearObjective?,
        scan: PresolveScan,
        foldSingleVar: Boolean,
        seedUnitClauses: Boolean = true,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
        columns: () -> MatrixColumns,
    ): PresolveMatrix? {
        if (!chargeColumns(problem, scan)) return null
        val matrix = PresolveMatrix(problem, columns(), objective, tuning)
        val mask = problem.impliedFactorMask
        for (i in problem.factors.indices) {
            if (scan.poll()) return null
            val factor = problem.factors[i]
            val isImplied = mask?.get(i) == true
            if (ingestFactor(matrix, factor, isImplied, scan, foldSingleVar, seedUnitClauses, sourceFactorId = i) ==
                INGEST_STOPPED
            ) {
                return null
            }
        }
        return matrix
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
        outSourceFactorIds: IntArrayList? = null,
    ): Problem? {
        if (!matrix.modified && reuseUnmodifiedOrigins) {
            if (outSourceFactorIds != null) {
                for (i in matrix.source.factors.indices) outSourceFactorIds.add(i)
            }
            return matrix.source
        }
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
                val sourceId = matrix.sourceFactorId(slot)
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
                    outSourceFactorIds?.add(sourceId)
                    if (isImplied) anyImplied = true
                } else {
                    val origin = if (reuseUnmodifiedOrigins) matrix.originOrNull(slot) else null
                    if (origin != null) {
                        outFactors.add(origin)
                        outImplied.add(isImplied)
                        outSourceFactorIds?.add(sourceId)
                        if (isImplied) anyImplied = true
                    } else {
                        val row = checkNotNull(matrix.rowOrNull(slot))
                        scan.charge(row.size.toLong())
                        val emitted = materializeRow(row)
                        for (f in emitted) {
                            outFactors.add(f)
                            outImplied.add(isImplied)
                            outSourceFactorIds?.add(sourceId)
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
                    outSourceFactorIds?.add(-1)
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    internal fun ingestFactor(
        matrix: PresolveMatrix,
        factor: Factor,
        isImplied: Boolean,
        scan: ExecutionControl,
        foldSingleVar: Boolean = true,
        seedUnitClauses: Boolean = true,
        markAsModified: Boolean = false,
        sourceFactorId: Int = -1,
    ): Int {
        val columns = matrix.columns
        fun addSourceRow(row: MatrixRow): Int = matrix.addRow(
            row = row,
            implied = isImplied,
            origin = factor,
            foldSingleVar = foldSingleVar,
            markAsModified = markAsModified,
            control = scan,
            sourceFactorId = sourceFactorId,
        )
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
                matrix.addFactor(
                    factor, implied = isImplied, markAsModified = markAsModified,
                    control = scan, sourceFactorId = sourceFactorId,
                )
            }

            is Linear -> {
                val exactRow = !columns.semantics.relaxesRows(factor.realVars.size)
                if (factor.isImplied) {
                    val lit = factor.activatorLit
                    val boolVar = Lit.variable(lit)
                    val pinned = columns.boolValueOrNull(boolVar)
                    when {
                        foldSingleVar && pinned != null && pinned == Lit.isPositive(lit) -> {
                            val row = rowFromLinearUnconditionalOrNull(factor, exact = exactRow)
                            if (row != null) {
                                matrix.addRow(
                                    row = row,
                                    implied = isImplied,
                                    origin = null,
                                    foldSingleVar = true,
                                    markAsModified = true,
                                    control = scan,
                                    sourceFactorId = sourceFactorId,
                                )
                            } else {
                                matrix.addFactor(
                                    factor, implied = isImplied, markAsModified = markAsModified,
                                    control = scan, sourceFactorId = sourceFactorId,
                                )
                            }
                        }
                        foldSingleVar && pinned != null && pinned != Lit.isPositive(lit) -> {
                            scan.charge(1L)
                            matrix.markModified()
                            -1
                        }
                        else -> matrix.addFactor(
                            factor, implied = isImplied, markAsModified = markAsModified,
                            control = scan, sourceFactorId = sourceFactorId,
                        )
                    }
                } else {
                    val row = rowFromLinearOrNull(factor, exact = exactRow)
                    if (row != null) {
                        addSourceRow(row)
                    } else {
                        matrix.addFactor(
                            factor, implied = isImplied, markAsModified = markAsModified,
                            control = scan, sourceFactorId = sourceFactorId,
                        )
                    }
                }
            }

            is PseudoBoolean -> addSourceRow(rowFromPseudoBoolean(factor))

            is ReifiedPseudoBoolean -> addSourceRow(rowFromReifiedPseudoBoolean(factor))

            is Cardinality -> addSourceRow(rowFromCardinality(factor))

            is ReifiedCardinality -> addSourceRow(rowFromReifiedCardinality(factor))

            is ExactSearchRow -> addSourceRow(rowFromLinearRow(factor))

            else -> {
                val singleRow = (factor.linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull()
                if (singleRow != null) {
                    val row = rowFromLinearRowOrNull(singleRow, scan, columns)
                    if (row != null) {
                        addSourceRow(row)
                    } else if ((scan as? PresolveScan)?.isCancelled() == true || scan()) {
                        INGEST_STOPPED
                    } else {
                        matrix.addFactor(
                            factor, implied = isImplied, markAsModified = markAsModified,
                            control = scan, sourceFactorId = sourceFactorId,
                        )
                    }
                } else {
                    matrix.addFactor(
                        factor, implied = isImplied, markAsModified = markAsModified,
                        control = scan, sourceFactorId = sourceFactorId,
                    )
                }
            }
        }
    }

    internal fun rowFromLinear(factor: Linear, exact: Boolean = true): MatrixRow {
        val activator = if (factor.isEquivalent) factor.activatorBoolVar else LinearRow.ALWAYS
        return checkNotNull(rowFromLinearWithActivatorOrNull(factor, activator, exact))
    }

    internal fun rowFromLinearOrNull(factor: Linear, exact: Boolean): MatrixRow? {
        val activator = if (factor.isEquivalent) factor.activatorBoolVar else LinearRow.ALWAYS
        return rowFromLinearWithActivatorOrNull(factor, activator, exact)
    }

    internal fun rowFromLinearUnconditional(factor: Linear, exact: Boolean = true): MatrixRow =
        checkNotNull(rowFromLinearUnconditionalOrNull(factor, exact))

    internal fun rowFromLinearUnconditionalOrNull(factor: Linear, exact: Boolean): MatrixRow? =
        rowFromLinearWithActivatorOrNull(factor, LinearRow.ALWAYS, exact)

    private fun rowFromLinearWithActivatorOrNull(factor: Linear, activator: Int, exact: Boolean): MatrixRow? {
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

            is LinearStorage.Float64 -> float64RowOrNull(refs, s, activator, exact)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun float64RowOrNull(
        refs: IntArray,
        s: LinearStorage.Float64,
        activator: Int,
        exact: Boolean,
    ): MatrixRow? {
        val n = refs.size
        val discCount = s.discreteCoefficients.size
        val hasRepeatedSources = s.discreteCoefficients.sourceSize != discCount ||
            s.realCoefficients.sourceSize != s.realCoefficients.size
        if (exact && hasRepeatedSources) {
            val exactCoeffs = Array(n) { k ->
                val c = if (k < discCount) {
                    s.discreteCoefficients.exactAt(k)
                } else {
                    s.realCoefficients.exactAt(k - discCount)
                }
                c ?: return null
            }
            return when (val a = s.accepted) {
                is LinearRowSet.Excluded -> {
                    val point = BigFraction.ofDouble(a.point) ?: return null
                    MatrixRow.ofExactFractions(
                        refs, exactCoeffs, lower = point, upper = null, excluded = true, activator = activator,
                    )
                }
                is LinearRowSet.Interval -> {
                    val lower = a.lower?.let { BigFraction.ofDouble(it) ?: return null }
                    val upper = a.upper?.let { BigFraction.ofDouble(it) ?: return null }
                    MatrixRow.ofExactFractions(
                        refs, exactCoeffs, lower = lower, upper = upper,
                        lowerStrict = a.lowerStrict, upperStrict = a.upperStrict, activator = activator,
                    )
                }
            }
        }
        val coeffs = DoubleArray(n) { k ->
            if (k < discCount) s.discreteCoefficients.at(k) else s.realCoefficients.at(k - discCount)
        }
        val lower: Double
        val upper: Double
        val lowerStrict: Boolean
        val upperStrict: Boolean
        val excluded: Boolean
        when (val a = s.accepted) {
            is LinearRowSet.Excluded -> {
                lower = a.point
                upper = Double.POSITIVE_INFINITY
                lowerStrict = false
                upperStrict = false
                excluded = true
            }
            is LinearRowSet.Interval -> {
                lower = a.lower ?: Double.NEGATIVE_INFINITY
                upper = a.upper ?: Double.POSITIVE_INFINITY
                lowerStrict = a.lowerStrict
                upperStrict = a.upperStrict
                excluded = false
            }
        }
        return if (exact) {
            MatrixRow.ofDoubleExact(refs, coeffs, lower, upper, lowerStrict, upperStrict, excluded, activator)
        } else {
            MatrixRow.ofDoubleIfExact(refs, coeffs, lower, upper, lowerStrict, upperStrict, excluded, activator)
        }
    }

    internal fun rowFromPseudoBoolean(factor: PseudoBoolean): MatrixRow = rowFromLinearRow(factor)

    internal fun rowFromReifiedPseudoBoolean(factor: ReifiedPseudoBoolean): MatrixRow = rowFromLinearRow(factor)

    internal fun rowFromCardinality(factor: Cardinality): MatrixRow {
        val lits = factor.literals
        return literalCountRow(lits, LongArray(lits.size) { 1L }, factor.min, factor.max, LinearRow.ALWAYS)
    }

    internal fun rowFromReifiedCardinality(factor: ReifiedCardinality): MatrixRow {
        val lits = factor.distinctLiterals
        val weights = factor.literalWeights
        val coeffs = LongArray(lits.size) { weights.at(it) }
        return literalCountRow(lits, coeffs, factor.min, factor.max, factor.auxBoolVar)
    }

    private fun literalCountRow(lits: IntArray, coeffs: LongArray, min: Int, max: Int, activator: Int): MatrixRow =
        MatrixRow.ofLong(
            refs = IntArray(lits.size) { Term.ofLit(lits[it]) },
            coeffs = coeffs,
            hasLower = true,
            lower = min.toLong(),
            hasUpper = true,
            upper = max.toLong(),
            activator = activator,
        )

    internal fun rowFromLinearRow(row: LinearRow, exact: Boolean = true): MatrixRow {
        val refs = IntArray(row.size) { row.ref(it) }
        return checkNotNull(rowFromConstantsOrNull(refs, row.constants, row.relation, row.strict, row.activator, exact))
    }

    internal fun rowFromLinearRowExactOrNull(row: LinearRow, exact: Boolean): MatrixRow? {
        val refs = IntArray(row.size) { row.ref(it) }
        return rowFromConstantsOrNull(refs, row.constants, row.relation, row.strict, row.activator, exact)
    }

    private fun rowFromLinearRowOrNull(
        row: LinearRow,
        control: ExecutionControl,
        columns: MatrixColumns,
    ): MatrixRow? {
        val n = row.size
        val refs = IntArray(n)
        val scan = control as? PresolveScan
        var realCount = 0
        for (k in 0 until n) {
            if (k > 0 && (k and 63) == 0 && (scan?.isCancelled() ?: control())) return null
            control.charge(1L)
            val ref = row.ref(k)
            refs[k] = ref
            if (Term.isReal(ref)) realCount++
        }
        return rowFromConstantsOrNull(
            refs, row.constants, row.relation, row.strict, row.activator,
            exact = !columns.semantics.relaxesRows(realCount),
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun rowFromConstantsOrNull(
        refs: IntArray,
        constants: LinearConstants,
        op: LinearOp,
        strict: Boolean,
        activator: Int,
        exact: Boolean,
    ): MatrixRow? = when (constants) {
        is IntegerConstants -> {
            val coeffs = LongArray(refs.size) { constants.coeff(it) }
            MatrixRow.ofRelation(refs, coeffs, op, constants.bound, strict, activator)
        }

        is WideConstants -> {
            val coeffs = Array(refs.size) { constants.exactCoeff(it) }
            MatrixRow.ofRelation(refs, coeffs, op, constants.bound, strict, activator)
        }

        is RealConstants -> {
            val intSize = constants.intCoefficients.size
            val hasRepeatedSources = constants.intCoefficients.sourceSize != intSize ||
                constants.realCoefficients.sourceSize != constants.realCoefficients.size
            if (exact && hasRepeatedSources) {
                val exactCoeffs = Array(refs.size) { k ->
                    val c = if (k < intSize) {
                        constants.intCoefficients.exactAt(k)
                    } else {
                        constants.realCoefficients.exactAt(k - intSize)
                    }
                    c ?: return null
                }
                val bound = BigFraction.ofDouble(constants.bound) ?: return null
                MatrixRow.ofExactFractions(
                    refs = refs,
                    coeffs = exactCoeffs,
                    lower = if (op == LinearOp.LE) null else bound,
                    upper = if (op == LinearOp.LE || op == LinearOp.EQ) bound else null,
                    lowerStrict = strict && op == LinearOp.GE,
                    upperStrict = strict && op == LinearOp.LE,
                    excluded = op == LinearOp.NE,
                    activator = activator,
                )
            } else {
                val coeffs = DoubleArray(refs.size) { k ->
                    if (k < intSize) constants.intCoefficients.at(k) else constants.realCoefficients.at(k - intSize)
                }
                if (exact) {
                    MatrixRow.ofRelationExact(refs, coeffs, op, constants.bound, strict, activator)
                } else {
                    MatrixRow.ofRelationIfExact(refs, coeffs, op, constants.bound, strict, activator)
                }
            }
        }
    }

    // Materializes a single canonical MatrixRow back into one or more immutable IR Factors.
    fun materializeRow(row: MatrixRow): List<Factor> = when {
        row.isUnconditional && !row.excluded && !row.hasLower && !row.hasUpper -> emptyList()
        row is MatrixRow.DoubleRow && (!row.isUnconditional || row.hasReals) -> materializeDoubleRow(row)
        row.size == 0 || row is MatrixRow.DoubleRow -> materializeExactRow(row)
        row.isBoolOnly -> materializeBoolRow(row)
        row.isIntOnly -> materializeIntRow(row)
        else -> materializeExactRow(row)
    }

    private fun materializeDoubleRow(row: MatrixRow.DoubleRow): List<Linear> {
        val intStart = row.boolCount
        val realStart = intStart + row.intCount
        val boolLits = IntArray(row.boolCount) { Term.lit(row.refs[it]) }
        val boolCoeffs = row.coeffs.copyOfRange(0, intStart)
        val intVars = IntArray(row.intCount) { Term.intVar(row.refs[intStart + it]) }
        val intCoeffs = row.coeffs.copyOfRange(intStart, realStart)
        val realVars = IntArray(row.realCount) { Term.realVar(row.refs[realStart + it]) }
        val realCoeffs = row.coeffs.copyOfRange(realStart, row.size)
        fun comparison(op: LinearOp): Linear = Linear.real(
            intVars, intCoeffs, realVars, realCoeffs, op,
            bound = if (op == LinearOp.LE) row.upper else row.lower,
            strict = if (op == LinearOp.LE) row.upperStrict else row.lowerStrict,
            reification = reificationOf(row.activator),
            activatorLit = activatorLitOf(row.activator),
            boolLits = boolLits,
            boolCoeffs = boolCoeffs,
        )
        val relation = row.relation
        if (relation != null) return listOf(comparison(relation))
        check(row.isUnconditional) { "reified floating row requires a single comparison" }
        if (realStart == 0 && row.lower < row.upper && !row.lowerStrict && !row.upperStrict) {
            return listOf(Linear.realInterval(intVars, intCoeffs, realVars, realCoeffs, row.lower, row.upper))
        }
        return listOf(comparison(LinearOp.GE), comparison(LinearOp.LE))
    }

    private fun reificationOf(activator: Int): Linear.Reification =
        if (activator == LinearRow.ALWAYS) Linear.Reification.NONE else Linear.Reification.EQUIVALENT

    private fun activatorLitOf(activator: Int): Int =
        if (activator == LinearRow.ALWAYS) Lit.NONE else Lit.make(activator, true)

    private fun materializeExactRow(row: MatrixRow): List<Linear> {
        val coeffs = List(row.size) { checkNotNull(row.exactCoeff(it)) }
        val lower = row.exactLower()
        val upper = row.exactUpper()
        val relation = row.relation
        if (row.size > 0 && row.isUnconditional && !row.lowerStrict && !row.upperStrict && needsInterval(row)) {
            // An integer-only binary64 row derives the scale of each side from its constants.
            val derivesScales = row is MatrixRow.DoubleRow && row.isIntOnly
            val divisors = if (derivesScales) null else row.lowerDivisor to row.upperDivisor
            return listOf(Linear.exactInterval(row.refs, coeffs, lower, upper, sourceDivisors = divisors))
        }
        fun comparison(op: LinearOp): Linear = Linear.exact(
            row.refs, coeffs, op,
            rhs = checkNotNull(if (op == LinearOp.LE) upper else lower),
            strict = if (op == LinearOp.LE) row.upperStrict else row.lowerStrict,
            reification = reificationOf(row.activator),
            activatorLit = activatorLitOf(row.activator),
        )
        if (relation != null) return listOf(comparison(relation))
        require(row.isUnconditional || row.size == 0) {
            "cannot materialize activated two-sided linear interval into equivalent comparisons"
        }
        return listOf(comparison(LinearOp.GE), comparison(LinearOp.LE))
    }

    // Only an interval factor holds two different sides or the source scale of a side.
    private fun needsInterval(row: MatrixRow): Boolean = !row.excluded &&
        (row.relation == null || row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE)

    private fun exactBoolRow(
        lits: IntArray,
        weights: Array<BigInt>,
        op: LinearOp,
        rhs: BigInt,
        activator: Int,
    ): Linear = Linear.exact(
        refs = IntArray(lits.size) { Term.ofLit(lits[it]) },
        coefficients = List(weights.size) { BigFraction.of(weights[it], BIG_ONE) },
        op = op,
        rhs = BigFraction.of(rhs, BIG_ONE),
        reification = reificationOf(activator),
        activatorLit = activatorLitOf(activator),
    )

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
            val wideWeights = Array(weights.size) { bigIntOf(weights[it]) }
            return listOf(exactBoolRow(lits, wideWeights, LinearOp.NE, bigIntOf(lower), activator))
        }
        val n = lits.size
        if (allUnit && activator == LinearRow.ALWAYS && (hasLower || hasUpper)) {
            val lo = if (hasLower) lower.coerceAtLeast(0L) else 0L
            val hi = if (hasUpper) upper.coerceAtMost(n.toLong()) else n.toLong()
            if (lo in 0L..n.toLong() && hi in lo..n.toLong()) {
                return when {
                    lo == 1L && hi == n.toLong() -> listOf(Clause(lits))
                    lo == 0L && hi == n.toLong() - 1L -> listOf(Clause(IntArray(n) { Lit.negate(lits[it]) }))
                    else -> listOf(Cardinality(lits, lo.toInt(), hi.toInt()))
                }
            }
        }
        if (allUnit && hasLower && hasUpper && lower in 0L..n.toLong() && upper in lower..n.toLong()) {
            return listOf(ReifiedCardinality(activator, lits, lower.toInt(), upper.toInt()))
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
            return emitReifiedBoolInterval(
                activator = activator,
                lits = lits,
                weights = Array(n) { bigIntOf(weights[it]) },
                allUnit = allUnit,
                lower = if (hasLower) bigIntOf(lower) else null,
                upper = if (hasUpper) bigIntOf(upper) else null,
            )
        }
        if (hasLower && hasUpper && lower == upper) {
            return listOf(PseudoBoolean(weights, lits, PbOp.EQ, lower))
        }
        return buildList {
            if (hasLower) add(PseudoBoolean(weights, lits, PbOp.GE, lower))
            if (hasUpper) add(PseudoBoolean(weights, lits, PbOp.LE, upper))
        }
    }

    private fun singleIntervalOp(hasLower: Boolean, hasUpper: Boolean, equal: Boolean): LinearOp? = when {
        hasLower && hasUpper && equal -> LinearOp.EQ
        hasLower && !hasUpper -> LinearOp.GE
        !hasLower && hasUpper -> LinearOp.LE
        else -> null
    }

    private fun emitSingleReifiedBool(
        activator: Int,
        lits: IntArray,
        weights: Array<BigInt>,
        op: LinearOp,
        rhs: BigInt,
    ): Factor {
        if (lits.none { Lit.variable(it) == activator }) {
            return ReifiedPseudoBoolean(activator, weights, lits, op.toPbOp(), rhs)
        }
        return exactBoolRow(lits, weights, op, rhs, activator)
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
            return listOf(exactBoolRow(lits, weights, LinearOp.NE, checkNotNull(lower), activator))
        }
        if (activator != LinearRow.ALWAYS) {
            return emitReifiedBoolInterval(activator, lits, weights, allUnit = false, lower, upper)
        }
        if (lower != null && upper != null && lower == upper) {
            return listOf(PseudoBoolean(weights, lits, PbOp.EQ, lower))
        }
        return buildList {
            lower?.let { add(PseudoBoolean(weights, lits, PbOp.GE, it)) }
            upper?.let { add(PseudoBoolean(weights, lits, PbOp.LE, it)) }
        }
    }

    private fun emitReifiedBoolInterval(
        activator: Int,
        lits: IntArray,
        weights: Array<BigInt>,
        allUnit: Boolean,
        lower: BigInt?,
        upper: BigInt?,
    ): List<Factor> {
        var totalWeight = BIG_ZERO
        for (w in weights) totalWeight += w
        if ((lower != null && upper != null && lower > upper) ||
            (upper != null && upper < BIG_ZERO) ||
            (lower != null && lower > totalWeight)
        ) {
            return listOf(Clause(intArrayOf(Lit.make(activator, false))))
        }
        if ((lower == null || lower <= BIG_ZERO) && (upper == null || upper >= totalWeight)) {
            return listOf(Clause(intArrayOf(Lit.make(activator, true))))
        }
        val hasEffectiveLower = lower != null && lower > BIG_ZERO
        val hasEffectiveUpper = upper != null && upper < totalWeight
        val minClamped = if (hasEffectiveLower) checkNotNull(lower) else BIG_ZERO
        val maxClamped = if (hasEffectiveUpper) checkNotNull(upper) else totalWeight
        if (allUnit) {
            val min = minClamped.toLongExact().toInt()
            return listOf(ReifiedCardinality(activator, lits, min, maxClamped.toLongExact().toInt()))
        }
        val singleOp = singleIntervalOp(hasEffectiveLower, hasEffectiveUpper, minClamped == maxClamped)
        if (singleOp != null) {
            val rhs = if (singleOp == LinearOp.LE) maxClamped else minClamped
            return listOf(emitSingleReifiedBool(activator, lits, weights, singleOp, rhs))
        }
        if (totalWeight <= bigIntOf(Int.MAX_VALUE)) {
            return listOf(
                ReifiedCardinality(
                    auxBoolVar = activator,
                    terms = CountedLiterals.ofWeighted(
                        lits,
                        LongArray(weights.size) { weights[it].toLongExact() },
                        totalWeight.toLongExact().toInt(),
                    ),
                    min = minClamped.toLongExact().toInt(),
                    max = maxClamped.toLongExact().toInt(),
                ),
            )
        }
        error("cannot materialize reified two-sided Boolean interval with weight sum exceeding Int.MAX_VALUE")
    }

    private fun materializeIntRow(row: MatrixRow): List<Linear> {
        if (row.isUnconditional && needsInterval(row)) return materializeExactRow(row)
        val op = row.relation ?: error("reified integer row requires a single comparison")
        val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
        val activatorLit = activatorLitOf(row.activator)
        val factor = when (row) {
            is MatrixRow.LongRow -> {
                val bound = if (op == LinearOp.LE) row.upper else row.lower
                if (row.isUnconditional) {
                    Linear(row.coeffs, vars, op, bound)
                } else {
                    Linear.reified(activatorLit, row.coeffs, vars, op, bound)
                }
            }
            is MatrixRow.WideRow -> {
                val bound = checkNotNull(if (op == LinearOp.LE) row.upper else row.lower)
                if (row.isUnconditional) {
                    Linear(vars, row.coeffs, op, bound)
                } else {
                    Linear.reified(activatorLit, vars, row.coeffs, op, bound)
                }
            }
            is MatrixRow.DoubleRow -> return materializeExactRow(row)
        }
        return listOf(factor)
    }
}
