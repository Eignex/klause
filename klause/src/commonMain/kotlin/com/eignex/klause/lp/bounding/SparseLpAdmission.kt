package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.exactBounds
import com.eignex.klause.lp.engine.exactConstant
import com.eignex.klause.lp.engine.exactCost
import com.eignex.klause.lp.engine.exactRhs
import com.eignex.klause.lp.engine.exactShift
import com.eignex.klause.lp.engine.forEachRationalColumn
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.LpSparseRootLayout
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.CONSTRUCTION_BATCH_SIZE
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.magnitudeBitLength
import kotlin.math.abs

internal const val SPARSE_LP_MAX_WORK = 150_000_000L
internal const val SPARSE_LP_MAX_ALLOCATION = 2L * 1024L * 1024L * 1024L
internal const val SPARSE_LP_MAX_FACTOR_ENTRIES = 2_000_000L
internal const val SPARSE_LP_MAX_FACTOR_WORK = 8_000_000L
internal const val SPARSE_LP_CHECKING_ALLOCATION = 16L * 1024L * 1024L
private const val MAX_DIMENSION = 65_536L
private const val MAX_ENTRIES = 1_000_000L
internal const val SPARSE_LP_MAX_PREPARATION_WORK = 8_000_000L
private const val MAX_AUTOMATIC_FILL_RISK = 8_000_000L
private const val MAX_SPARSE_PAIR_RATIO = 8L
private const val ROW_EXCESS_AXIS = MAX_SPARSE_PAIR_RATIO + 1L
private const val MAX_SOURCE_ROW_OFFSET = (ROW_EXCESS_AXIS / 2L) * ((ROW_EXCESS_AXIS + 1L) / 2L)
private const val EXACT_BINARY64_INTEGER_BITS = 53
private const val UNSUPPORTED_SOURCE_ROW = -1

internal class SparseLpAdmission(val metrics: Map<String, Long>, val sourceLayout: LpRelaxation? = null) {
    val admitted: Boolean get() = metrics["Admitted"] == 1L
    val work: Long get() = metrics["PreparationWork"] ?: 0L
}

internal fun LpConfig.permitsAutomaticSparse(portfolioDefault: Boolean): Boolean =
    permitsAutomaticSparse() || (portfolioDefault && LpTechnique.AUTOMATIC_SPARSE !in overrides &&
        LpTechnique.SPARSE_TRIAL.timing in emphasis.timings && overrides[LpTechnique.SPARSE_TRIAL] != false)

internal fun permitsDefaultSparseShape(problem: Problem, rows: Long): Boolean =
    problem.numBoolVars == 0 && problem.numRealVars == 0 && sparseShapeFits(rows, problem.numIntVars.toLong()) &&
        rows * rows <= SPARSE_LP_MAX_FACTOR_WORK

private fun sparseShapeFits(rows: Long, columns: Long): Boolean = rows + columns <= MAX_DIMENSION

private fun sparsePreparationWork(rows: Long, columns: Long, entries: Long, lowOverlapOnly: Boolean = false): Long =
    (if (lowOverlapOnly) 33L else 32L) * (entries + columns + rows)

private fun sparsePreparationFits(
    rows: Long,
    columns: Long,
    entries: Long,
    allowance: Long,
    lowOverlapOnly: Boolean = false,
): Boolean = entries <= MAX_ENTRIES && sparsePreparationWork(rows, columns, entries, lowOverlapOnly) <= allowance

internal fun permitsDefaultSparseSource(problem: Problem): Boolean {
    val factors = problem.numFactors.toLong()
    if (!permitsDefaultSparseShape(problem, factors)) return false
    // Each compact source factor emits at most two declared sides.
    var rows = 2L * factors
    if (!LpAutoConfig.compactSourceExceedsBaseCap(problem, rows)) return false
    for (factor in problem.factors) {
        rows -= 2 - sparseSourceSides(factor)
        if (!LpAutoConfig.compactSourceExceedsBaseCap(problem, rows)) return false
    }
    if (!permitsDefaultSparseShape(problem, rows) || problem.intBounds.hasOpenSides) return false
    val overlap = SparseSourceRowOverlap(rows)
    return problem.factors.all(overlap::include) && overlap.permitsDefault
}

internal class SparseSourceRowOverlap(private val rowCount: Long) {
    private var supported = true
    private var entries = 0L
    private var excess = 0L
    var inspectedRows = 0
        private set

    val permitsDefault: Boolean
        get() = supported && excess <= 0L

    fun include(factor: Factor): Boolean {
        if (!supported) return false
        val sides = sparseSourceSides(factor)
        inspectedRows += sides
        val size = compactSourceRowSize(factor)
        val sideEntries = sides.toLong() * size
        if (size == UNSUPPORTED_SOURCE_ROW || entries + sideEntries > MAX_ENTRIES) {
            supported = false
            return false
        }
        entries += sideEntries
        val nonzeros = sourceRowNonzeros(factor).toLong()
        excess += sides * nonzeros * (nonzeros - ROW_EXCESS_AXIS)
        // Even a row at the minimum of the excess quadratic cannot offset more than this.
        if (excess > MAX_SOURCE_ROW_OFFSET * (rowCount - inspectedRows)) supported = false
        return supported
    }
}

private fun sourceRowPairs(size: Int): Long = size.toLong() * maxOf(0, size - 1)

private fun sparseSourceSides(factor: Factor): Int =
    if (factor is ExactLinearInterval) factor.linearForm.rows.size else 1

private fun compactSourceRow(factor: Factor): LinearRow? =
    if (factor is ExactLinearInterval) factor.linearForm.rows.first() else factor as? LinearRow

private fun sourceRowNonzeros(factor: Factor): Int {
    val row = compactSourceRow(factor) ?: return 0
    val coefficients = (row.constants as IntegerConstants).coefficients
    return if (coefficients is UnitConsts) row.size else (0 until row.size).count { coefficients.at(it) != 0L }
}

private fun compactSourceRowSize(factor: Factor): Int = when (factor) {
    is Linear -> if (factor.integerConstants != null && factor.op != LinearOp.NE) factor.vars.size
    else UNSUPPORTED_SOURCE_ROW
    is ExactLinear -> if (!factor.strict && factor.constants is IntegerConstants &&
        factor.activator == LinearRow.ALWAYS && factor.relation != LinearOp.NE
    ) factor.size else UNSUPPORTED_SOURCE_ROW
    is ExactLinearInterval -> if (factor.coefficientStorage is IntegerConstants) factor.size else UNSUPPORTED_SOURCE_ROW
    is SymmetryHandling -> 0
    else -> UNSUPPORTED_SOURCE_ROW
}

// Source admission bounds assembly before allocating it. Only compact linear rows are eligible;
// expanded hulls and guarded layouts need their own allocation reservations.
@Suppress("CyclomaticComplexMethod")
internal suspend fun SequenceScope<Unit>.prepareSparseLpAdmission(
    problem: Problem,
    objective: LinearObjective?,
    cancellation: ExecutionControl = ExecutionControl.Never,
    workAllowance: Long = SPARSE_LP_MAX_WORK,
    sourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
    automatic: Boolean = false,
    queryWorkAllowance: Long = workAllowance,
    lowOverlapOnly: Boolean = false,
): SparseLpAdmission {
    val columns = problem.numIntVars.toLong() + problem.numBoolVars + problem.numRealVars
    var rows = problem.factors.size.toLong()
    var entries = 0L
    var sourceNonzeros = 0L
    var inspected = 0L
    var assemblyWork = 0L
    var sourceFillRisk = 0L
    val preparationAllowance = minOf(SPARSE_LP_MAX_PREPARATION_WORK, workAllowance.coerceAtLeast(0L))
    fun decline(reason: String) = SparseLpAdmission(mapOf("Decline$reason" to 1L,
        "PreparationWork" to maxOf(inspected, assemblyWork), "Automatic" to if (automatic) 1L else 0L,
        "SourceInspectedFillRisk" to sourceFillRisk))
    fun unaffordableSourcePass(additionalWork: Long = 0L): SparseLpAdmission? {
        if (!automatic) return null
        val pass = sparsePassWork(rows, columns, entries, sourceFillRisk)
        val total = sparsePreparationWork(rows, columns, entries) + pass + additionalWork
        if (total <= queryWorkAllowance) return null
        return SparseLpAdmission(decline("QueryWork").metrics + mapOf(
            "SourceEstimatedPassWork" to pass, "SourceEstimatedPassTotalWork" to total,
            "QueryWorkAllowance" to queryWorkAllowance))
    }
    if ((problem as? BakedProblem)?.factorProjections?.builtInRelaxation == false) return decline("Projection")
    if (!sparseShapeFits(rows, columns)) return decline("Shape")
    if (cancellation()) return decline("Cancelled")
    if (lowOverlapOnly && !permitsDefaultSparseShape(problem, rows)) return decline("SourceOverlap")
    val cache = if (automatic && sourcePreparation == LpSourcePreparation.ADMITTED && objective != null)
        (problem as? BakedProblem)?.factorProjections?.lpPreparation else null
    if (objective != null) {
        cache?.reusableSparseRoot(problem, objective, preparationAllowance, queryWorkAllowance, lowOverlapOnly)?.let {
            if (cancellation()) return decline("Cancelled")
            val metrics = it.metrics + mapOf(
                "PreparationWork" to 1L, "ReusedPreparationWork" to it.preparationWork,
                "SourceEstimatedPassTotalWork" to it.sourceQueryWork, "QueryWorkAllowance" to queryWorkAllowance,
            )
            return if (it.metrics.getValue("EstimatedProbeTotalWork") <= queryWorkAllowance) {
                SparseLpAdmission(metrics, it.relaxation)
            } else {
                SparseLpAdmission(metrics + mapOf("Admitted" to 0L, "DeclineQueryWork" to 1L))
            }
        }
    }
    val optimisticPassWork = sparsePassWork(rows, columns, 0L, 0L)
    if (automatic && optimisticPassWork > queryWorkAllowance) {
        return SparseLpAdmission(decline("QueryWork").metrics + mapOf(
            "SourceEstimatedPassWork" to optimisticPassWork, "QueryWorkAllowance" to queryWorkAllowance))
    }
    if (!sparsePreparationFits(rows, columns, 0L, preparationAllowance)) return decline("PreparationWork")
    for ((index, factor) in problem.factors.withIndex()) {
        if (cancellation()) return decline("Cancelled")
        inspected++
        if (factor is ExactLinear && factor.strict) return decline("StrictRow")
        val size = compactSourceRowSize(factor)
        if (size == UNSUPPORTED_SOURCE_ROW) return decline("Source")
        val sides = sparseSourceSides(factor)
        rows += sides - 1
        if (!sparseShapeFits(rows, columns)) return decline("Shape")
        if (lowOverlapOnly && rows * rows > SPARSE_LP_MAX_FACTOR_WORK) return decline("SourceOverlap")
        entries += sides.toLong() * size
        val exceedsPreparation = !sparsePreparationFits(rows, columns, entries, preparationAllowance)
        if (lowOverlapOnly && exceedsPreparation) return decline("PreparationWork")
        val nonzeros = if (lowOverlapOnly) {
            inspected += size
            sourceRowNonzeros(factor)
        } else size
        sourceNonzeros += sides.toLong() * nonzeros
        sourceFillRisk += sides * sourceRowPairs(nonzeros)
        if (automatic && sourceFillRisk > MAX_AUTOMATIC_FILL_RISK) return decline("FillRisk")
        if (exceedsPreparation) return decline("PreparationWork")
        if ((index + 1) % CONSTRUCTION_BATCH_SIZE == 0) {
            // Additional rows only increase the forecast for this fixed layout shape.
            unaffordableSourcePass()?.let { return it }
            yield(Unit)
        }
    }
    val reservation = sparseLpStorage(rows, columns, entries)
    if (reservation > SPARSE_LP_MAX_ALLOCATION) return decline("Storage")
    unaffordableSourcePass()?.let { return it }
    val sourceAssemblyWork = sparsePreparationWork(rows, columns, entries)
    val sourcePassWork = sparsePassWork(rows, columns, entries, sourceFillRisk)
    if (lowOverlapOnly) {
        val pairAllowance = MAX_SPARSE_PAIR_RATIO * sourceNonzeros - sourceFillRisk
        if (pairAllowance < 0L) return decline("SourceOverlap")
        val overlapWork = sparsePreparationWork(rows, columns, entries, lowOverlapOnly = true) - sourceAssemblyWork
        if (!sparsePreparationFits(rows, columns, entries, preparationAllowance, lowOverlapOnly = true)) {
            return decline("PreparationWork")
        }
        unaffordableSourcePass(overlapWork)?.let { return it }
        val pairs = sourceColumnPairs(problem, cancellation) { inspected += it }
            ?: return decline("Cancelled")
        if (pairs > pairAllowance) {
            return SparseLpAdmission(decline("SourceOverlap").metrics + ("SourceColumnIntersectionRisk" to pairs))
        }
        assemblyWork = overlapWork
    }
    assemblyWork += sourceAssemblyWork
    val relaxation = try {
        val relaxer = CpToLpRelaxation(problem, objective, deferred = true,
            reuseSourceTemplates = sourcePreparation != LpSourcePreparation.DISABLED,
            reuseTemplateIndexes = sourcePreparation != LpSourcePreparation.OBJECT,
            reuseTemplateMetadata = sourcePreparation == LpSourcePreparation.ADMITTED,
            earnTemplatePreparation = sourcePreparation == LpSourcePreparation.ADMITTED)
        relaxer.preparation().forEach {
            if (cancellation()) return decline("Cancelled")
            yield(Unit)
        }
        relaxer.build(RootDomains(problem), cancellation = cancellation)
    } catch (_: LpAssemblyCancelled) {
        return decline("Cancelled")
    } catch (_: CheckedLongOverflowException) {
        return decline("ScalarWidth")
    }
    if (cancellation()) return decline("Cancelled")
    val model = relaxation.model
    val estimate = estimateSparseLpAdmission(model, assemblyWork, cancellation, automatic, queryWorkAllowance,
        lowOverlapOnly)
    val reusable = estimate.admitted && problem.numRealVars == 0 && relaxation.persistentEligible &&
        !model.hasContinuous && relaxation.colVarId.all { it >= 0 } &&
        model.extent() * LpNodeOverhead.BUILD <= assemblyWork
    if (cancellation()) return decline("Cancelled")
    if (!reusable) return estimate
    if (cache != null && objective != null) {
        val sourceWork = assemblyWork + sourcePassWork
        cache.retainSparseRoot(LpSparseRootLayout(problem, objective, relaxation, estimate.metrics, assemblyWork,
            sourceWork, lowOverlapOnly))
    }
    return SparseLpAdmission(estimate.metrics, relaxation)
}

// The source test avoids emission when declared overlap already exceeds the default policy.
private suspend fun SequenceScope<Unit>.sourceColumnPairs(
    problem: Problem,
    cancellation: ExecutionControl,
    charge: (Long) -> Unit,
): Long? {
    val degree = IntArray(problem.numIntVars)
    charge(degree.size.toLong())
    var columnPairs = 0L
    var termsSinceYield = 0
    for (factor in problem.factors) {
        if (cancellation()) {
            charge(termsSinceYield.toLong())
            return null
        }
        charge(1L)
        val row = compactSourceRow(factor) ?: continue
        val sides = sparseSourceSides(factor)
        val coefficients = (row.constants as IntegerConstants).coefficients
        for (k in 0 until row.size) {
            if (coefficients.at(k) != 0L) {
                val column = Term.intVar(row.ref(k))
                columnPairs += sides * (2L * degree[column] + sides - 1)
                degree[column] += sides
            }
            if (++termsSinceYield == CONSTRUCTION_BATCH_SIZE) {
                charge(termsSinceYield.toLong())
                termsSinceYield = 0
                if (cancellation()) return null
                yield(Unit)
            }
        }
    }
    charge(termsSinceYield.toLong())
    return columnPairs
}

// Reserve capped factor storage, CSC, exact authority, temporary maps, transforms and scratch.
// Disconnected blocks share this owner's global workspace and storage caps.
private fun sparseLpStorage(rows: Long, columns: Long, entries: Long): Long =
    minOf(rows * rows * 3L, SPARSE_LP_MAX_FACTOR_ENTRIES) * 256L +
        entries * 512L + (rows + columns) * 4096L + SPARSE_LP_CHECKING_ALLOCATION

// This owner refreshes one monolithic basis even when the source graph has independent blocks.
private fun sparseQueryWork(rows: Long, columns: Long, entries: Long, fillRisk: Long): Long =
    rows * rows * rows + (entries + rows + columns) * minOf(rows, columns) + fillRisk

// Global scans and basis-vector passes span all rows even when factor arithmetic stays within blocks.
private fun sparsePassWork(rows: Long, columns: Long, entries: Long, fillRisk: Long): Long =
    (entries + rows + columns) * rows + fillRisk

@Suppress("LongMethod", "CyclomaticComplexMethod")
internal fun estimateSparseLpAdmission(
    model: LpModel,
    preparationWork: Long = 0L,
    cancellation: ExecutionControl = ExecutionControl.Never,
    automatic: Boolean = false,
    queryWorkAllowance: Long = SPARSE_LP_MAX_WORK,
    lowOverlapOnly: Boolean = false,
): SparseLpAdmission {
    fun decline(reason: String) = SparseLpAdmission(mapOf("Decline$reason" to 1L,
        "PreparationWork" to preparationWork, "Automatic" to if (automatic) 1L else 0L))
    val dimensions = model.n.toLong() + model.m
    if (dimensions > MAX_DIMENSION) return decline("Shape")
    val parent = IntArray(dimensions.toInt()) { it }
    val rank = IntArray(parent.size)
    val rowDegree = IntArray(model.m)
    fun root(id: Int): Int {
        var at = id
        while (parent[at] != at) {
            parent[at] = parent[parent[at]]
            at = parent[at]
        }
        return at
    }
    fun union(left: Int, right: Int) {
        var a = root(left)
        var b = root(right)
        if (a == b) return
        if (rank[a] < rank[b]) {
            val swap = a
            a = b
            b = swap
        }
        parent[b] = a
        if (rank[a] == rank[b]) rank[a]++
    }
    var entries = 0L
    var scalarBits = 1
    var columnPairs = 0L
    val integralStorage = !model.hasContinuous
    fun number(value: BigFraction) {
        scalarBits = maxOf(scalarBits, value.num.magnitudeBitLength(), value.den.magnitudeBitLength())
    }
    fun entry(row: Int, column: Int) {
        entries++
        rowDegree[row]++
        union(row, model.m + column)
    }
    for (column in 0 until model.n) {
        if (cancellation()) return decline("Cancelled")
        val before = entries
        if (integralStorage) {
            model.forEachInColumn(column) { row, value ->
                scalarBits = maxOf(scalarBits, signedMagnitudeBits(value))
                if (value != 0L) entry(row, column)
            }
        } else {
            model.forEachRationalColumn(column) { row, value ->
                number(value)
                if (!value.isZero) entry(row, column)
            }
        }
        if (entries > MAX_ENTRIES) return decline("Entries")
        val degree = entries - before
        columnPairs += degree * (degree - 1L)
    }
    if (integralStorage) {
        scalarBits = maxOf(scalarBits, integralVectorBits(model))
    } else {
        for (row in 0 until model.m) number(model.exactRhs(row))
        for (column in 0 until model.numVars) {
            number(model.exactCost(column))
            if (column < model.n) number(model.exactShift(column))
            val bounds = model.exactBounds(column)
            bounds.lower?.let { number(it.number.value) }
            bounds.upper?.let { number(it.number.value) }
        }
        number(model.exactConstant())
        model.exactState?.model?.objective?.let {
            number(it.scale.value)
            number(it.externalConstant.value)
        }
    }
    val componentRows = IntArray(parent.size)
    val componentColumns = IntArray(parent.size)
    for (row in 0 until model.m) componentRows[root(row)]++
    for (column in 0 until model.n) componentColumns[root(model.m + column)]++
    var components = 0L
    var largestRows = 0L
    var largestColumns = 0L
    var componentRowCubes = 0L
    for (id in parent.indices) {
        if (componentRows[id] + componentColumns[id] == 0) continue
        components++
        largestRows = maxOf(largestRows, componentRows[id].toLong())
        largestColumns = maxOf(largestColumns, componentColumns[id].toLong())
        val rows = componentRows[id].toLong()
        componentRowCubes += rows * rows * rows
    }
    val fillRisk = rowDegree.sumOf { it.toLong() * maxOf(0, it - 1) }
    val storage = sparseLpStorage(model.m.toLong(), model.n.toLong(), entries)
    val queryWork = sparseQueryWork(model.m.toLong(), model.n.toLong(), entries, fillRisk)
    // Sparse updates cannot connect these emitted blocks; ordering and recovery still use one owner.
    val orderingWork = model.m.toLong() * model.m
    val factorAttemptForecast = componentRowCubes + orderingWork
    val factorAttemptWork = minOf(factorAttemptForecast, SPARSE_LP_MAX_FACTOR_WORK)
    val lowOverlap = orderingWork <= SPARSE_LP_MAX_FACTOR_WORK &&
        integralStorage && scalarBits <= EXACT_BINARY64_INTEGER_BITS &&
        fillRisk + columnPairs <= MAX_SPARSE_PAIR_RATIO * entries
    val reserveSparseFactor = lowOverlapOnly && lowOverlap && factorAttemptForecast > SPARSE_LP_MAX_FACTOR_WORK
    // One funded attempt can supply a checked automatic root bound. Continuations pay their own work.
    val factorAttempts = if (automatic) 1L else 2L
    val probeWork = factorAttempts * factorAttemptWork +
        sparsePassWork(model.m.toLong(), model.n.toLong(), entries, fillRisk)
    val decline = when {
        scalarBits > 128 -> "ScalarWidth"
        storage > SPARSE_LP_MAX_ALLOCATION -> "Storage"
        preparationWork > SPARSE_LP_MAX_PREPARATION_WORK -> "PreparationWork"
        automatic && fillRisk > MAX_AUTOMATIC_FILL_RISK -> "FillRisk"
        lowOverlapOnly && !lowOverlap -> "Overlap"
        automatic && factorAttemptForecast > SPARSE_LP_MAX_FACTOR_WORK && !reserveSparseFactor -> "FactorForecast"
        automatic && preparationWork + probeWork > queryWorkAllowance -> "QueryWork"
        else -> null
    }
    return SparseLpAdmission(buildMap {
        put("Rows", model.m.toLong())
        put("Automatic", if (automatic) 1L else 0L)
        put("Columns", model.n.toLong())
        put("Nonzeros", entries)
        put("Components", components)
        put("LargestComponentRows", largestRows)
        put("LargestComponentColumns", largestColumns)
        put("ScalarBits", scalarBits.toLong())
        put("RowIntersectionRisk", fillRisk)
        put("ColumnIntersectionRisk", columnPairs)
        if (reserveSparseFactor) put("FullFactorGrantForecast", 1L)
        if (automatic) put("FillRiskLimit", MAX_AUTOMATIC_FILL_RISK)
        put("EstimatedMonolithicQueryWork", queryWork)
        put("EstimatedFactorAttemptWork", factorAttemptWork)
        put("FactorAttemptForecast", factorAttemptForecast)
        put("EstimatedProbeWork", probeWork)
        put("EstimatedProbeTotalWork", preparationWork + probeWork)
        put("QueryWorkAllowance", queryWorkAllowance)
        put("FactorEntryLimit", SPARSE_LP_MAX_FACTOR_ENTRIES)
        put("FactorWorkLimit", SPARSE_LP_MAX_FACTOR_WORK)
        put("ReservedBytes", storage)
        put("CheckingReservedBytes", SPARSE_LP_CHECKING_ALLOCATION)
        put("PreparationWork", preparationWork)
        put("WorkLimit", SPARSE_LP_MAX_WORK)
        put("StorageLimit", SPARSE_LP_MAX_ALLOCATION)
        put("Admitted", if (decline == null) 1L else 0L)
        decline?.let { put("Decline$it", 1L) }
    })
}

private fun integralVectorBits(model: LpModel): Int {
    var bits = signedMagnitudeBits(model.objConstant)
    for (row in 0 until model.m) bits = maxOf(bits, signedMagnitudeBits(model.rhs[row]))
    for (column in 0 until model.numVars) {
        bits = maxOf(bits, signedMagnitudeBits(model.cost[column]))
        if (column < model.n) bits = maxOf(bits, signedMagnitudeBits(model.loShift[column]))
        // Normalized lower sides are zero. Probe upper sides are absent from the exact box.
        if (model.hasUpper[column] && (column >= model.n || !model.probeClampedHi[column])) {
            bits = maxOf(bits, signedMagnitudeBits(model.upper[column]))
        }
    }
    return bits
}

private fun signedMagnitudeBits(value: Long): Int =
    if (value == Long.MIN_VALUE) Long.SIZE_BITS else Long.SIZE_BITS - abs(value).countLeadingZeroBits()
