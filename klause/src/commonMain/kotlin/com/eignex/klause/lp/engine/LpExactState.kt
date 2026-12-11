package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus

internal data class LpMatrixProjectionStatus(val underflows: Int, val overflows: Int)

internal class LpProjectionStop : RuntimeException()

internal class LpProjectionMeter(
    private var workLimit: Long = Long.MAX_VALUE,
    private val allocationLimit: Long = Long.MAX_VALUE,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    var matrixWork: Long = 0L
        private set
    var vectorWork: Long = 0L
        private set
    var allocation: Long = 0L
        private set
    var decline: ContinuationDecline? = null
        private set
    val work: Long get() = matrixWork + vectorWork

    init {
        require(workLimit >= 0L && allocationLimit >= 0L)
    }

    fun poll() {
        if (cancellation.pollStop()) stop(ContinuationDecline.CANCELLED)
    }

    fun restrictWork(limit: Long) {
        setWorkLimit(minOf(workLimit, limit))
    }

    fun setWorkLimit(limit: Long) {
        require(limit >= 0L)
        workLimit = limit
        if (work > workLimit) throw LpProjectionStop()
    }

    fun reserveVectors(model: ExactLpModel, materialize: Boolean = true) {
        val vectors = model.m.toLong() + model.numVars + model.n
        reserve(vectors * 4L + 1L, if (materialize) vectors * 64L + 512L else 0L, matrix = false)
    }

    fun reserve(work: Long, bytes: Long, matrix: Boolean) {
        if (cancellation.pollStop(work.coerceIn(1L, Int.MAX_VALUE.toLong()).toInt())) {
            stop(ContinuationDecline.CANCELLED)
        }
        if (work < 0L || work > workLimit - this.work) stop(ContinuationDecline.WORK)
        if (bytes < 0L || bytes > allocationLimit - allocation) stop(ContinuationDecline.ALLOCATION)
        if (matrix) matrixWork += work else vectorWork += work
        allocation += bytes
    }

    private fun stop(reason: ContinuationDecline): Nothing {
        decline = reason
        throw LpProjectionStop()
    }
}

internal data class LpBoundAssertion(
    val column: Int,
    val upper: Boolean,
    val side: ExactLpSide,
    val witness: Long,
    val depth: Int,
)

internal data class LpBoundConflict(val column: Int, val lower: LpBoundAssertion, val upper: LpBoundAssertion)

internal class LpProjectedScalarChanges(val bounds: IntArray, val costs: IntArray)

internal class LpExactState internal constructor(
    val baseModel: ExactLpModel,
    assertions: List<LpBoundAssertion> = emptyList(),
    scopes: List<Int> = emptyList(),
    val matrixRevision: Long = 0L,
    val boundRevision: Long = 0L,
    val objectiveRevision: Long = 0L,
    val popRevision: Long = 0L,
    changedColumns: List<Int> = emptyList(),
    val rows: LpScopedRows = LpScopedRows.initial(baseModel.m),
    val rowRevision: Long = 0L,
    // The predecessor on the trail. When it shares the base model and rows, only columns whose assertions differ
    // are rebuilt; rebuilding and rechecking every column per push costs more than the node on a large model.
    previous: LpExactState? = null,
) {
    private val activeAssertions: List<LpBoundAssertion> = if (
        previous != null && assertions === previous.activeAssertions
    ) {
        assertions
    } else assertions.toList()
    private val scopeMarks = scopes.toList()
    private val changed = changedColumns.toList()
    private val lower: Array<LpBoundAssertion?>
    private val upper: Array<LpBoundAssertion?>
    private val inconsistent: BooleanArray
    private var projection: LpMatrixProjection? = null
    private var projectionAttempted = false
    private var vectors: LpVectorProjection? = null
    private var ownerView: LpModel? = null
    private var inheritedVectors: LpVectorProjection? = null
    private var projectionColumns = intArrayOf()
    private var projectionCosts = intArrayOf()
    private var projectionObjective = false

    // Tokens identify adjacent scalar revisions without retaining a predecessor's state or cached vectors.
    private val scalarIdentity = Any()
    internal val boundSnapshotIdentity: Any get() = scalarIdentity
    private var scalarPredecessor: Any? = null
    private val boundPredecessor: Any?
    private val changedBounds: Set<Int>

    // Whether every right-hand side, cost, bound and origin projects to a finite double; null until checked.
    private var scalarsProjectable: Boolean? = null

    val assertions: List<LpBoundAssertion> get() = activeAssertions.toList()
    internal val assertionView: List<LpBoundAssertion> get() = activeAssertions
    val scopes: List<Int> get() = scopeMarks.toList()
    val changedColumns: List<Int> get() = changed.toList()
    val depth: Int get() = scopeMarks.size
    val model: ExactLpModel
    val conflict: LpBoundConflict?
    val trailStorageUnits: Long

    // Compatible descendants can retain an upper bound after popping, so only greater witnesses skip lookup.
    val assertionWitnessCeiling: Long

    internal fun probeBound(column: Int, upper: Boolean, endpoint: Long, meter: LpProjectionMeter): LpExactState? {
        if (column !in 0 until model.n || boundRevision == Long.MAX_VALUE) return null
        meter.reserve(activeAssertions.size.toLong() + 4L, 0L, matrix = false)
        val origin = model.column(column).origin.value
        var bits = Long.SIZE_BITS
        fun include(number: ExactLpNumber?) {
            if (number != null) {
                bits = maxOf(bits, number.value.num.magnitudeBitLength(), number.value.den.magnitudeBitLength())
            }
        }
        include(model.column(column).origin)
        include(model.column(column).bounds.lower?.number)
        include(model.column(column).bounds.upper?.number)
        include(baseModel.column(column).bounds.lower?.number)
        include(baseModel.column(column).bounds.upper?.number)
        for (assertion in activeAssertions) if (assertion.column == column) include(assertion.side.number)
        val words = (bits.toLong() + Long.SIZE_BITS - 1L) / Long.SIZE_BITS
        val entries = model.numVars.toLong() + activeAssertions.size + scopeMarks.size
        val comparisons = 8L * (activeAssertions.size.toLong() + 4L)
        val square = words * words
        val construction = 8L * entries - 2L * model.numVars + 64L
        if (square > (Long.MAX_VALUE - construction) / comparisons) throw LpProjectionStop()
        meter.reserve(construction + comparisons * square,
            128L * entries + 1024L + 64L * words, matrix = false)
        var witness = 0L
        for (assertion in activeAssertions) {
            if (assertion.witness >= witness) {
                if (assertion.witness == Long.MAX_VALUE) return null
                witness = assertion.witness + 1L
            }
        }
        val side = ExactLpSide(ExactLpNumber.of(BigFraction.ofLong(endpoint) - origin))
        return LpExactState(baseModel,
            activeAssertions + LpBoundAssertion(column, upper, side, witness, depth), scopeMarks,
            matrixRevision, boundRevision + 1L, objectiveRevision, popRevision, listOf(column),
            rows, rowRevision, previous = this).also { it.inheritProjection(this) }
            .takeIf { it.conflict == null }
    }

    internal fun probeGuard(bounds: List<LpGuardSide>, meter: LpProjectionMeter): LpExactState? {
        if (bounds.isEmpty() || boundRevision == Long.MAX_VALUE ||
            assertionWitnessCeiling > Long.MAX_VALUE - bounds.size || bounds.any {
                it.column !in 0 until model.numVars || (it.column >= model.n && !rows.row(it.column - model.n).active)
            }
        ) return null
        meter.reserve((activeAssertions.size.toLong() + 4L) * bounds.size, 0L, matrix = false)
        var bits = Long.SIZE_BITS
        fun include(number: ExactLpNumber?) {
            if (number != null) {
                bits = maxOf(bits, number.value.num.magnitudeBitLength(), number.value.den.magnitudeBitLength())
            }
        }
        for (bound in bounds) {
            include(bound.side.number)
            val base = baseModel.column(bound.column).bounds
            include(base.lower?.number)
            include(base.upper?.number)
            for (assertion in activeAssertions) if (assertion.column == bound.column) include(assertion.side.number)
        }
        val words = (bits.toLong() + Long.SIZE_BITS - 1L) / Long.SIZE_BITS
        val entries = model.numVars.toLong() + activeAssertions.size + scopeMarks.size + bounds.size
        val comparisons = 8L * (activeAssertions.size.toLong() + bounds.size + 4L)
        val square = words * words
        val construction = 8L * entries - 2L * model.numVars + 64L
        if (square > (Long.MAX_VALUE - construction) / comparisons) throw LpProjectionStop()
        meter.reserve(construction + comparisons * square, 128L * entries + 1024L + 64L * words, matrix = false)
        val childAssertions = activeAssertions + bounds.mapIndexed { index, bound ->
            LpBoundAssertion(bound.column, bound.upper, bound.side, assertionWitnessCeiling + index + 1L, depth)
        }
        return LpExactState(baseModel, childAssertions, scopeMarks, matrixRevision, boundRevision + 1L,
            objectiveRevision, popRevision, bounds.map { it.column }, rows, rowRevision, previous = this)
            .also { it.inheritProjection(this) }
    }

    init {
        require(listOf(matrixRevision, boundRevision, objectiveRevision, popRevision, rowRevision).all { it >= 0L })
        require(rows.size == baseModel.m)
        var previousMark = 0
        for (mark in scopeMarks) {
            require(mark in previousMark..activeAssertions.size)
            previousMark = mark
        }
        require(changed.all { it in 0 until baseModel.numVars } && changed.distinct().size == changed.size)
        val source = previous?.takeIf { it.baseModel.sharesRegion(baseModel) && it.rows === rows }
        boundPredecessor = source?.scalarIdentity
        val firstConflict: Int
        if (source == null) {
            changedBounds = emptySet()
            trailStorageUnits = activeAssertions.sumOf { it.storageUnits() } + scopeMarks.size
            validateRows()
            assertionWitnessCeiling = validateAssertions(0, -1L)
            lower = arrayOfNulls(baseModel.numVars)
            upper = arrayOfNulls(baseModel.numVars)
            for (j in 0 until baseModel.numVars) seedDeclared(j, previous)
            for (assertion in activeAssertions) tighten(assertion)
            model = fullModel()
            inconsistent = BooleanArray(model.numVars) { !model.column(it).bounds.consistent }
            firstConflict = inconsistent.indexOfFirst { it }
        } else {
            if (source.baseModel.objective !== baseModel.objective) validateRowCosts()
            val shared = sharedPrefix(source.activeAssertions)
            var storage = source.trailStorageUnits - source.scopeMarks.size + scopeMarks.size
            for (index in shared until source.activeAssertions.size) {
                storage -= source.activeAssertions[index].storageUnits()
            }
            for (index in shared until activeAssertions.size) storage += activeAssertions[index].storageUnits()
            trailStorageUnits = storage
            assertionWitnessCeiling = validateAssertions(shared, source.assertionWitnessCeiling)
            val touched = HashSet<Int>()
            for (index in shared until source.activeAssertions.size) touched.add(source.activeAssertions[index].column)
            for (index in shared until activeAssertions.size) touched.add(activeAssertions[index].column)
            changedBounds = touched
            val appended = if (source.baseModel === baseModel && shared == source.activeAssertions.size &&
                activeAssertions.size == shared + 1
            ) activeAssertions.last() else null
            if (appended != null) {
                lower = if (appended.upper) source.lower else source.lower.copyOf()
                upper = if (appended.upper) source.upper.copyOf() else source.upper
                tighten(appended)
            } else {
                lower = if (touched.isEmpty()) source.lower else source.lower.copyOf()
                upper = if (touched.isEmpty()) source.upper else source.upper.copyOf()
                for (j in touched) seedDeclared(j, source)
                if (touched.isNotEmpty()) {
                    for (assertion in activeAssertions) if (assertion.column in touched) tighten(assertion)
                }
            }
            val region = if (touched.isEmpty()) {
                source.model
            } else {
                val columns = MutableList(baseModel.numVars) { source.model.column(it) }
                for (j in touched) columns[j] = column(j)
                source.model.withBoundColumns(columns)
            }
            model = if (region.objective === baseModel.objective) region else region.withObjective(baseModel.objective)
            if (appended != null) {
                val column = appended.column
                val invalid = !model.column(column).bounds.consistent
                inconsistent = if (source.inconsistent[column] == invalid) source.inconsistent
                else source.inconsistent.copyOf().also { it[column] = invalid }
                val previousConflict = source.conflict?.column ?: -1
                // Tightening one side cannot repair an existing conflict elsewhere.
                firstConflict = if (!invalid) previousConflict else if (previousConflict < 0) column
                else minOf(column, previousConflict)
            } else {
                inconsistent = if (touched.isEmpty()) source.inconsistent else source.inconsistent.copyOf()
                for (j in touched) inconsistent[j] = !model.column(j).bounds.consistent
                firstConflict = inconsistent.indexOfFirst { it }
            }
            deriveVectors(source, touched.toIntArray())
        }
        conflict = firstConflict.takeIf { it >= 0 }?.let {
            LpBoundConflict(it, requireNotNull(lower[it]), requireNotNull(upper[it]))
        }
    }

    private fun validateRows() {
        require(rows.fitsDepth(depth))
        validateRowCosts()
    }

    private fun validateRowCosts() {
        if (rows.activeCount == rows.size) return
        require(
            (0 until rows.size).all { rows.row(it).active || baseModel.objective.cost(baseModel.n + it).value.isZero },
        )
    }

    // Checks the assertions from [from] on; the ones before it were checked when the state that shares them was built.
    private fun validateAssertions(from: Int, prefixWitnessCeiling: Long): Long {
        val witnesses = LongHashSet()
        var ceiling = prefixWitnessCeiling
        var overlapsPrefix = false
        for (index in from until activeAssertions.size) {
            val assertion = activeAssertions[index]
            require(assertion.column in 0 until baseModel.numVars && assertion.witness >= 0L)
            require(assertion.column < baseModel.n || rows.row(assertion.column - baseModel.n).active)
            require(
                assertion.column < baseModel.n ||
                    assertion.depth >= (rows.row(assertion.column - baseModel.n).depth ?: 0),
            )
            val assertionDepth = assertion.depth
            // Equal markers represent empty nested scopes, all of which count at the assertion index.
            require(
                assertionDepth in 0..scopeMarks.size &&
                    (assertionDepth == 0 || scopeMarks[assertionDepth - 1] <= index) &&
                    (assertionDepth == scopeMarks.size || index < scopeMarks[assertionDepth]),
            )
            require(witnesses.add(assertion.witness))
            ceiling = maxOf(ceiling, assertion.witness)
            overlapsPrefix = overlapsPrefix || assertion.witness <= prefixWitnessCeiling
        }
        if (overlapsPrefix) {
            for (index in 0 until from) require(activeAssertions[index].witness !in witnesses)
        }
        return ceiling
    }

    private fun sharedPrefix(before: List<LpBoundAssertion>): Int {
        if (activeAssertions === before) return activeAssertions.size
        val limit = minOf(before.size, activeAssertions.size)
        var k = 0
        while (k < limit && before[k] === activeAssertions[k]) k++
        return k
    }

    private fun seedDeclared(j: Int, previous: LpExactState?) {
        lower[j] = null
        upper[j] = null
        if (j >= baseModel.n && !rows.row(j - baseModel.n).active) return
        val declared = baseModel.column(j).bounds
        val bounds = if (j >= baseModel.n && baseModel.row(j - baseModel.n).strict &&
            declared.lower?.number?.value?.isZero == true
        ) {
            declared.copy(lower = declared.lower.copy(strict = true))
        } else {
            declared
        }
        lower[j] = bounds.lower?.let { side ->
            previous?.lower?.getOrNull(j)?.takeIf { it.witness == -2L * j - 1L && it.side == side }
                ?: LpBoundAssertion(j, false, side, -2L * j - 1L, 0)
        }
        upper[j] = bounds.upper?.let { side ->
            previous?.upper?.getOrNull(j)?.takeIf { it.witness == -2L * j - 2L && it.side == side }
                ?: LpBoundAssertion(j, true, side, -2L * j - 2L, 0)
        }
    }

    private fun tighten(assertion: LpBoundAssertion) {
        val sides = if (assertion.upper) upper else lower
        val previous = sides[assertion.column]
        if (previous == null || assertion.side.strongerThan(previous.side, assertion.upper)) {
            sides[assertion.column] = assertion
        }
    }

    private fun column(j: Int): ExactLpColumn {
        val original = baseModel.column(j)
        val lowerSide = lower[j]?.side
        val upperSide = upper[j]?.side
        val integral = original.integral && (j < baseModel.n || rows.row(j - baseModel.n).active)
        return if (lowerSide == original.bounds.lower && upperSide == original.bounds.upper &&
            integral == original.integral
        ) {
            original
        } else {
            original.copy(bounds = ExactLpBounds(lowerSide, upperSide), integral = integral)
        }
    }

    private fun fullModel(): ExactLpModel {
        var columns: MutableList<ExactLpColumn>? = null
        for (j in 0 until baseModel.numVars) {
            val next = column(j)
            if (next === baseModel.column(j)) continue
            if (columns == null) columns = MutableList(baseModel.numVars) { baseModel.column(it) }
            columns[j] = next
        }
        val bounded = columns?.let { baseModel.withBoundColumns(it) } ?: baseModel
        if (rows.activeCount == rows.size) return bounded
        var metadata: MutableList<ExactLpRow>? = null
        for (i in 0 until baseModel.m) {
            val row = baseModel.row(i)
            if (rows.row(i).active || !row.strict) continue
            if (metadata == null) metadata = MutableList(baseModel.m) { baseModel.row(it) }
            metadata[i] = row.copy(strict = false)
        }
        return metadata?.let { bounded.copy(rows = it) } ?: bounded
    }

    private fun boundsProject(j: Int): Boolean {
        val bounds = model.column(j).bounds
        return (bounds.lower == null || !bounds.lower.number.project().isNaN()) &&
            (bounds.upper == null || !bounds.upper.number.project().isNaN())
    }

    private fun objectiveProjects(): Boolean = !model.objective.constant.project().isNaN() &&
        !model.objective.scale.project(nonzeroRequired = true).isNaN() &&
        !model.objective.externalConstant.project().isNaN()

    fun activeSide(column: Int, upper: Boolean): LpBoundAssertion? = if (upper) this.upper[column] else lower[column]

    fun sameMatrix(other: LpExactState): Boolean = matrixRevision == other.matrixRevision &&
        baseModel.sameMatrix(other.baseModel) && rows.sameIdentities(other.rows)

    fun fullAuthorityEquals(other: LpExactState): Boolean = baseModel.sameAuthority(other.baseModel) &&
        model.sameAuthority(other.model) && activeAssertions == other.activeAssertions &&
        scopeMarks == other.scopeMarks &&
        matrixRevision == other.matrixRevision && boundRevision == other.boundRevision &&
        objectiveRevision == other.objectiveRevision && popRevision == other.popRevision &&
        rowRevision == other.rowRevision && rows.sameAuthority(other.rows)

    internal fun checkChangedBounds(previous: LpExactState, check: (Int) -> Boolean): Boolean? {
        if (boundPredecessor !== previous.scalarIdentity) return null
        return changedBounds.all(check)
    }

    internal fun inheritProjection(previous: LpExactState) {
        projection = previous.projection
        projectionAttempted = previous.projectionAttempted
    }

    internal fun inheritScalars(previous: LpExactState) {
        if (vectors != null || inheritedVectors != null || model.n != previous.model.n || model.m != previous.model.m) {
            return
        }
        for (i in 0 until model.m) {
            if (model.rhs(i) != previous.model.rhs(i) || model.row(i) != previous.model.row(i)) return
        }
        for (j in 0 until model.numVars) {
            val column = model.column(j)
            val old = previous.model.column(j)
            if (column.origin != old.origin || column.tag != old.tag || column.integral != old.integral) return
        }
        deriveVectors(previous, (0 until model.numVars).filter {
            model.column(it).bounds != previous.model.column(it).bounds
        }.toIntArray())
    }

    private fun deriveVectors(previous: LpExactState, columns: IntArray) {
        scalarPredecessor = previous.scalarIdentity
        projectionColumns = columns
        projectionObjective = previous.model.objective !== model.objective
        projectionCosts = if (projectionObjective) {
            (0 until model.numVars).filter {
                previous.model.objective.cost(it) != model.objective.cost(it)
            }.toIntArray()
        } else {
            intArrayOf()
        }
        if (columns.isEmpty() && !projectionObjective) {
            vectors = previous.vectors
        } else {
            inheritedVectors = previous.vectors
        }
        if (previous.scalarsProjectable == true) {
            scalarsProjectable = columns.all { boundsProject(it) } &&
                projectionCosts.all { !model.objective.cost(it).project(nonzeroRequired = true).isNaN() } &&
                (!projectionObjective || objectiveProjects())
        }
    }

    val matrixProjectionStatus: LpMatrixProjectionStatus? get() = projection?.status
    val projectedMatrixNonzeros: Int? get() = projection?.nonzeros
    val matrixProjectionDeclined: Boolean get() = projectionAttempted && projection == null
    fun projectionLostNonzero(working: LpModel): Boolean? = vectors?.lostNonzero(working)

    fun projectedScalarChanges(previous: LpModel, working: LpModel): LpProjectedScalarChanges? {
        val before = previous.exactState ?: return null
        if (ownerView !== working || before.ownerView !== previous) return null
        if (before === this) return LpProjectedScalarChanges(intArrayOf(), intArrayOf())
        if (scalarPredecessor !== before.scalarIdentity || projection !== before.projection) return null
        return LpProjectedScalarChanges(projectionColumns, projectionCosts)
    }

    fun toWorkingModel(meter: LpProjectionMeter = LpProjectionMeter()): LpModel? = try {
        projectWorkingModel(meter, copyVectors = true)
    } catch (_: LpProjectionStop) {
        null
    }

    // Numerical owners only read projected inputs. Caller-owned views copy the vectors because their arrays
    // may be edited independently of source authority and of any retained owner.
    fun ownerWorkingModel(meter: LpProjectionMeter = LpProjectionMeter()): LpModel? = try {
        ownerView?.let {
            meter.reserve(1L, 0L, matrix = false)
            it
        } ?: projectWorkingModel(meter, copyVectors = false)?.also { ownerView = it }
    } catch (_: LpProjectionStop) {
        null
    }

    fun canProjectWorkingModel(cancellation: ExecutionControl = ExecutionControl.Never): Boolean = try {
        val meter = LpProjectionMeter(cancellation = cancellation)
        ensureMatrixProjection(meter) && run {
            meter.reserveVectors(model, materialize = false)
            scalarsProjectable ?: (projectScalars(meter) != null).also { scalarsProjectable = it }
        }
    } catch (_: LpProjectionStop) {
        false
    }

    private fun projectWorkingModel(meter: LpProjectionMeter, copyVectors: Boolean): LpModel? {
        if (!ensureMatrixProjection(meter)) return null
        val matrix = projection ?: return null
        val projected = projectVectors(meter) ?: return null
        val scalars = if (copyVectors) projected.ownedCopy(model, meter) else projected
        val layout = scalars.layout
        meter.reserve(1L, 512L, matrix = false)
        return LpModel(
            n = model.n,
            m = model.m,
            csc = matrix.csc,
            rhs = layout.rhs,
            cost = layout.cost,
            upper = layout.upper,
            hasUpper = scalars.hasUpper,
            loShift = layout.origins,
            objConstant = 0L,
            sense = model.objective.sense,
            tag = layout.tag,
            rowGlobal = layout.rowGlobal,
            rowStrict = layout.rowStrict,
            rowPremises = layout.rowPremises,
            probeClampedLo = layout.probeClampedLo,
            probeClampedHi = layout.probeClampedHi,
            colContinuous = layout.continuous,
            doubleView = LpDoubleView(
                matrix.colPtr, matrix.rowIdx, matrix.values, scalars.rhs, scalars.cost,
                scalars.upper, scalars.hasUpper, scalars.constant, scalars.origins,
            ),
            exactState = this,
        )
    }

    private fun projectVectors(meter: LpProjectionMeter): LpVectorProjection? {
        meter.poll()
        vectors?.let { return it }
        inheritedVectors?.let { previous ->
            val bounded = if (projectionColumns.isEmpty()) previous else {
                previous.withBounds(model, projectionColumns, meter) ?: return null
            }
            val next = if (projectionObjective) bounded.withObjective(model, projectionCosts, meter) ?: return null
            else bounded
            meter.poll()
            vectors = next
            scalarsProjectable = true
            inheritedVectors = null
            return next
        }
        meter.reserveVectors(model)
        val rhs = DoubleArray(model.m)
        val costs = DoubleArray(model.numVars)
        val uppers = DoubleArray(model.numVars)
        val hasUpper = BooleanArray(model.numVars)
        val origins = DoubleArray(model.n)
        val constant = projectScalars(meter, rhs, costs, uppers, hasUpper, origins) ?: return null
        val nonzero = LpProjectionNonzero(model)
        meter.poll()
        return LpVectorProjection(
            rhs,
            costs,
            uppers,
            hasUpper,
            constant,
            origins,
            LpProjectionLayout(model),
            nonzero,
        ).also {
            vectors = it
            scalarsProjectable = true
        }
    }

    private fun ensureMatrixProjection(meter: LpProjectionMeter): Boolean {
        meter.poll()
        if (!projectionAttempted) {
            val completed = LpMatrixProjection.create(model, meter)
            meter.poll()
            projection = completed
            projectionAttempted = true
        }
        return projection != null
    }

    private fun projectScalars(
        meter: LpProjectionMeter,
        rhs: DoubleArray? = null,
        costs: DoubleArray? = null,
        uppers: DoubleArray? = null,
        hasUpper: BooleanArray? = null,
        origins: DoubleArray? = null,
    ): Double? {
        for (i in 0 until model.m) {
            meter.poll()
            val value = model.rhs(i).project()
            if (value.isNaN()) return null
            if (rhs != null) rhs[i] = value
        }
        for (j in 0 until model.numVars) {
            meter.poll()
            val cost = model.objective.cost(j).project(nonzeroRequired = true)
            if (cost.isNaN()) return null
            if (costs != null) costs[j] = cost
            model.column(j).bounds.lower?.let { if (it.number.project().isNaN()) return null }
            model.column(j).bounds.upper?.let {
                val upper = it.number.project()
                if (upper.isNaN()) return null
                if (uppers != null) uppers[j] = upper
                if (hasUpper != null) hasUpper[j] = true
            }
            if (j < model.n) {
                val origin = model.column(j).origin.project()
                if (origin.isNaN()) return null
                if (origins != null) origins[j] = origin
            }
        }
        val constant = model.objective.constant.project()
        if (constant.isNaN() || model.objective.scale.project(nonzeroRequired = true).isNaN() ||
            model.objective.externalConstant.project().isNaN()
        ) {
            return null
        }
        meter.poll()
        return constant
    }
}

private fun LpBoundAssertion.storageUnits(): Long = 5L + (side.premises?.size ?: 0L)

internal fun ExactLpSide.strongerThan(other: ExactLpSide, upper: Boolean): Boolean =
    compareStrength(other, upper) > 0

internal fun ExactLpSide.compareStrength(other: ExactLpSide, upper: Boolean): Int {
    val comparison = if (upper) {
        other.number.value.compareTo(number.value)
    } else {
        number.value.compareTo(other.number.value)
    }
    return if (comparison == 0) strict.compareTo(other.strict) else comparison
}

// Successful scalar projections are finite; NaN keeps failure out of the boxed numeric path.
private fun ExactLpNumber.project(nonzeroRequired: Boolean = false): Double {
    val result = approximation
    return if (result.isFinite() && (!nonzeroRequired || result != 0.0 || value.isZero)) result else Double.NaN
}

private class LpProjectionLayout(model: ExactLpModel) {
    val rhs = LongArray(model.m)
    val cost = LongArray(model.numVars)
    val upper = LongArray(model.numVars)
    val origins = LongArray(model.n)
    val tag = IntArray(model.n) { model.column(it).tag }
    val rowGlobal = BooleanArray(model.m) { model.row(it).global }
    val rowStrict = BooleanArray(model.m) { model.row(it).strict }
    val rowPremises = arrayOfNulls<LpRowPremises>(model.m)
    val probeClampedLo = BooleanArray(model.n)
    val probeClampedHi = BooleanArray(model.n)
    val continuous = BooleanArray(model.n) { !model.column(it).integral }
}

private class LpProjectionNonzero(
    val rhs: IntArray,
    val costs: IntArray,
    val origins: IntArray,
    val bounds: IntArray,
) {
    constructor(model: ExactLpModel) : this(
        (0 until model.m).filter { !model.rhs(it).value.isZero }.toIntArray(),
        (0 until model.numVars).filter { !model.objective.cost(it).value.isZero }.toIntArray(),
        (0 until model.n).filter { !model.column(it).origin.value.isZero }.toIntArray(),
        IntArray(model.numVars) { boundMask(model.column(it).bounds) },
    )

    fun withBounds(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpProjectionNonzero {
        var next = bounds
        for (column in columns) {
            meter.poll()
            val mask = boundMask(model.column(column).bounds)
            if (mask == bounds[column]) continue
            if (next === bounds) {
                meter.reserve(bounds.size.toLong(), bounds.size * 4L, matrix = false)
                next = bounds.copyOf()
            }
            next[column] = mask
        }
        return LpProjectionNonzero(rhs, costs, origins, next)
    }

    fun withCosts(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpProjectionNonzero {
        var size = costs.size
        var changed = false
        for (column in columns) {
            meter.poll()
            val present = costs.binarySearchInt(column) >= 0
            val required = !model.objective.cost(column).value.isZero
            if (present != required) {
                changed = true
                size += if (required) 1 else -1
            }
        }
        if (!changed) return this
        meter.reserve(costs.size.toLong() + columns.size, size * 4L, matrix = false)
        val next = IntArray(size)
        var old = 0
        var change = 0
        var position = 0
        while (old < costs.size || change < columns.size) {
            meter.poll()
            if (change < columns.size && (old == costs.size || columns[change] <= costs[old])) {
                val column = columns[change++]
                if (old < costs.size && costs[old] == column) old++
                if (!model.objective.cost(column).value.isZero) next[position++] = column
            } else {
                next[position++] = costs[old++]
            }
        }
        return LpProjectionNonzero(rhs, next, origins, bounds)
    }

    private companion object {
        fun boundMask(bounds: ExactLpBounds): Int = (if (bounds.lower?.number?.value?.isZero == false) 1 else 0) or
            (if (bounds.upper?.number?.value?.isZero == false) 2 else 0)
    }
}

// Snapshots share immutable projected vectors, copying only arrays with changed values. No projection retains
// its predecessor's exact state, so the numerical cache cannot keep the search trail alive.
private class LpVectorProjection(
    val rhs: DoubleArray,
    val cost: DoubleArray,
    val upper: DoubleArray,
    val hasUpper: BooleanArray,
    val constant: Double,
    val origins: DoubleArray,
    val layout: LpProjectionLayout,
    private val nonzero: LpProjectionNonzero,
) {
    fun lostNonzero(model: LpModel): Boolean {
        for (i in nonzero.rhs) if (model.rhsD(i) == 0.0) return true
        for (j in nonzero.costs) if (model.costD(j) == 0.0) return true
        for (j in nonzero.origins) if (model.loShiftD(j) == 0.0) return true
        for (j in nonzero.bounds.indices) {
            val mask = nonzero.bounds[j]
            if (mask and 1 != 0 && model.lowerD(j) == 0.0) return true
            if (mask and 2 != 0 && model.upperD(j) == 0.0) return true
        }
        return false
    }

    fun ownedCopy(model: ExactLpModel, meter: LpProjectionMeter): LpVectorProjection {
        meter.reserveVectors(model)
        return LpVectorProjection(
            rhs.copyOf(),
            cost.copyOf(),
            upper.copyOf(),
            hasUpper.copyOf(),
            constant,
            origins.copyOf(),
            LpProjectionLayout(model),
            nonzero,
        )
    }

    fun withBounds(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpVectorProjection? {
        meter.reserve(columns.size * 4L + 1L, 0L, matrix = false)
        var nextUpper = upper
        var nextHasUpper = hasUpper
        for (column in columns) {
            meter.poll()
            val bounds = model.column(column).bounds
            bounds.lower?.let { if (it.number.project().isNaN()) return null }
            val bound = bounds.upper
            val value = if (bound == null) 0.0 else bound.number.project()
            if (value.isNaN()) return null
            if (upper[column].toRawBits() != value.toRawBits()) {
                if (nextUpper === upper) {
                    meter.reserve(upper.size.toLong(), upper.size * 8L, matrix = false)
                    nextUpper = upper.copyOf()
                }
                nextUpper[column] = value
            }
            if (hasUpper[column] != (bounds.upper != null)) {
                if (nextHasUpper === hasUpper) {
                    meter.reserve(hasUpper.size.toLong(), hasUpper.size.toLong(), matrix = false)
                    nextHasUpper = hasUpper.copyOf()
                }
                nextHasUpper[column] = bounds.upper != null
            }
        }
        meter.poll()
        return LpVectorProjection(
            rhs,
            cost,
            nextUpper,
            nextHasUpper,
            constant,
            origins,
            layout,
            nonzero.withBounds(model, columns, meter),
        )
    }

    fun withObjective(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpVectorProjection? {
        meter.reserve(columns.size * 2L + 4L, 0L, matrix = false)
        var nextCost = cost
        for (column in columns) {
            meter.poll()
            val value = model.objective.cost(column).project(nonzeroRequired = true)
            if (value.isNaN()) return null
            if (cost[column].toRawBits() != value.toRawBits()) {
                if (nextCost === cost) {
                    meter.reserve(cost.size.toLong(), cost.size * 8L, matrix = false)
                    nextCost = cost.copyOf()
                }
                nextCost[column] = value
            }
        }
        val nextConstant = model.objective.constant.project()
        if (nextConstant.isNaN() || model.objective.scale.project(nonzeroRequired = true).isNaN() ||
            model.objective.externalConstant.project().isNaN()
        ) {
            return null
        }
        meter.poll()
        return LpVectorProjection(rhs, nextCost, upper, hasUpper, nextConstant, origins, layout,
            nonzero.withCosts(model, columns, meter))
    }
}

private class LpMatrixProjection(
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val values: DoubleArray,
    val nonzeros: Int,
    val status: LpMatrixProjectionStatus,
) {
    val csc = Csc(colPtr, rowIdx, LongArray(values.size))

    companion object {
        fun create(model: ExactLpModel, meter: LpProjectionMeter): LpMatrixProjection? {
            meter.reserve(model.n.toLong() + model.m + 1L, 0L, matrix = true)
            val size = model.keySize
            if (size < 0L || size > (Long.MAX_VALUE - 64L) / 32L) return null
            meter.reserve(size, size * 32L + 64L, matrix = true)
            var underflows = 0
            var overflows = 0
            var zeros = 0
            val pointers = IntArray(model.n + 1)
            for (j in 0 until model.n) {
                meter.poll()
                val count = pointers[j].toLong() + model.columnEntries(j).size
                if (count > Int.MAX_VALUE) return null
                pointers[j + 1] = count.toInt()
            }
            val indices = IntArray(pointers.last())
            val values = DoubleArray(indices.size)
            for (j in 0 until model.n) {
                for ((k, entry) in model.columnEntries(j).withIndex()) {
                    indices[pointers[j] + k] = entry.row
                    meter.poll()
                    val approximation = entry.number.approximation
                    if (approximation.isNaN()) return null
                    values[pointers[j] + k] = when {
                        !approximation.isFinite() -> {
                            overflows++
                            if (entry.number.value.signum() < 0) -Double.MAX_VALUE else Double.MAX_VALUE
                        }

                        approximation == 0.0 && entry.number.value.isZero -> {
                            zeros++
                            approximation
                        }

                        approximation == 0.0 -> {
                            underflows++
                            if (entry.number.value.signum() < 0) -0.0 else 0.0
                        }

                        else -> approximation
                    }
                }
            }
            meter.poll()
            return LpMatrixProjection(
                pointers, indices, values, values.size - zeros, LpMatrixProjectionStatus(underflows, overflows),
            )
        }
    }
}
