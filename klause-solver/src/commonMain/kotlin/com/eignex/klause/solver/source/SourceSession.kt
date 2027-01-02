package com.eignex.klause.solver.source

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.pipeline.execute

/**
 * Incremental assumption stack over a [SourceSetupRequest] executed through [SourceSetup].
 *
 * Every format admitted by [SourceSetup] shares this extension over the same preparation and
 * portfolio pipeline without duplicating solver cores.
 */
class SourceSession internal constructor(
    /** The unchanged base setup request captured when the session opened. */
    val request: SourceSetupRequest,
) : AutoCloseable {
    private val stack = ArrayDeque<Assumptions>()
    private var cachedMerged: Assumptions? = null
    private var cached: Triple<Assumptions, PreparedSourceInvocation, Assumptions>? = null
    private var closed = false

    /** Prepared invocation of the unconditioned base source. */
    val base: PreparedSourceInvocation = SourceSetup.prepare(request)

    /** Current depth of the assumption stack. */
    val depth: Int get() = stack.size

    /** Merged assumptions currently pushed on the stack. */
    val assumptions: Assumptions
        get() = cachedMerged ?: Assumptions.mergeAll(stack).also { cachedMerged = it }

    /** Push [assumptions] onto the stack; later pins override earlier scopes. */
    fun push(assumptions: Assumptions = Assumptions.None) {
        check(!closed) { "source session is closed" }
        stack.addLast(assumptions)
        if (!assumptions.isEmpty || !assumptions.deductions.isEmpty) cachedMerged = null
    }

    /** Pop the most recently pushed assumption frame. */
    fun pop() {
        check(!closed) { "source session is closed" }
        require(stack.isNotEmpty()) { "SourceSession.pop on an empty assumption stack" }
        val removed = stack.removeLast()
        if (!removed.isEmpty || !removed.deductions.isEmpty) cachedMerged = null
    }

    /**
     * Solve once through [SourceSetup.execute] under the active stack merged with [assumptions].
     * [buildRequest] receives the prepared invocation for the effective scope.
     */
    fun solve(
        assumptions: Assumptions = Assumptions.None,
        callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
        buildRequest: (PreparedSourceInvocation) -> SourceExecutionRequest = {
            SourceExecutionRequest(it, ExecutionOptions())
        },
    ): SourceExecutionResult {
        check(!closed) { "source session is closed" }
        val effective = this.assumptions.mergedWith(assumptions)
        val (invocation, residual) = preparedFor(effective)
        val executionRequest = buildRequest(invocation)
        require(executionRequest.invocation === invocation) {
            "execution request must use the session's prepared invocation"
        }
        val numbered = if (base.request.source.factorProblem?.sourceLayout != null) effective else Assumptions.None
        return SourceSetup.execute(executionRequest.withAssumptions(residual, numbered), callbacks)
    }

    /** Release retained session state; idempotent. */
    override fun close() {
        closed = true
        stack.clear()
        cachedMerged = null
        cached = null
    }

    private fun preparedFor(effective: Assumptions): Pair<PreparedSourceInvocation, Assumptions> {
        if (effective.isEmpty && effective.deductions.isEmpty) return base to Assumptions.None
        if (base.route is SourceProblemRoute.Refuted || base.route is SourceProblemRoute.Declined) {
            return base to Assumptions.None
        }
        cached?.takeIf { it.first == effective }?.let { return it.second to it.third }
        val conditioned = base.request.withAssumptions(effective) ?: return PreparedSourceInvocation(
            base.request, SourceProblemRoute.Refuted, base.cancellation,
            deferredMetadata = base.deferredMetadata, exactObjectiveValue = base.exactObjectiveValue,
        ) to Assumptions.None
        val prepared = if (conditioned === base.request) base else {
            val fresh = SourceSetup.prepare(conditioned)
            if (base.deferredMetadata == null && base.exactObjectiveValue == null) fresh else {
                PreparedSourceInvocation(
                    fresh.request, fresh.route, fresh.cancellation, fresh.linearSource,
                    fresh.workingDefinitionReferences, base.deferredMetadata, base.exactObjectiveValue,
                    fresh.factorQuadratic,
                )
            }
        }
        val residual = if (conditioned === base.request) effective else Assumptions.None
        cached = Triple(effective, prepared, residual)
        return prepared to residual
    }
}

private fun SourceSetupRequest.withAssumptions(assumptions: Assumptions): SourceSetupRequest? {
    val factorProblem = source.factorProblem
    if (factorProblem != null) {
        val conditioned = factorProblem.withAssumptions(assumptions) ?: return null
        return withSource(source.withFactorProblem(conditioned, keepSolveArms = false))
    }
    if (source.formula is AttachedSourceFormula.Linear) return withLinearAssumptions(assumptions)
    return this
}

internal fun LinearSourceView.withLinearAssumptions(assumptions: Assumptions): LinearSourceView? {
    if (assumptions.isEmpty && assumptions.deductions.isEmpty) return this
    val d = assumptions.deductions
    require(d.intSetKeys.isEmpty()) { "linear sources do not support integer set deductions" }
    val boolPins = LinkedHashMap<Int, Boolean>()
    val intPins = LinkedHashMap<Int, Long>()
    var translated = Assumptions.None
    fun pinBoolRef(ref: Int, value: Boolean): Boolean {
        val lit = Term.lit(ref)
        val pinned = if (Lit.isPositive(lit)) value else !value
        val previous = boolPins.put(Lit.variable(lit), pinned)
        return previous == null || previous == pinned
    }
    fun pinInt(id: Int, value: Long): Boolean {
        val previous = intPins.put(id, value)
        return previous == null || previous == value
    }
    fun discreteRef(col: Int): Int {
        require(col in columns.indices) { "linear column assumption $col out of bounds for ${columns.size} columns" }
        val ref = columns[col]
        require(!Term.isReal(ref)) { "column $col is continuous and cannot take a discrete assumption" }
        return ref
    }
    assumptions.forEachBool { col, value ->
        val ref = discreteRef(col)
        if (Term.isBool(ref)) {
            if (!pinBoolRef(ref, value)) return null
        } else {
            val id = Term.intVar(ref)
            val bounds = model.intBounds
            require(
                col in source.binaryColumns ||
                    (bounds.hasLower(id) && bounds.hasUpper(id) && bounds.lower(id) == 0L && bounds.upper(id) == 1L),
            ) { "Boolean assumption $col requires a binary linear column" }
            if (!pinInt(id, if (value) 1L else 0L)) return null
        }
    }
    assumptions.forEachInt { col, value ->
        val ref = discreteRef(col)
        if (Term.isBool(ref)) {
            if (value != 0L && value != 1L) return null
            if (!pinBoolRef(ref, value == 1L)) return null
        } else {
            if (!pinInt(Term.intVar(ref), value)) return null
        }
    }
    for (i in d.intMinKeys.indices) {
        val ref = discreteRef(d.intMinKeys[i])
        val lo = d.intMinValues[i]
        if (Term.isBool(ref)) {
            if (lo > 1L || (lo == 1L && !pinBoolRef(ref, true))) return null
        } else {
            translated = translated.withTightenedMin(Term.intVar(ref), lo)
        }
    }
    for (i in d.intMaxKeys.indices) {
        val ref = discreteRef(d.intMaxKeys[i])
        val hi = d.intMaxValues[i]
        if (Term.isBool(ref)) {
            if (hi < 0L || (hi == 0L && !pinBoolRef(ref, false))) return null
        } else {
            translated = translated.withTightenedMax(Term.intVar(ref), hi)
        }
    }
    for (i in d.intHoleVarIds.indices) {
        val ref = discreteRef(d.intHoleVarIds[i])
        val hole = d.intHoleValues[i]
        if (Term.isBool(ref)) {
            if (hole == 0L && !pinBoolRef(ref, true)) return null
            if (hole == 1L && !pinBoolRef(ref, false)) return null
        } else {
            translated = translated.withIntHole(Term.intVar(ref), hole)
        }
    }
    for ((id, value) in boolPins) translated = translated.withBool(id, value)
    for ((id, value) in intPins) translated = translated.withInt(id, value)
    val conditioned = model.withAssumptions(translated) ?: return null
    return LinearSourceView(
        source, conditioned, objective, columns, sourceIntegerCoordinates, sourceRealCoordinates,
        exact, constraintsExact, objectiveScale, constraintFactorCount, exponentialCoordinates,
        circularCoordinates, atan2Coordinates, elementaryCoordinates, sourceRowByFactor,
        sourceRowScaleByFactor, fixedConstantAuxIndex, fixedConstantAuxValue,
    )
}

private fun Problem.withAssumptions(assumptions: Assumptions): Problem? {
    val d = assumptions.deductions
    require(d.intSetKeys.isEmpty()) { "source session does not support integer set deductions" }
    val scoped = sourceLayout?.let { layout ->
        assumptions.forEachBool { id, _ ->
            require(id in 0 until layout.declared) {
                "Boolean assumption $id out of bounds for ${layout.declared} variables"
            }
        }
        NumberedBooleanScope(layout, assumptions).compact
    } ?: assumptions
    val extra = ArrayList<Factor>()
    scoped.forEachBool { id, value ->
        require(id in 0 until numBoolVars) { "Boolean assumption $id out of bounds for $numBoolVars variables" }
        extra.add(Clause(intArrayOf(Lit.make(id, value))))
    }
    val tight = intBounds.tightening()
    fun requireInt(id: Int) =
        require(id in 0 until numIntVars) { "integer assumption $id out of bounds for $numIntVars variables" }
    scoped.forEachInt { id, value ->
        requireInt(id)
        tight.atLeast(id, value)
        tight.atMost(id, value)
    }
    for (i in d.intMinKeys.indices) {
        requireInt(d.intMinKeys[i])
        tight.atLeast(d.intMinKeys[i], d.intMinValues[i])
    }
    for (i in d.intMaxKeys.indices) {
        requireInt(d.intMaxKeys[i])
        tight.atMost(d.intMaxKeys[i], d.intMaxValues[i])
    }
    for (i in d.intHoleVarIds.indices) {
        requireInt(d.intHoleVarIds[i])
        extra.add(Linear(longArrayOf(1L), intArrayOf(d.intHoleVarIds[i]), LinearOp.NE, d.intHoleValues[i]))
    }
    val rebounded = tight.build()?.let { bounds ->
        for (v in 0 until numIntVars) {
            if (bounds.hasLower(v) && bounds.hasUpper(v) && bounds.lower(v) > bounds.upper(v)) return null
        }
        declaredIntDomains.rebounded(bounds) ?: return null
    } ?: declaredIntDomains
    val allFactors = if (extra.isEmpty()) factors else Array(factors.size + extra.size) { i ->
        if (i < factors.size) factors[i] else extra[i - factors.size]
    }
    val mask = impliedFactorMask?.let { old -> BooleanArray(allFactors.size) { i -> i < old.size && old[i] } }
    return Problem(
        numBoolVars, numIntVars, rebounded, allFactors, mask, hasSymmetryBreaking,
        numRealVars, realLower, realUpper, settings, semantics, sourceLayout = sourceLayout,
    )
}
