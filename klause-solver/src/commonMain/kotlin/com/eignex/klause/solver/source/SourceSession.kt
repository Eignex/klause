package com.eignex.klause.solver.source

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.semantic
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.util.numbers.BigFraction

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
    val linear = source.formula as? AttachedSourceFormula.Linear ?: return this
    val conditionedProblem = linear.problem.withAssumptions(assumptions) ?: return null
    val conditionedQuad = linear.quadratic?.let { quad ->
        val affine = quad.affine.withAssumptions(assumptions) ?: return null
        val working = if (quad.working === quad.linearized) conditionedProblem else {
            quad.working.withAssumptions(assumptions) ?: return null
        }
        QuadraticSourceProblem(
            affine, conditionedProblem, quad.definitions, working, quad.functions, quad.hardRows, quad.functionResults,
        )
    }
    return withSource(source.withFormula(AttachedSourceFormula.Linear(conditionedProblem, conditionedQuad)))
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
    assumptions.forEachInt { id, value ->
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

private fun LinearSourceProblem.withAssumptions(assumptions: Assumptions): LinearSourceProblem? {
    val d = assumptions.deductions
    require(d.intHoleVarIds.isEmpty() && d.intSetKeys.isEmpty()) { "linear sources require bound assumptions" }
    val tolerance = semantics.effective.feasibilityTolerance?.takeUnless { it.isExact }
    val absolute = tolerance?.absolute?.fraction() ?: BigFraction.ZERO
    val relative = tolerance?.relative?.fraction() ?: BigFraction.ZERO
    val vars = variableValues.toMutableList()
    fun acceptedRange(col: Int): Pair<BigFraction?, BigFraction?> {
        val v = vars[col]
        fun widened(side: SemanticRational?, upper: Boolean): BigFraction? = side?.fraction()?.let {
            if (tolerance == null) return@let it
            val slack = maxOf(absolute, relative * it.abs())
            val relaxed = if (upper) it + slack else it - slack
            if (!v.integer) relaxed else if (upper) relaxed.floor() else relaxed.ceil()
        }
        var lo = widened(v.lower, upper = false)
        var hi = widened(v.upper, upper = true)
        if (col in binaryColumns) {
            lo = maxOf(lo ?: BigFraction.ZERO, BigFraction.ZERO)
            hi = minOf(hi ?: BigFraction.ONE, BigFraction.ONE)
        }
        return lo to hi
    }
    fun tighten(col: Int, lo: SemanticRational?, hi: SemanticRational?): Boolean {
        require(col in vars.indices) { "linear column assumption $col out of bounds for ${vars.size} columns" }
        val v = vars[col]
        require(v.integer) { "column $col is continuous and cannot take a discrete assumption" }
        val (accLo, accHi) = acceptedRange(col)
        val loFrac = lo?.fraction()
        val hiFrac = hi?.fraction()
        if (loFrac != null && accHi != null && loFrac > accHi) return false
        if (hiFrac != null && accLo != null && hiFrac < accLo) return false
        if (loFrac != null && hiFrac != null && loFrac > hiFrac) return false
        val curLo = v.lower
        val curHi = v.upper
        var nextLo = if (lo != null && (curLo == null || lo > curLo)) lo else curLo
        var nextHi = if (hi != null && (curHi == null || hi < curHi)) hi else curHi
        if (nextLo != null && nextHi != null && nextLo > nextHi) {
            // Preserve a tolerance-admitted integer bound whose unrelaxed declaration sits slightly inside the pin.
            if (lo != null && accHi != null && lo.fraction() <= accHi) {
                nextHi = hi?.let { minOf(it, accHi.semantic()) } ?: accHi.semantic()
            }
            if (hi != null && accLo != null && hi.fraction() >= accLo) {
                nextLo = lo?.let { maxOf(it, accLo.semantic()) } ?: accLo.semantic()
            }
            if (nextLo > nextHi) return false
        }
        vars[col] = v.copy(lower = nextLo, upper = nextHi)
        return true
    }
    assumptions.forEachBool { col, value ->
        require(col in vars.indices) { "Boolean assumption $col out of bounds for ${vars.size} columns" }
        val v = vars[col]
        val (accLo, accHi) = acceptedRange(col)
        require(
            col in binaryColumns || (v.integer && accLo == BigFraction.ZERO && accHi == BigFraction.ONE),
        ) { "Boolean assumption $col requires a binary linear column" }
        val rat = SemanticRational.ofLong(if (value) 1L else 0L)
        if (!tighten(col, rat, rat)) return null
    }
    assumptions.forEachInt { col, value ->
        val rat = SemanticRational.ofLong(value)
        if (!tighten(col, rat, rat)) return null
    }
    for (i in d.intMinKeys.indices) {
        if (!tighten(d.intMinKeys[i], SemanticRational.ofLong(d.intMinValues[i]), null)) return null
    }
    for (i in d.intMaxKeys.indices) {
        if (!tighten(d.intMaxKeys[i], null, SemanticRational.ofLong(d.intMaxValues[i]))) return null
    }
    return LinearSourceProblem(vars, rowValues, objective, semantics, binaryColumns, extensions)
}
