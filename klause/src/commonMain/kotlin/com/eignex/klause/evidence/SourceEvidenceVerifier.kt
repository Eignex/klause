package com.eignex.klause.evidence

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.runtime.identityHash

/** An original-source inequality, optionally guarded by Boolean and exact integer source pins. */
class SourcePremise(
    /** Original-source affine inequality. */
    val inequality: SourceInequality,
    guards: Map<Int, Boolean>,
    integerPins: Map<SourceCoordinate, BigFraction>,
) {
    /** Capture an unconditional or Boolean-guarded source inequality. */
    constructor(inequality: SourceInequality, guards: Map<Int, Boolean> = emptyMap()) :
        this(inequality, guards, emptyMap())

    private val captured = guards.toMap()
    private val capturedIntegers = integerPins.toMap()
    internal val guardCount: Int get() = captured.size
    internal val integerPinCount: Int get() = capturedIntegers.size

    /** Boolean source pins required to use this premise. */
    val guards: Map<Int, Boolean> get() = captured.toMap()

    /** Exact integer source equalities required to use this premise. */
    val integerPins: Map<SourceCoordinate, BigFraction> get() = capturedIntegers.toMap()

    internal fun guardsHold(condition: SourceCondition): Boolean =
        captured.all { (id, value) -> condition.booleanValue(id) == value }

    init {
        require(capturedIntegers.all { (id, value) ->
            id.kind == SourceCoordinate.Kind.Integer && value.isInteger
        })
    }
}

/** Source-specific complete assignment and recession checks; unsupported semantics must decline. */
interface SourceSemanticsChecker {
    /** Check all declarations, constraints and invocation restrictions using exact coordinates. */
    fun witness(sample: Sample, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck

    /** Check an exact objective value using the original source objective. */
    fun objectiveEquals(
        sample: Sample, value: SourceValue, scope: SourceScope, cancellation: ExecutionControl,
    ): SourceEvidenceCheck = SourceEvidenceCheck.Unavailable("original-source objective checker unavailable")

    /** Check typed source-specific derivation data against original semantics. */
    fun derivation(
        claim: SourceClaim, derivation: SourceDerivation.Extension, scope: SourceScope, cancellation: ExecutionControl,
    ): SourceEvidenceCheck = SourceEvidenceCheck.Unavailable("source-specific derivation checker unavailable")

    /** Check a feasible base, all recession conditions and exact objective improvement. */
    fun ray(claim: SourceClaim.Ray, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck
}

/** Immutable consumer-owned original-source premises and objective, independent of a proof producer. */
class SourceProofContext private constructor(
    /** Original-source invocation and objective. */
    val scope: SourceScope,
    private val data: LinearData,
    internal val semanticsChecker: SourceSemanticsChecker?,
    /** Captured source interpretation, absent when the context has no bound source owner. */
    val semantics: EffectiveSourceSemantics?,
) {
    /** Capture the original source and its exact structural inputs. */
    constructor(
        scope: SourceScope,
        coordinates: Set<SourceCoordinate>,
        premises: Map<String, SourcePremise>,
        objective: Map<SourceCoordinate, BigFraction>? = null,
        objectiveConstant: BigFraction = BigFraction.ZERO,
        semanticsChecker: SourceSemanticsChecker? = null,
        semantics: EffectiveSourceSemantics? = null,
    ) : this(scope, LinearData(coordinates, premises, objective, objectiveConstant), semanticsChecker, semantics)

    internal val coordinateCount: Int get() = data.coordinates.size
    internal val premiseCount: Int get() = data.premises.size
    internal val affineObjectiveAvailable: Boolean get() = data.objective != null
    internal val hasBooleanCoordinates: Boolean get() = data.hasBooleanCoordinates

    /** Declared source coordinates. */
    val coordinates: Set<SourceCoordinate> get() = data.coordinates.toSet()

    /** Original rows and declarations indexed by stable premise identifiers. */
    val premises: Map<String, SourcePremise> get() = data.premises.toMap()

    /** Exact affine source objective coefficients; an omitted constructor objective has no affine authority. */
    val objective: Map<SourceCoordinate, BigFraction> get() = data.objective.orEmpty().toMap()

    /** Exact original-source objective constant. */
    val objectiveConstant: BigFraction get() = data.objectiveConstant

    // Internal scalar lookups and traversal avoid copying the captured source maps or exposing their
    // entries. Public callers receive independent snapshots.
    internal fun premise(id: String): SourcePremise? = data.premises[id]

    internal fun allPremises(predicate: (String, SourcePremise) -> Boolean): Boolean {
        for ((name, premise) in data.premises) if (!predicate(name, premise)) return false
        return true
    }

    internal fun containsCoordinate(coordinate: SourceCoordinate): Boolean = coordinate in data.coordinates

    internal fun matchesAffineObjective(inequality: SourceInequality, sign: BigFraction): Boolean {
        val objective = checkNotNull(data.objective)
        return inequality.supportSize == objective.size &&
            objective.all { (id, value) -> inequality.coefficient(id) == sign * value }
    }

    internal fun hasSameLinearData(other: SourceProofContext): Boolean =
        data === other.data || data.matches(other.data)

    internal fun view(
        scope: SourceScope = this.scope,
        checker: SourceSemanticsChecker? = semanticsChecker,
    ): SourceProofContext = SourceProofContext(scope, data, checker, semantics)

    private class LinearData(
        coordinates: Set<SourceCoordinate>,
        premises: Map<String, SourcePremise>,
        objective: Map<SourceCoordinate, BigFraction>?,
        val objectiveConstant: BigFraction,
    ) {
        val coordinates = coordinates.toSet()
        val premises = premises.toMap()
        val objective = objective?.filterValues { !it.isZero }?.toMap()
        val hasBooleanCoordinates = this.coordinates.any { it.kind == SourceCoordinate.Kind.Boolean }

        init {
            require(this.premises.keys.none { it.isBlank() })
            require(this.objective.orEmpty().keys.all { it in this.coordinates })
            require(this.premises.values.all { premise ->
                premise.inequality.hasOnlyCoordinates(this.coordinates) &&
                    premise.guards.keys.all {
                        SourceCoordinate(SourceCoordinate.Kind.Boolean, it) in this.coordinates
                    } &&
                    premise.integerPins.keys.all { it in this.coordinates }
            })
        }

        fun matches(other: LinearData): Boolean =
            coordinates == other.coordinates && premises == other.premises &&
                objective.orEmpty() == other.objective.orEmpty() && objectiveConstant == other.objectiveConstant
    }
}

/** Checks retained derivations against a consumer's original source under caller cancellation and work budgets. */
class SourceEvidenceVerifier(
    private val context: SourceProofContext,
) {
    /** Verify scope, premises, imports, branch coverage and the mathematical claim. */
    fun verify(evidence: SourceEvidence, cancellation: ExecutionControl = ExecutionControl.Never): SourceEvidenceCheck =
        checked { Run(cancellation).verify(evidence, context.scope) }

    internal fun verifyAll(
        evidence: List<SourceEvidence>, cancellation: ExecutionControl,
    ): List<SourceEvidenceCheck> {
        val run = Run(cancellation.latched())
        return evidence.map { checked { run.verify(it, context.scope) } }
    }

    private inline fun checked(block: () -> SourceEvidenceCheck): SourceEvidenceCheck = try {
        block()
    } catch (stop: ProofStop) {
        stop.verdict
    } catch (_: PolynomialInterrupted) {
        SourceEvidenceCheck.Unavailable("original-source arithmetic check cancelled")
    } catch (_: PolynomialResourceLimit) {
        SourceEvidenceCheck.Unavailable("original-source arithmetic allowance exhausted")
    }

    private enum class Mode { Claim, Inequality, ClaimDone, InequalityDone }

    private sealed interface ProofFrame {
        class CheckClaim(
            val claim: SourceClaim,
            val derivation: SourceDerivation,
            val scope: SourceScope,
        ) : ProofFrame

        class MarkCheckedBound(val imported: SourceEvidence) : ProofFrame

        class CheckObjectiveEquals(
            val sample: Sample,
            val value: SourceValue,
            val scope: SourceScope,
        ) : ProofFrame

        class CheckBoundInequality(val claim: SourceClaim.Bound, val scope: SourceScope) : ProofFrame
        data object CheckRefutationInequality : ProofFrame
        class CheckConsequenceInequality(val inequality: SourceInequality) : ProofFrame
        class ReturnImportedInequality(val inequality: SourceInequality) : ProofFrame

        class CacheInequality(val key: IdentityKey, val scope: SourceScope) : ProofFrame

        class CombineTerms(
            val terms: List<SourceDerivation.Combination.Term>,
            val scope: SourceScope,
            var index: Int = 0,
            val coefficients: MutableMap<SourceCoordinate, BigFraction> = mutableMapOf(),
            var rhs: BigFraction = BigFraction.ZERO,
            var strict: Boolean = false,
        ) : ProofFrame

        data object RoundInteger : ProofFrame

        class RoundMixed(
            val bounds: List<SourceDerivation>,
            val scope: SourceScope,
            var row: SourceInequality? = null,
            val evaluatedBounds: ArrayList<SourceInequality> = ArrayList(bounds.size),
        ) : ProofFrame
    }

    // Explicit heap stack avoids JVM/Native call-stack overflow on deep proof trees.
    private inner class Run(
        private val cancellation: ExecutionControl,
    ) {
        private val integerScopes = mutableMapOf<SourceCondition, SourceIntegerBounds>()
        private val scopeInequalities = HashMap<IdentityKey, HashMap<IdentityKey, SourceInequality>>()
        private var lastInequalityScope: SourceScope? = null
        private var lastInequalityCache: HashMap<IdentityKey, SourceInequality>? = null
        private val frames = ArrayList<ProofFrame>()
        private var lastCheckedBound: SourceEvidence? = null
        private var mode = Mode.Claim
        private lateinit var currentClaim: SourceClaim
        private lateinit var currentDerivation: SourceDerivation
        private lateinit var currentScope: SourceScope
        private var producedRow: SourceInequality? = null

        private fun step(units: Long = 1L) {
            if (cancellation.stoppedAfter(units)) {
                throw ProofStop(SourceEvidenceCheck.Unavailable("source proof verification cancelled"))
            }
        }

        private fun startClaim(claim: SourceClaim, derivation: SourceDerivation, scope: SourceScope) {
            currentClaim = claim
            currentDerivation = derivation
            currentScope = scope
            mode = Mode.Claim
        }

        private fun startInequality(derivation: SourceDerivation, scope: SourceScope) {
            currentDerivation = derivation
            currentScope = scope
            mode = Mode.Inequality
        }

        private fun completeClaim() {
            mode = Mode.ClaimDone
        }

        private fun completeInequality(row: SourceInequality) {
            producedRow = row
            mode = Mode.InequalityDone
        }

        private fun enterEvidence(evidence: SourceEvidence, expected: SourceScope) {
            step()
            if (evidence.scope != expected) {
                rejectProof("evidence belongs to a different source invocation or objective")
            }
            if (!validCondition(expected.condition)) {
                rejectProof("invocation references undeclared source coordinates")
            }
            startClaim(evidence.claim, evidence.derivation, expected)
        }

        fun verify(evidence: SourceEvidence, expected: SourceScope): SourceEvidenceCheck {
            frames.clear()
            producedRow = null
            enterEvidence(evidence, expected)
            while (true) {
                when (mode) {
                    Mode.Claim -> processClaim()
                    Mode.Inequality -> processInequality()
                    Mode.ClaimDone -> if (!finishClaim()) {
                        step()
                        return SourceEvidenceCheck.Checked
                    }
                    Mode.InequalityDone -> finishInequality()
                }
            }
        }

        private fun processBoundImport(claim: SourceClaim, imported: SourceEvidence, scope: SourceScope) {
            val requested = claim as? SourceClaim.Bound ?: rejectProof("bound import requires an objective claim")
            val retained = imported.claim as? SourceClaim.Bound ?: rejectProof("import has no objective bound")
            val target = (requested.value as? SourceValue.Rational)?.value
                ?: rejectProof("bound import requires a rational objective value")
            val proven = (retained.value as? SourceValue.Rational)?.value
                ?: rejectProof("bound import requires a rational source bound")
            val objective = scope.objective ?: rejectProof("bound import has no source objective")
            if (imported.scope.revision != scope.revision || imported.scope.objective != objective ||
                !scope.condition.implies(imported.scope.condition)
            ) rejectProof("bound import has a foreign source, objective or stronger assumptions")
            val comparison = if (objective.sense == ObjectiveSense.MINIMIZE) proven.compareTo(target)
            else target.compareTo(proven)
            if (comparison < 0 || (comparison == 0 && requested.strict && !retained.strict)) {
                rejectProof("retained bound does not imply the requested value")
            }
            if (lastCheckedBound === imported) {
                completeClaim()
                return
            }
            if (imported.derivation is SourceBoundImport || !validCondition(imported.scope.condition)) {
                rejectProof("bound import requires an original derivation and declared source coordinates")
            }
            frames.add(ProofFrame.MarkCheckedBound(imported))
            startClaim(retained, imported.derivation, imported.scope)
        }

        private fun processRefutationImport(claim: SourceClaim, imported: SourceEvidence, scope: SourceScope) {
            if (claim != SourceClaim.Refutation && (claim !is SourceClaim.Bound || scope.objective == null)) {
                rejectProof("refutation import requires a contradiction or an objective bound")
            }
            if (imported.claim != SourceClaim.Refutation || imported.scope.revision != scope.revision ||
                imported.scope.objective != scope.objective || !scope.condition.implies(imported.scope.condition)
            ) rejectProof("refutation import has a foreign source, objective or stronger assumptions")
            if (imported.derivation is SourceRefutationImport || !validCondition(imported.scope.condition)) {
                rejectProof("refutation import requires an original derivation and declared source coordinates")
            }
            startClaim(SourceClaim.Refutation, imported.derivation, imported.scope)
        }

        private fun validCondition(condition: SourceCondition): Boolean =
            condition.usesDeclaredCoordinates(context::containsCoordinate)

        private fun processClaim() {
            step()
            val claim = currentClaim
            val derivation = currentDerivation
            val scope = currentScope
            when (derivation) {
                is SourceDerivation.Unavailable -> stopProof(SourceEvidenceCheck.Unavailable(derivation.reason))
                is SourceBoundImport -> processBoundImport(claim, derivation.evidence, scope)
                is SourceRefutationImport -> processRefutationImport(claim, derivation.evidence, scope)
                is SourceDerivation.Extension -> {
                    val checked = context.semanticsChecker?.derivation(claim, derivation, scope, cancellation)
                        ?: SourceEvidenceCheck.Unavailable("source-specific derivation checker unavailable")
                    if (checked != SourceEvidenceCheck.Checked) stopProof(checked)
                    completeClaim()
                }
                is SourceDerivation.Import -> processImport(claim, derivation.evidence, scope)
                is SourceDerivation.BooleanSplit -> processBooleanSplit(claim, derivation, scope)
                is SourceDerivation.IntegerSplit -> processIntegerSplit(claim, derivation, scope)
                else -> processClaimBody(claim, derivation, scope)
            }
        }

        private fun processImport(claim: SourceClaim, imported: SourceEvidence, scope: SourceScope) {
            if (imported.scope.revision != scope.revision || imported.scope.objective != scope.objective ||
                !scope.condition.implies(imported.scope.condition)
            ) rejectProof("import has a foreign source, objective or stronger assumptions")
            if (claim is SourceClaim.Witness || claim is SourceClaim.Ray ||
                claim is SourceClaim.Optimal || claim is SourceClaim.Limit || claim is SourceClaim.Unbounded ||
                claim is SourceClaim.Extension
            ) rejectProof("import does not establish the requested claim")
            val matching = if (claim is SourceClaim.Bound && imported.claim == SourceClaim.Refutation) {
                if (scope.objective == null) rejectProof("objective bound has no objective scope")
                SourceEvidenceCheck.Checked
            } else matchSourceClaims(claim, imported.claim, cancellation)
            if (matching != SourceEvidenceCheck.Checked) stopProof(matching)
            enterEvidence(imported, imported.scope)
        }

        private fun processBooleanSplit(
            claim: SourceClaim, derivation: SourceDerivation.BooleanSplit, scope: SourceScope,
        ) {
            if (derivation.id < 0) rejectProof("Boolean coverage references an invalid coordinate")
            val coordinate = SourceCoordinate(SourceCoordinate.Kind.Boolean, derivation.id)
            if (!context.containsCoordinate(coordinate) || scope.condition.booleanValue(derivation.id) != null) {
                rejectProof("Boolean coverage must split an unpinned declared coordinate")
            }
            frames.add(ProofFrame.CheckClaim(claim, derivation.whenTrue,
                scope.copy(condition = scope.condition.pin(derivation.id, true))))
            startClaim(claim, derivation.whenFalse,
                scope.copy(condition = scope.condition.pin(derivation.id, false)))
        }

        private fun processIntegerSplit(
            claim: SourceClaim, derivation: SourceDerivation.IntegerSplit, scope: SourceScope,
        ) {
            val id = derivation.coordinate
            if (id.kind != SourceCoordinate.Kind.Integer || !context.containsCoordinate(id) ||
                !derivation.threshold.isInteger
            ) rejectProof("integer coverage requires a declared integer and integral threshold")
            frames.add(ProofFrame.CheckClaim(claim, derivation.above,
                scope.copy(condition = scope.condition.bound(id, derivation.threshold + BigFraction.ONE,
                    upper = false))))
            startClaim(claim, derivation.below,
                scope.copy(condition = scope.condition.bound(id, derivation.threshold, upper = true)))
        }

        private fun processClaimBody(claim: SourceClaim, derivation: SourceDerivation, scope: SourceScope) {
            when (claim) {
                is SourceClaim.Witness -> {
                    if (derivation != SourceDerivation.SourceWitness) {
                        rejectProof("a witness requires an original-source assignment check")
                    }
                    val checked = context.semanticsChecker?.witness(claim.sample, scope, cancellation)
                        ?: SourceEvidenceCheck.Unavailable("original-source witness checker unavailable")
                    if (checked != SourceEvidenceCheck.Checked) stopProof(checked)
                    completeClaim()
                }
                is SourceClaim.Ray -> {
                    if (derivation != SourceDerivation.SourceRay) {
                        rejectProof("unboundedness requires a source point and recession check")
                    }
                    val checked = context.semanticsChecker?.ray(claim, scope, cancellation)
                        ?: SourceEvidenceCheck.Unavailable("original-source recession checker unavailable")
                    if (checked != SourceEvidenceCheck.Checked) stopProof(checked)
                    completeClaim()
                }
                is SourceClaim.Bound -> {
                    if (scope.objective == null) rejectProof("objective bound has no objective scope")
                    frames.add(ProofFrame.CheckBoundInequality(claim, scope))
                    startInequality(derivation, scope)
                }
                is SourceClaim.Optimal -> {
                    val pair = derivation as? SourceDerivation.Optimum
                        ?: rejectProof("optimality requires a witness and matching global bound")
                    frames.add(ProofFrame.CheckObjectiveEquals(claim.sample, claim.value, scope))
                    frames.add(ProofFrame.CheckClaim(SourceClaim.Bound(claim.value), pair.bound, scope))
                    startClaim(SourceClaim.Witness(claim.sample), pair.witness, scope)
                }
                is SourceClaim.Clause -> processClause(claim, derivation, scope)
                is SourceClaim.Limit, is SourceClaim.Unbounded, is SourceClaim.Extension ->
                    stopProof(SourceEvidenceCheck.Unavailable("source-specific claim requires a supported derivation"))
                SourceClaim.Refutation -> {
                    frames.add(ProofFrame.CheckRefutationInequality)
                    startInequality(derivation, scope)
                }
                is SourceClaim.Consequence -> {
                    if (claim.inequality.coefficients.keys.any { !context.containsCoordinate(it) }) {
                        rejectProof("consequence references undeclared source coordinates")
                    }
                    frames.add(ProofFrame.CheckConsequenceInequality(claim.inequality))
                    startInequality(derivation, scope)
                }
            }
        }

        private fun processClause(claim: SourceClaim.Clause, derivation: SourceDerivation, scope: SourceScope) {
            val discharged = derivation as? SourceDerivation.Discharge
                ?: rejectProof("clause requires a checked conditional refutation")
            val condition = scope.condition.pinAll(claim.literalCount) { put ->
                claim.forEachLiteral { id, value ->
                    step()
                    if (!context.containsCoordinate(SourceCoordinate(SourceCoordinate.Kind.Boolean, id)) ||
                        scope.condition.booleanValue(id) != null
                    ) rejectProof("clause discharge requires unpinned declared source Booleans")
                    put(id, !value)
                }
            }
            if (discharged.refutation.claim != SourceClaim.Refutation) {
                rejectProof("clause discharge has no refutation claim")
            }
            enterEvidence(discharged.refutation, scope.copy(condition = condition))
        }

        private fun finishClaim(): Boolean {
            while (frames.isNotEmpty()) {
                when (val frame = frames.removeAt(frames.lastIndex)) {
                    is ProofFrame.MarkCheckedBound -> lastCheckedBound = frame.imported
                    is ProofFrame.CheckClaim -> {
                        startClaim(frame.claim, frame.derivation, frame.scope)
                        return true
                    }
                    is ProofFrame.CheckObjectiveEquals -> {
                        val checked = context.semanticsChecker?.objectiveEquals(
                            frame.sample, frame.value, frame.scope, cancellation,
                        ) ?: SourceEvidenceCheck.Unavailable("original-source objective checker unavailable")
                        if (checked != SourceEvidenceCheck.Checked) stopProof(checked)
                    }
                    is ProofFrame.ReturnImportedInequality -> {
                        completeInequality(frame.inequality)
                        return true
                    }
                    else -> error("unexpected proof frame on claim completion")
                }
            }
            return false
        }

        private fun inequalityCache(scope: SourceScope): HashMap<IdentityKey, SourceInequality> {
            if (scope === lastInequalityScope) return checkNotNull(lastInequalityCache)
            val cache = scopeInequalities.getOrPut(IdentityKey(scope)) { HashMap() }
            lastInequalityScope = scope
            lastInequalityCache = cache
            return cache
        }

        private fun inequalityCacheKey(derivation: SourceDerivation): IdentityKey? = when (derivation) {
            is SourceDerivation.Combination -> if (derivation.terms.isEmpty()) null else IdentityKey(derivation)
            is SourceDerivation.IntegerRounding,
            is SourceDerivation.MixedIntegerRounding -> IdentityKey(derivation)
            is SourceDerivation.Import -> IdentityKey(derivation.evidence)
            else -> null
        }

        private fun processInequality() {
            step()
            val derivation = currentDerivation
            val scope = currentScope
            val cacheKey = inequalityCacheKey(derivation)
            if (cacheKey != null) {
                inequalityCache(scope)[cacheKey]?.let {
                    completeInequality(it)
                    return
                }
            }
            when (derivation) {
                is SourceDerivation.Premise -> completeInequality(resolvePremise(derivation, scope))
                is SourceDerivation.Assumption -> completeInequality(resolveAssumption(derivation, scope))
                is SourceDerivation.Combination -> if (derivation.terms.isEmpty()) {
                    completeInequality(SourceInequality(emptyMap(), BigFraction.ZERO, false))
                } else {
                    step()
                    val first = derivation.terms[0]
                    if (first.weight < BigFraction.ZERO) rejectProof("negative inequality multiplier")
                    frames.add(ProofFrame.CacheInequality(checkNotNull(cacheKey), scope))
                    frames.add(ProofFrame.CombineTerms(derivation.terms, scope))
                    startInequality(first.derivation, scope)
                }
                is SourceDerivation.IntegerRounding -> {
                    frames.add(ProofFrame.CacheInequality(checkNotNull(cacheKey), scope))
                    frames.add(ProofFrame.RoundInteger)
                    startInequality(derivation.inequality, scope)
                }
                is SourceDerivation.MixedIntegerRounding -> {
                    frames.add(ProofFrame.CacheInequality(checkNotNull(cacheKey), scope))
                    frames.add(ProofFrame.RoundMixed(derivation.bounds, scope))
                    startInequality(derivation.inequality, scope)
                }
                is SourceDerivation.Import -> {
                    val consequence = derivation.evidence.claim as? SourceClaim.Consequence
                        ?: rejectProof("inequality import requires a proved consequence")
                    frames.add(ProofFrame.CacheInequality(checkNotNull(cacheKey), scope))
                    frames.add(ProofFrame.ReturnImportedInequality(consequence.inequality))
                    startClaim(consequence, derivation, scope)
                }
                is SourceDerivation.Unavailable -> stopProof(SourceEvidenceCheck.Unavailable(derivation.reason))
                else -> rejectProof("derivation does not produce a source inequality")
            }
        }

        private fun resolvePremise(derivation: SourceDerivation.Premise, scope: SourceScope): SourceInequality {
            val premise = context.premise(derivation.id)
                ?: rejectProof("unknown original-source premise ${derivation.id}")
            if (!premise.guardsHold(scope.condition)) {
                rejectProof("original-source premise guard is not established")
            }
            if (premise.integerPinCount != 0) {
                val bounds = integerScopes[scope.condition]
                    ?: context.integerPinBounds(scope.condition, cancellation)?.also {
                        integerScopes[scope.condition] = it
                    }
                    ?: throw ProofStop(SourceEvidenceCheck.Unavailable("integer premise scope check stopped"))
                if (bounds.status(premise.integerPins) != IntegerPinStatus.Established) {
                    rejectProof("original-source integer premise guard is not established")
                }
            }
            return premise.inequality
        }

        private fun resolveAssumption(derivation: SourceDerivation.Assumption, scope: SourceScope): SourceInequality {
            if (!context.containsCoordinate(derivation.coordinate)) {
                rejectProof("assumption references an undeclared coordinate")
            }
            val value = scope.condition.boundValue(derivation.coordinate, derivation.upper)
                ?: rejectProof("assumption is absent from the invocation")
            val sign = if (derivation.upper) BigFraction.ONE else BigFraction.ofLong(-1)
            return SourceInequality(mapOf(derivation.coordinate to sign), value * sign)
        }

        private fun finishInequality() {
            val row = checkNotNull(producedRow)
            producedRow = null
            when (val frame = frames.last()) {
                is ProofFrame.CheckBoundInequality -> {
                    frames.removeAt(frames.lastIndex)
                    checkBoundInequality(frame.claim, frame.scope, row)
                    completeClaim()
                }
                ProofFrame.CheckRefutationInequality -> {
                    frames.removeAt(frames.lastIndex)
                    if (!row.contradicts()) rejectProof("derivation is not a contradiction")
                    completeClaim()
                }
                is ProofFrame.CheckConsequenceInequality -> {
                    frames.removeAt(frames.lastIndex)
                    if (!(row.entails(frame.inequality) || row.contradicts())) {
                        rejectProof("derivation does not establish the consequence")
                    }
                    completeClaim()
                }
                is ProofFrame.CombineTerms -> advanceCombination(frame, row)
                ProofFrame.RoundInteger -> {
                    frames.removeAt(frames.lastIndex)
                    completeInequality(roundInteger(row))
                }
                is ProofFrame.RoundMixed -> advanceMixedRounding(frame, row)
                is ProofFrame.CacheInequality -> {
                    frames.removeAt(frames.lastIndex)
                    inequalityCache(frame.scope)[frame.key] = row
                    completeInequality(row)
                }
                else -> error("unexpected proof frame on inequality completion")
            }
        }

        private fun checkBoundInequality(claim: SourceClaim.Bound, scope: SourceScope, derived: SourceInequality) {
            val objective = checkNotNull(scope.objective)
            val sign = if (objective.sense == ObjectiveSense.MINIMIZE) BigFraction.MINUS_ONE else BigFraction.ONE
            if (derived.contradicts()) return
            if (!context.affineObjectiveAvailable) {
                stopProof(SourceEvidenceCheck.Unavailable("original affine objective derivation unavailable"))
            }
            if (!context.matchesAffineObjective(derived, sign)) {
                rejectProof("derivation does not establish the source objective coefficients")
            }
            val algebraic = AlgebraicArithmetic(PolynomialArithmetic(cancellation))
            val exact = when (val value = claim.value) {
                is SourceValue.Rational -> algebraic.rational(value.value)
                is SourceValue.Algebraic -> value.value
                is SourceValue.Extension ->
                    stopProof(SourceEvidenceCheck.Unavailable("symbolic objective checker unavailable"))
            }
            val rhs = algebraic.multiply(
                algebraic.rational(sign),
                algebraic.subtract(exact, algebraic.rational(context.objectiveConstant)),
            )
            val comparison = algebraic.compare(algebraic.rational(derived.rhs), rhs)
            if (comparison > 0 || (comparison == 0 && !derived.strict && claim.strict)) {
                rejectProof("derivation does not establish the objective bound")
            }
        }

        private fun advanceCombination(frame: ProofFrame.CombineTerms, row: SourceInequality) {
            val term = frame.terms[frame.index]
            row.forEachCoefficient { id, value ->
                step(scalarWork(term.weight, value))
                frame.coefficients[id] = (frame.coefficients[id] ?: BigFraction.ZERO) + term.weight * value
                true
            }
            step(scalarWork(term.weight, row.rhs))
            frame.rhs += term.weight * row.rhs
            frame.strict = frame.strict || (!term.weight.isZero && row.strict)
            frame.index++
            if (frame.index < frame.terms.size) {
                step()
                val next = frame.terms[frame.index]
                if (next.weight < BigFraction.ZERO) rejectProof("negative inequality multiplier")
                startInequality(next.derivation, frame.scope)
            } else {
                frames.removeAt(frames.lastIndex)
                completeInequality(SourceInequality(frame.coefficients, frame.rhs, frame.strict))
            }
        }

        private fun roundInteger(row: SourceInequality): SourceInequality {
            val coefficients = row.coefficients
            for ((coordinate, coefficient) in coefficients) {
                step(scalarWork(coefficient, BigFraction.ONE))
                if (!context.containsCoordinate(coordinate) ||
                    coordinate.kind != SourceCoordinate.Kind.Integer || !coefficient.isInteger
                ) rejectProof("integer rounding requires integral activity over declared integers")
            }
            step(scalarWork(row.rhs, BigFraction.ONE))
            val rhs = if (row.strict) row.rhs.ceil() - BigFraction.ONE else row.rhs.floor()
            return SourceInequality(coefficients, rhs)
        }

        private fun advanceMixedRounding(frame: ProofFrame.RoundMixed, row: SourceInequality) {
            if (frame.row == null) {
                frame.row = row
                if (frame.bounds.isNotEmpty()) {
                    startInequality(frame.bounds[0], frame.scope)
                    return
                }
            } else {
                frame.evaluatedBounds.add(row)
                val next = frame.evaluatedBounds.size
                if (next < frame.bounds.size) {
                    startInequality(frame.bounds[next], frame.scope)
                    return
                }
            }
            frames.removeAt(frames.lastIndex)
            val base = checkNotNull(frame.row)
            if (base.coefficients.keys.any { !context.containsCoordinate(it) }) {
                rejectProof("mixed integer rounding references an undeclared coordinate")
            }
            var cancelled = false
            val control = if (cancellation === ExecutionControl.Never) cancellation
            else object : ExecutionControl(cancellation) {
                override fun isCancelled(): Boolean {
                    if (cancellation()) {
                        cancelled = true
                        return true
                    }
                    return false
                }
            }
            val rounded = mixedIntegerRounding(base, frame.evaluatedBounds, control)
            if (cancelled) stopProof(SourceEvidenceCheck.Unavailable("source proof verification cancelled"))
            completeInequality(
                rounded ?: rejectProof("mixed integer rounding requires integral activity and continuous bounds"),
            )
        }
    }
}

internal fun ExecutionControl.latched(): ExecutionControl {
    if (this === ExecutionControl.Never) return this
    val owner = this
    return object : ExecutionControl(owner) {
        private var stopped = false
        override fun isCancelled(): Boolean {
            if (!stopped && owner()) stopped = true
            return stopped
        }
    }
}

private class IdentityKey(val target: Any) {
    override fun equals(other: Any?): Boolean = other is IdentityKey && target === other.target
    override fun hashCode(): Int = identityHash(target)
}

private class ProofStop(val verdict: SourceEvidenceCheck) : RuntimeException()

private fun rejectProof(reason: String): Nothing = stopProof(SourceEvidenceCheck.Rejected(reason))

private fun stopProof(verdict: SourceEvidenceCheck): Nothing = throw ProofStop(verdict)
