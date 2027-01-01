package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.selector.IndomainCompactDiffnEnds
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.IndomainRandom
import com.eignex.klause.backtrack.selector.LastConflict
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.backtrack.selector.allowsIntConflictLiteralBranching
import com.eignex.klause.backtrack.selector.boundsMidpoint
import com.eignex.klause.backtrack.selector.guidedIntValueOrNull
import com.eignex.klause.backtrack.selector.isOpen
import com.eignex.klause.backtrack.selector.literalVsids
import com.eignex.klause.backtrack.selector.needsConflictFactors
import com.eignex.klause.backtrack.selector.needsPropagationImplied
import com.eignex.klause.backtrack.selector.primitiveUnassign
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.CpRestrictionDecision
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.LeafColumns
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.VariableUndoListener
import com.eignex.klause.propagation.learnedClause
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.ExplainedLearnedConflict
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.Vsids
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

// Columns no factor declares and the objective gives no term, completed at leaves. Only CP factors declare what
// they read, while a componentFactory component may read any column through the shared trail, so a search with
// such components decides every column (null).
internal fun BacktrackParams.leafColumns(
    session: PropagationSession,
    objective: LinearObjective? = null,
): LeafColumns? {
    val unread = (if (componentFactory == null) session.projection.unreadColumns else null) ?: return null
    return if (objective == null) unread
    else unread.withoutTerms(objective.boolWeightValues, objective.intCoefficientValues)
}

internal interface TunableVariableSelector : VariableSelector {
    fun withTuning(tuning: BacktrackTuning): VariableSelector
}

internal fun VariableSelector.freshWithTuning(tuning: BacktrackTuning): VariableSelector = when (this) {
    is TunableVariableSelector -> withTuning(tuning)
    else -> fresh()
}

@InternalKlauseApi
class BacktrackBrancher(
    private val session: PropagationSession,
    params: BacktrackParams,
    private var sink: SolveStatsSink?,
    private val branching: BacktrackBranching = BacktrackBranching.Selectors,
    private val nativeConflict: () -> PropagationResult.Unsat? = { null },
    private val leafColumns: LeafColumns? = null,
    preferCompactDiffnEnds: Boolean = false,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) : SearchBrancher,
    SearchBranchAttemptObserver {
    // Node count from which the next restart may count root fixings. The count visits every variable, so it runs
    // at most once per that many nodes: one visit per node, amortized.
    private var nextRootCount = 0L
    private val variables = params.variableSelector.freshWithTuning(tuning)
    private val values = if (!preferCompactDiffnEnds && params.valueSelector === IndomainCompactDiffnEnds) {
        IndomainRandom
    } else params.valueSelector.fresh()
    private val phase = PhaseSaving(session.numBoolVars, session.problem.numIntVars, params)
    private val rng = Random(params.randomSeed ?: Random.Default.nextLong())
    private var onEvent = params.onEvent
    private var branchObserver = params.branchObserver
    private var restartCount = 0L

    private val literalVsids: Vsids? =
        if (session.problem.numIntVars > 0) variables.literalVsids() else null
    private val intLitBuffer: IntConflictLiteralBuffer? =
        if (literalVsids != null) IntConflictLiteralBuffer() else null
    private val branchChoice: IntBranchChoice? =
        if (literalVsids != null) IntBranchChoice() else null
    private val openIntLitPredicate: IntLiteralOpenPredicate? = if (literalVsids != null) {
        IntLiteralOpenPredicate { varId, isEq, threshold -> isIntLiteralOpen(session, varId, isEq, threshold) }
    } else null
    private val learnedBoolScratch: IntArrayList? = if (literalVsids != null) IntArrayList() else null
    private val learnedIntScratch: IntArrayList? = if (literalVsids != null) IntArrayList() else null

    // Tracks the guard-literal array already bumped by onConflict / onCascadeConflict so onLearnedConflict does not
    // double-bump a CP conflict while still picking up LP / peer learned conflicts.
    private var lastBumpedGuardLits: IntArray? = null
    private var sharedSession: SearchSession? = null

    // A replayed point leads every value order, restarts included, until a decision it led conflicts.
    private var hint: Sample? = null
    private val hinted = HashSet<SearchDecision>()

    init {
        session.completeAtLeaves(leafColumns)
        variables.onSessionCreated(session)
        literalVsids?.ensureSized(session.branchingState)
        session.collectConflictFactors = variables.needsConflictFactors()
        if (params.phaseSaving || params.targetPhasing) {
            val densePhase = phase.denseBoolPhase
            if (session.problem.numIntVars == 0 && densePhase != null) {
                session.flatBoolPhaseSink = densePhase
            } else {
                session.retractingListener = VariableUndoListener { phase.capture(it, session) }
            }
        }
        if (variables.tracksUnassign) {
            val unassigned = variables.primitiveUnassign()
            session.primitiveUnassignListener = if (session.problem.numIntVars == 0) {
                VariableUndoListener { unassigned.onUnassignBool(it) }
            } else {
                VariableUndoListener { encoded ->
                    val numBool = session.numBoolVars
                    if (encoded < numBool) unassigned.onUnassignBool(encoded)
                    else unassigned.onUnassignInt(encoded - numBool)
                }
            }
        }
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        if (context is SearchSession) sharedSession = context
        val branchingPicked = branching.pick(session)?.takeIf(session::isOpen)
        if (branchingPicked == null && hint == null && literalVsids != null &&
            values.allowsIntConflictLiteralBranching()
        ) {
            return nextConflictLiteralBranch(literalVsids, context)
        }
        val baseline = branchingPicked ?: variables.pick(session, rng) ?: return null
        val variable = if (hint == null) branching.refineVariable(session, baseline).takeIf(session::isOpen) ?: baseline
        else baseline
        return branchOnVariable(variable, context)
    }

    private fun VariableSelector.pickWithLiterals(
        vsids: Vsids,
        out: IntBranchChoice,
        open: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        val wrapped = when (this) {
            is LastConflict -> {
                val variable = openPending(session)
                if (variable != null) {
                    if (variable is VarRef.IntVar &&
                        vsids.pickBestOpenIntLiteralForVar(session.branchingState, variable.varId, out, open)
                    ) return out
                    return out.setVariable(variable)
                }
                base
            }
            is TieredVariableSelector -> {
                pickInTiers(session, rng)?.let { return out.setVariable(it) }
                fallback
            }
            else -> return vsids.pickWithIntLiteral(session.branchingState, rng, out, open)
        }
        return wrapped.pickWithLiterals(vsids, out, open) ?: wrapped.pick(session, rng)?.let(out::setVariable)
    }

    private fun nextConflictLiteralBranch(vsids: Vsids, context: SearchContext): List<SearchDecision>? {
        val choice = variables.pickWithLiterals(
            vsids, checkNotNull(branchChoice), checkNotNull(openIntLitPredicate),
        ) ?: return null
        val baseVar = if (choice.isIntLiteral) VarRef.IntVar(choice.intVarId) else checkNotNull(choice.variable)
        val refined = branching.refineVariable(session, baseVar).takeIf(session::isOpen) ?: baseVar
        if (!choice.isIntLiteral || refined != baseVar) return branchOnVariable(refined, context)
        branching.onBranch(baseVar)
        val preferFirst = preferredIntLiteralPolarity(
            choice.intVarId,
            choice.isEq,
            choice.threshold,
            choice.preferFirst,
        )
        val alternatives = splitConflictIntLiteral(
            session,
            choice.intVarId,
            choice.isEq,
            choice.threshold,
            preferFirst,
        )
        return branching.orderAlternatives(baseVar, alternatives)
    }

    private fun branchOnVariable(variable: VarRef, context: SearchContext): List<SearchDecision> {
        branching.onBranch(variable)
        if (variable is VarRef.Bool && branching === BacktrackBranching.Selectors && hint == null) {
            fastBoolAlternatives(variable.varId)?.let { return it }
        }
        val phased = if (values is SolutionGuided) {
            values.valuesWithBaseTransform(session, variable, rng) { phase.applyPhase(variable, it, rng) }
        } else {
            phase.applyPhase(variable, values.values(session, variable, rng), rng)
        }
        val preferred = branching.orderValues(variable, phased)
        val replayed = hint?.let { hintedValue(variable, it) }
        val ordered = if (replayed == null) preferred else sequenceOf(replayed) + preferred.filter { it != replayed }
        val alternatives = when (variable) {
            is VarRef.Bool -> ordered.map { value ->
                require(value == 0L || value == 1L) { "Boolean selector produced $value" }
                SearchDecision.Bool(Lit.make(variable.varId, value != 0L))
            }.toList()

            // A probing selector offers nothing once it has refuted every value, so the node is dead. Null
            // would claim every column is fixed and surface the open domains' minima as a model.
            is VarRef.IntVar -> ordered.firstOrNull()?.let { splitIntAlternatives(session, variable, it) }
                ?: emptyList()
        }
        if (replayed != null) alternatives.firstOrNull()?.let(hinted::add)
        if (session.probeCancelled) {
            session.probeCancelled = false
            context.requestCancellationPoll()
        }
        return if (replayed == null) branching.orderAlternatives(variable, alternatives) else alternatives
    }

    private fun preferredIntLiteralPolarity(
        varId: Int,
        isEq: Boolean,
        threshold: Long,
        savedPreferFirst: Boolean,
    ): Boolean {
        val guided = values.guidedIntValueOrNull(varId)
        if (guided != null) return if (isEq) guided == threshold else guided <= threshold
        return phase.preferredIntLiteralPolarity(varId, isEq, threshold, savedPreferFirst, rng)
    }

    private fun fastBoolAlternatives(varId: Int): List<SearchDecision>? {
        if (values !== IndomainMax && values !== IndomainMin && values !== IndomainRandom) return null
        val first = phase.preferredBool(varId, rng) ?: when (values) {
            IndomainMax -> true
            IndomainMin -> false
            else -> rng.nextBoolean()
        }
        return listOf(
            SearchDecision.Bool(Lit.make(varId, first)),
            SearchDecision.Bool(Lit.make(varId, !first)),
        )
    }

    private fun hintedValue(variable: VarRef, point: Sample): Long? = when (variable) {
        is VarRef.Bool -> if (point.boolValue(variable.varId)) 1L else 0L
        is VarRef.IntVar -> point.intValue(variable.varId).takeIf { it in session.intDomain(variable.varId) }
    }

    private fun clearHint() {
        hint = null
        hinted.clear()
    }

    internal fun onBoolVarsGrown(newCount: Int) {
        phase.growBoolVars(newCount)
        if (session.flatBoolPhaseSink != null) session.flatBoolPhaseSink = phase.denseBoolPhase
    }

    internal fun resetForQuery(
        sink: SolveStatsSink?,
        onEvent: ((SearchEvent) -> Unit)?,
        branchObserver: SearchBranchAttemptObserver?,
    ) {
        this.sink = sink
        this.onEvent = onEvent
        this.branchObserver = branchObserver
        nextRootCount = 0L
        restartCount = 0L
        lastBumpedGuardLits = null
        sharedSession = null
        clearHint()
    }

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        branchObserver?.onAttempt(decision, context)
    }

    override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
        branching.onCommit(decision, decisionLevel)
        branchObserver?.onCommit(decision, decisionLevel)
        val (variable, value) = decision.asSelectorDecision(session.numBoolVars) ?: return
        variables.onCommit(variable)
        values.onCommit(variable, value)
        recordCommittedIntLiteral(decision)
        phase.capture(variable, session)
        sink?.search?.observeNode(decisionLevel)
    }

    private tailrec fun VariableSelector.recordDecisionConflict(variable: VarRef, unsat: PropagationResult.Unsat?) {
        when (this) {
            is LastConflict -> {
                rememberConflict(variable)
                base.recordDecisionConflict(variable, unsat)
            }
            is TieredVariableSelector -> {
                if (unsat != null) recordDomWdegConflict(unsat)
                fallback.recordDecisionConflict(variable, unsat)
            }
        }
    }

    override fun onConflict(decision: SearchDecision?) {
        sink?.search?.observeFail()
        // Snapshot the deepest conflict-free prefix once at the peak of a descent rather than on every commit.
        phase.captureTargetIfDeeper(session, session.assignedBoolCount)
        // A prune without a decision, or a refuted hinted decision, shows the replayed point cannot lead further.
        if (decision == null || decision in hinted) clearHint()
        val (variable, value) = decision?.asSelectorDecision(session.numBoolVars) ?: return
        val conflict = nativeConflict()
        if (literalVsids != null) {
            val buffer = checkNotNull(intLitBuffer)
            lastBumpedGuardLits = collectConflictIntLiterals(buffer, conflict, decision)
            val attribution = if (conflict == null) {
                BranchingConflict.Empty
            } else {
                BranchingConflict(conflict.conflictBools, conflict.conflictInts)
            }
            variables.recordDecisionConflict(variable, conflict)
            literalVsids.onConflictWithIntLiterals(variable, attribution, buffer)
        } else if (conflict == null) {
            variables.onConflict(variable)
        } else {
            variables.onConflict(variable, conflict)
        }
        values.onConflict(variable, value)
        phase.onConflictTick()
    }

    fun onCascadeConflict(conflict: PropagationResult.Unsat) {
        sink?.search?.observeFail()
        phase.captureTargetIfDeeper(session, session.assignedBoolCount)
        clearHint()
        if (literalVsids != null) {
            val buffer = checkNotNull(intLitBuffer)
            lastBumpedGuardLits = collectConflictIntLiterals(buffer, conflict, failedDecision = null)
            literalVsids.onConflictWithIntLiterals(
                null, BranchingConflict(conflict.conflictBools, conflict.conflictInts), buffer,
            )
        } else {
            variables.onConflict(null, BranchingConflict(conflict.conflictBools, conflict.conflictInts))
        }
        phase.onConflictTick()
    }

    internal fun attachTo(cp: CpSearchComponent) {
        cp.leafColumns = leafColumns
        if (variables.needsPropagationImplied()) {
            cp.propagationObserver = ::onPropagation
        } else {
            cp.propagationCountObserver = ::onPropagationCount
        }
        cp.cascadeConflictObserver = ::onCascadeConflict
    }

    fun onPropagationCount(count: Int) {
        sink?.search?.observePropagation(count.toLong())
    }

    fun onPropagation(implied: PropagationResult.Implied) {
        variables.onPropagation(implied)
        val deductions = implied.deductions
        val count = implied.numBools + implied.numInts + deductions.intMinKeys.size + deductions.intMaxKeys.size +
            deductions.intHoleVarIds.size + deductions.intSetKeys.size
        sink?.search?.observePropagation(count.toLong())
    }

    override fun onLearnedConflict(conflict: SearchLearnedConflict) {
        sink?.search?.observeLearned(conflict.guardLiterals, conflict.lbd)
        val lits = conflict.guardLiterals
        val alreadyBumped = lits.isEmpty() || lits === lastBumpedGuardLits
        lastBumpedGuardLits = null
        if (alreadyBumped || literalVsids == null) return
        val buffer = checkNotNull(intLitBuffer).apply { clear() }
        val bools = checkNotNull(learnedBoolScratch).apply { clear() }
        val ints = checkNotNull(learnedIntScratch).apply { clear() }
        when (conflict) {
            is LpLearnedConflict -> collectNativeLearnedConflict(lits, conflict.asserting, buffer, bools, ints)
            is ExplainedLearnedConflict -> collectSharedLearnedConflict(lits, conflict.asserting, buffer, bools, ints)
            else -> return
        }
        if (buffer.isEmpty()) return
        literalVsids.onConflictWithIntLiterals(null, BranchingConflict(bools.toIntArray(), ints.toIntArray()), buffer)
    }

    private fun collectNativeLearnedConflict(
        lits: IntArray,
        asserting: Boolean,
        buffer: IntConflictLiteralBuffer,
        bools: IntArrayList,
        ints: IntArrayList,
    ) {
        appendClauseAtomLiterals(buffer, lits, asserting = asserting)
        val numBool = session.numBoolVars
        val atoms = session.explanationState.atoms
        val atomCount = atoms.intVar.size
        for (lit in lits) {
            val v = Lit.variable(lit)
            if (v < numBool) {
                bools.add(v)
            } else {
                val atomId = v - numBool
                if (atomId < atomCount) ints.add(atoms.intVar[atomId])
            }
        }
    }

    private fun collectSharedLearnedConflict(
        lits: IntArray,
        asserting: Boolean,
        buffer: IntConflictLiteralBuffer,
        bools: IntArrayList,
        ints: IntArrayList,
    ) {
        val shared = sharedSession ?: return
        val numBool = session.numBoolVars
        val numInt = session.problem.numIntVars
        for (i in lits.indices) {
            val lit = lits[i]
            val v = Lit.variable(lit)
            if (v < numBool) {
                bools.add(v)
                continue
            }
            val raw = shared.registeredIntegerBound(lit) ?: continue
            val bound = if (asserting && i == 0) raw else raw.complement()
            if (bound.strict || bound.variable !in 0 until numInt) continue
            ints.add(bound.variable)
            if (bound.upper) {
                if (bound.threshold < Long.MAX_VALUE) {
                    buffer.add(bound.variable, isEq = false, threshold = bound.threshold, preferFirst = true)
                }
            } else if (bound.threshold > Long.MIN_VALUE) {
                buffer.add(bound.variable, isEq = false, threshold = bound.threshold - 1L, preferFirst = false)
            }
        }
    }

    private fun recordCommittedIntLiteral(decision: SearchDecision) {
        val vsids = literalVsids ?: return
        when (decision) {
            is SearchDecision.IntAtMost -> if (decision.upper < Long.MAX_VALUE) {
                vsids.onCommitIntLiteral(decision.variable, isEq = false, decision.upper, preferFirst = true)
            }
            is SearchDecision.IntAtLeast -> if (decision.lower > Long.MIN_VALUE) {
                vsids.onCommitIntLiteral(
                    decision.variable,
                    isEq = false,
                    decision.lower - 1L,
                    preferFirst = false,
                )
            }
            is SearchDecision.IntEqual -> vsids.onCommitIntLiteral(
                decision.variable,
                isEq = true,
                decision.value,
                preferFirst = true,
            )
            is SearchDecision.Theory -> (decision.decision as? CpRestrictionDecision.ExcludeValue)?.let {
                vsids.onCommitIntLiteral(it.variable, isEq = true, it.value, preferFirst = false)
            }
            is SearchDecision.Bool -> Unit
        }
    }

    private fun collectConflictIntLiterals(
        buffer: IntConflictLiteralBuffer,
        unsat: PropagationResult.Unsat?,
        failedDecision: SearchDecision?,
    ): IntArray? {
        buffer.clear()
        when (val learned = unsat?.learnedClause) {
            is ConflictAnalyzer.AnalysisResult.Learned -> {
                appendClauseAtomLiterals(buffer, learned.literals, asserting = learned.asserting)
                return learned.literals
            }
            is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> {
                appendClauseAtomLiterals(
                    buffer,
                    learned.fallbackClause.literals,
                    asserting = learned.fallbackClause.asserting,
                )
                return null
            }
            is ConflictAnalyzer.AnalysisResult.LearnedPb -> {
                val source = learned.fallbackClause?.literals ?: learned.literals
                val asserting = learned.fallbackClause?.asserting ?: learned.asserting
                appendClauseAtomLiterals(buffer, source, asserting = asserting)
                return learned.literals
            }
            else -> {
                if (failedDecision != null) appendFailedDecisionLiteral(buffer, failedDecision)
                return null
            }
        }
    }

    private fun appendClauseAtomLiterals(buffer: IntConflictLiteralBuffer, literals: IntArray, asserting: Boolean) {
        val numBool = session.numBoolVars
        val atoms = session.explanationState.atoms
        val atomCount = atoms.intVar.size
        for (i in literals.indices) {
            val lit = literals[i]
            val v = Lit.variable(lit)
            if (v < numBool) continue
            val atomId = v - numBool
            if (atomId >= atomCount) continue
            val intVar = atoms.intVar[atomId]
            val threshold = atoms.threshold[atomId]
            val positive = Lit.isPositive(lit)
            // Index 0 of an asserting clause is forced true upon backjumping; remaining literals were false on
            // the conflict path, so recording their negated polarity saves the active trail phase.
            val effectivePositive = if (asserting && i == 0) positive else !positive
            when (atoms.kind[atomId]) {
                AtomKind.LE -> if (threshold < Long.MAX_VALUE) {
                    buffer.add(intVar, isEq = false, threshold = threshold, preferFirst = effectivePositive)
                }
                AtomKind.GE -> if (threshold > Long.MIN_VALUE) {
                    buffer.add(intVar, isEq = false, threshold = threshold - 1L, preferFirst = !effectivePositive)
                }
                AtomKind.EQ -> buffer.add(intVar, isEq = true, threshold = threshold, preferFirst = effectivePositive)
            }
        }
    }

    private fun appendFailedDecisionLiteral(buffer: IntConflictLiteralBuffer, decision: SearchDecision) {
        // A decision that failed chronologically implies its complement at the parent node.
        when (decision) {
            is SearchDecision.IntAtMost -> if (decision.upper < Long.MAX_VALUE) {
                buffer.add(decision.variable, isEq = false, threshold = decision.upper, preferFirst = false)
            }
            is SearchDecision.IntAtLeast -> if (decision.lower > Long.MIN_VALUE) {
                buffer.add(decision.variable, isEq = false, threshold = decision.lower - 1L, preferFirst = true)
            }
            is SearchDecision.IntEqual -> buffer.add(
                decision.variable,
                isEq = true,
                threshold = decision.value,
                preferFirst = false,
            )
            is SearchDecision.Theory -> (decision.decision as? CpRestrictionDecision.ExcludeValue)?.let {
                buffer.add(it.variable, isEq = true, threshold = it.value, preferFirst = true)
            }
            is SearchDecision.Bool -> Unit
        }
    }

    override fun onRestart(decisions: Long) {
        branching.onRestart()
        variables.onRestart()
        values.onRestart()
        sink?.search?.observeRestart()
        sink?.search?.let { search ->
            if (search.nodeCount >= nextRootCount) {
                search.observeRootFixed(session.fixedVariableCount())
                nextRootCount = search.nodeCount + session.numBoolVars + session.problem.numIntVars
            }
        }
        onEvent?.invoke(SearchEvent.Restart(++restartCount, decisions))
    }

    fun onSolution(sample: Sample) {
        clearHint()
        variables.onSolution(sample)
        values.onSolution(sample)
        phase.onSolution(sample)
    }

    fun importPooledSolution(sample: Sample, guideValues: Boolean = false, replay: Boolean = false) {
        if (guideValues && values is SolutionGuided) values.onSolution(sample)
        if (replay && sample.numBoolVars == session.numBoolVars &&
            sample.numIntVars == session.problem.numIntVars
        ) {
            hint = sample
            hinted.clear()
        }
        phase.onSolution(sample)
    }
}

internal fun isIntLiteralOpen(
    session: PropagationSession,
    varId: Int,
    isEq: Boolean,
    threshold: Long,
): Boolean {
    val domain = session.intDomain(varId)
    if (domain.isFixed) return false
    return if (isEq) {
        threshold in domain
    } else {
        threshold >= domain.min && threshold < domain.max
    }
}

internal fun splitConflictIntLiteral(
    session: PropagationSession,
    varId: Int,
    isEq: Boolean,
    threshold: Long,
    preferFirst: Boolean,
): List<SearchDecision> {
    val domain = session.intDomain(varId)
    check(domain.min < domain.max) { "selector chose fixed integer $varId" }
    if (!isEq) {
        check(threshold >= domain.min && threshold < domain.max) {
            "conflict bound literal $varId <= $threshold is not open in [${domain.min}, ${domain.max}]"
        }
        val lower = SearchDecision.IntAtMost(varId, threshold)
        val upper = SearchDecision.IntAtLeast(varId, threshold + 1L)
        return if (preferFirst) listOf(lower, upper) else listOf(upper, lower)
    }
    check(threshold in domain) {
        "conflict equality literal $varId = $threshold is not open in [${domain.min}, ${domain.max}]"
    }
    val eqDecision: SearchDecision
    val neqDecision: SearchDecision
    when (threshold) {
        domain.min -> {
            eqDecision = SearchDecision.IntAtMost(varId, threshold)
            neqDecision = SearchDecision.IntAtLeast(varId, threshold + 1L)
        }
        domain.max -> {
            eqDecision = SearchDecision.IntAtLeast(varId, threshold)
            neqDecision = SearchDecision.IntAtMost(varId, threshold - 1L)
        }
        else -> {
            eqDecision = SearchDecision.IntEqual(varId, threshold)
            neqDecision = SearchDecision.Theory(CpRestrictionDecision.ExcludeValue(varId, threshold))
        }
    }
    return if (preferFirst) listOf(eqDecision, neqDecision) else listOf(neqDecision, eqDecision)
}

@InternalKlauseApi
fun splitIntAlternatives(
    session: PropagationSession,
    variable: VarRef.IntVar,
    preferred: Long,
): List<SearchDecision> {
    val domain = session.intDomain(variable.varId)
    check(domain.min < domain.max) { "selector chose fixed integer ${variable.varId}" }
    val split = when {
        (domain.spanOrNull() == null) && preferred > domain.min && preferred < domain.max -> preferred
        (domain.spanOrNull() == null) -> boundsMidpoint(domain)
        preferred >= domain.max -> domain.max - 1
        else -> maxOf(preferred, domain.min)
    }
    val lower = SearchDecision.IntAtMost(variable.varId, split)
    val upper = SearchDecision.IntAtLeast(variable.varId, split + 1)
    return if (preferred <= split) listOf(lower, upper) else listOf(upper, lower)
}

// Search-only branch guidance layered over the configured selectors.
@InternalKlauseApi
interface BacktrackBranching {
    fun onBranch(variable: VarRef) {}

    fun onCommit(decision: SearchDecision, depth: Int) {}

    fun onRestart() {}

    fun pick(session: PropagationSession): VarRef? = null

    fun refineVariable(session: PropagationSession, baseline: VarRef): VarRef = baseline

    fun orderValues(variable: VarRef, values: Sequence<Long>): Sequence<Long> = values

    fun orderAlternatives(variable: VarRef, alternatives: List<SearchDecision>): List<SearchDecision> = alternatives

    @InternalKlauseApi
    data object Selectors : BacktrackBranching
}

private fun SearchDecision.asSelectorDecision(numBoolVars: Int): Pair<VarRef, Long>? = when (this) {
    is SearchDecision.Bool -> {
        val varId = literal ushr 1
        if (varId in 0 until numBoolVars) VarRef.Bool(varId) to if (literal and 1 == 0) 1L else 0L else null
    }
    is SearchDecision.IntAtMost -> VarRef.IntVar(variable) to upper
    is SearchDecision.IntAtLeast -> VarRef.IntVar(variable) to lower
    is SearchDecision.IntEqual -> VarRef.IntVar(variable) to value
    is SearchDecision.Theory -> (decision as? CpRestrictionDecision.ExcludeValue)?.let {
        VarRef.IntVar(it.variable) to it.value
    }
}
