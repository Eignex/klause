package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.solver.search.BooleanRegionResult
import com.eignex.klause.solver.search.BooleanRegionSearch
import com.eignex.klause.solver.search.BooleanRegionState
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.ClauseWatchHost
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.SearchConflictAnalyzer
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchLearning
import com.eignex.klause.solver.search.SearchTrail
import com.eignex.klause.solver.search.TrailUnassignListener
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.Vsids
import com.eignex.klause.solver.search.WatchedClauseStore
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.UNASSIGNED
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import kotlin.random.Random

// The formula owns its encoding, phase order and witness tracker. Every learned clause
// is expressed over formula nodes so its reasons can be traced to source assumptions.
@Suppress("TooManyFunctions")
internal class PolynomialBooleanPropagation(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    private val arithmetic: PolynomialArithmetic,
    private val trackWitnesses: Boolean = false,
    override val assumptions: IntArray = EMPTY_INT_ARRAY,
    private val onBacktrack: ((Int) -> Unit)? = null,
) : BooleanRegionState {
    private val trail = SearchTrail()
    private val baseClauses = WatchedClauseStore(
        initialClauses = nodes.size * 2,
        initialLiterals = nodes.size * 4,
        denseLiteralCapacity = nodes.size * 2,
    )
    private val learning = SearchLearning(
        SearchLearnedDbParams(
            maxClauses = QFNRA_CDCL_LEARNED_LIMIT,
            glueLbd = QFNRA_CDCL_GLUE_LBD,
        ),
        chargeWork = { arithmetic.step() },
    )
    private val analyzer = SearchConflictAnalyzer { arithmetic.step() }
    private val restart = EmaSearchRestart().apply { beginRun() }

    private val savedPhase = IntArray(nodes.size) { FALSE }
    private val reasonKind = ByteArray(nodes.size)
    private val reasonClause = IntArray(nodes.size) { NO_REASON }
    private var baseQhead = 0
    private var pendingConflictKind = REASON_NONE
    private var pendingConflictClause = NO_CONFLICT

    // Leaves laid out with Boolean leaves in [0, boolLeafCount) and atom leaves in [boolLeafCount, leaves.size).
    private val leaves = IntArrayList()
    private var boolLeafCount = 0
    private val nodeToLeaf = IntArray(nodes.size) { -1 }
    private var vsids: Vsids? = null
    private val vsidsRng = Random(0)
    private var boolScanCursor = 0
    private var atomScanCursor = 0
    private var conflicts = 0L

    // Positive stamps mark even literals (and polarity-agnostic visits); negative stamps mark odd literals.
    private val dedupSeen = IntArray(nodes.size)
    private var dedupStamp = 0
    private val dedupScratch = IntArrayList()
    private val conflictLeafScratch = IntArrayList()
    private var conflictBumpStamp = 0
    private var witnesses: PolynomialBooleanWitness? = null
    private var assumptionConflict: IntArray = EMPTY_INT_ARRAY

    private val baseWatchHost = object : ClauseWatchHost {
        override fun truth(literal: Int): Boolean? {
            arithmetic.step()
            return literalTruth(literal)
        }

        override fun levelOf(literal: Int): Int = trail.levelOf(literal)

        override fun implied(clause: Int, literal: Int): ComponentResult {
            assignInternal(literal ushr 1, literalValue(literal), REASON_BASE, clause)
            return ComponentResult.Consistent
        }

        override fun conflicted(clause: Int): ComponentResult {
            pendingConflictKind = REASON_BASE
            pendingConflictClause = clause
            return CONFLICT_SENTINEL
        }
    }

    // FlatLearnedClauseStore meters each watch visit and literal read through chargeWork.
    private val learnedWatchHost = object : ClauseWatchHost {
        override fun truth(literal: Int): Boolean? = literalTruth(literal)

        override fun levelOf(literal: Int): Int = trail.levelOf(literal)

        override fun implied(clause: Int, literal: Int): ComponentResult {
            learning.implied(clause, literal)
            assignInternal(literal ushr 1, literalValue(literal), REASON_LEARNED, clause)
            return ComponentResult.Consistent
        }

        override fun conflicted(clause: Int): ComponentResult {
            pendingConflictKind = REASON_LEARNED
            pendingConflictClause = clause
            return CONFLICT_SENTINEL
        }
    }

    private val leafBranchingState = object : BranchingState {
        override val numBoolVars: Int get() = leaves.size
        override val numIntVars: Int get() = 0
        override fun needsBoolDecision(variable: Int): Boolean = trail.rawBoolValue(leaves[variable]) == UNASSIGNED
        override fun needsIntDecision(variable: Int): Boolean = false
    }

    private val unassignListener = TrailUnassignListener { variable, value ->
        arithmetic.step()
        savedPhase[variable] = if (value) TRUE else FALSE
        if (reasonKind[variable] == REASON_LEARNED) learning.unassigned(variable)
        reasonKind[variable] = REASON_NONE
        reasonClause[variable] = NO_REASON
        witnesses?.changed(variable)
        if (nodes[variable] is FormulaNode.Atom) numericChanges++
        val leafIdx = nodeToLeaf[variable]
        if (leafIdx >= 0) {
            vsids?.onUnassign(VarRef.Bool(leafIdx))
            if (leafIdx < boolLeafCount) {
                if (leafIdx < boolScanCursor) boolScanCursor = leafIdx
            } else {
                val atomOffset = leafIdx - boolLeafCount
                if (atomOffset < atomScanCursor) atomScanCursor = atomOffset
            }
        }
    }

    val trailSize: Int get() = trail.booleanCount
    override val currentLevel: Int get() = trail.decisionLevel
    val conflictAssumptionIndices: IntArray get() = assumptionConflict
    var numericChanges: Long = 0
        private set

    fun value(index: Int): Int = trail.rawBoolValue(index)

    fun decisionLevel(index: Int): Int = trail.levelOf(index shl 1)

    fun trailAt(position: Int): Int = trail.boolTrail[position] ushr 1

    fun witnessed(index: Int): Boolean = checkNotNull(witnesses).witnessed(index)

    fun initialize(): Boolean {
        if (trackWitnesses) buildWitnessTracker()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.BooleanVariable) registerLeaf(index)
        }
        boolLeafCount = leaves.size
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.Atom) registerLeaf(index)
        }
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (!encodeNode(index, node)) return false
        }
        return assign(root, TRUE)
    }

    // Constant predicates have the same truth at every point.
    fun assignConstantAtoms(atoms: List<PolynomialAtom>): Boolean {
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val atom = atoms[node.atom]
            if (atom.polynomial.mainVariable != null) continue
            val sign = atom.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
            if (!assign(index, if (atom.holds(sign)) TRUE else FALSE)) return false
        }
        return true
    }

    // The atoms with a value, each stated so that it holds.
    fun assignedAtoms(atoms: List<PolynomialAtom>): List<PolynomialAtom> {
        val result = ArrayList<PolynomialAtom>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val value = trail.rawBoolValue(index)
            if (value == UNASSIGNED) continue
            val atom = atoms[node.atom]
            result.add(if (value == TRUE) atom else atom.complemented())
        }
        return result
    }

    fun assign(index: Int, value: Int): Boolean {
        arithmetic.step()
        val current = trail.rawBoolValue(index)
        if (current != UNASSIGNED) return current == value
        assignInternal(index, value, REASON_NONE, NO_REASON)
        return true
    }

    override fun propagate(): Boolean {
        pendingConflictKind = REASON_NONE
        pendingConflictClause = NO_CONFLICT
        while (true) {
            while (baseQhead < trail.booleanCount) {
                arithmetic.step()
                val falsified = trail.boolTrail[baseQhead++] xor 1
                val result = baseClauses.propagate(falsified, baseWatchHost)
                if (result !is ComponentResult.Consistent) {
                    baseQhead--
                    return false
                }
            }
            val beforeLearned = trail.booleanCount
            val learnedResult = learning.propagate(learnedWatchHost, trail)
            if (learnedResult !is ComponentResult.Consistent) return false
            if (trail.booleanCount == beforeLearned) return true
        }
    }

    override fun learnConflict(): Boolean {
        if (currentLevel == 0) return false
        val clauseId = pendingConflictClause
        check(clauseId >= 0)
        val conflictLiterals = if (pendingConflictKind == REASON_LEARNED) {
            learning.explanationOf(clauseId).literals
        } else {
            baseClauses.explanationOf(clauseId).literals
        }
        return analyzeConflictLiterals(conflictLiterals)
    }

    // Adds a permanent clause falsified under the current trail (e.g. a region blocking cube or numeric core)
    // and resolves it via CDCL backjumping. Returns false when the remaining search space is exhausted.
    fun addExternalConflict(rawLits: IntArray): Boolean {
        val stamp = nextDedupStamp()
        dedupScratch.clear()
        for (i in rawLits.indices) {
            arithmetic.step()
            val lit = rawLits[i]
            val v = lit ushr 1
            if (trail.levelOf(lit) == 0 && isFalse(lit)) continue
            if (dedupSeen[v] == stamp) continue
            dedupSeen[v] = stamp
            dedupScratch.add(lit)
        }
        val count = dedupScratch.size
        if (count == 0) return false
        if (count == 1) {
            val unitLit = dedupScratch[0]
            recordConflictAndBump(intArrayOf(unitLit), lbd = 1)
            backtrackTo(0)
            if (isFalse(unitLit)) return false
            if (!isTrue(unitLit)) assignInternal(unitLit ushr 1, literalValue(unitLit), REASON_NONE, NO_REASON)
            return true
        }
        val clause = dedupScratch.toIntArray()
        var firstLevel = -1
        var secondLevel = -1
        for (i in clause.indices) {
            arithmetic.step()
            val level = trail.levelOf(clause[i])
            if (level > firstLevel) {
                secondLevel = firstLevel
                firstLevel = level
            } else if (level > secondLevel) {
                secondLevel = level
            }
        }
        if (firstLevel <= 0) return false
        if (firstLevel > secondLevel) {
            recordConflictAndBump(clause, lbd = countDistinctLevels(clause))
            backtrackTo(secondLevel)
            val result = learning.addLemma(clause, learnedWatchHost)
            return result is ComponentResult.Consistent
        }
        if (currentLevel > firstLevel) backtrackTo(firstLevel)
        // Retain the external blocking/theory lemma permanently even when learned clauses are later reduced.
        learning.addLemma(clause, learnedWatchHost)
        return analyzeConflictLiterals(clause)
    }

    override fun chargeDecision() {
        arithmetic.step()
    }

    override fun witnessed(): Boolean = trackWitnesses && witnessed(root)

    override fun restartDue(): Boolean = restart.shouldRestart(0L)

    override fun restartAtRoot() {
        backtrackTo(0)
        restart.onRestart()
        learning.onRestart(
            cancelled = { arithmetic.execution.stopped },
            charge = { arithmetic.step() },
        )
    }

    override fun truth(literal: Int): Int {
        val v = trail.rawBoolValue(literal ushr 1)
        return when {
            v < 0 -> BooleanRegionState.TRUTH_UNASSIGNED
            v == ((literal and 1) xor 1) -> BooleanRegionState.TRUTH_TRUE
            else -> BooleanRegionState.TRUTH_FALSE
        }
    }

    override fun recordAssumptionConflict(literal: Int) {
        assumptionConflict = computeAssumptionConflict(literal, currentLevel)
    }

    override fun chooseLiteral(): Int {
        val leaf = pickUnassignedLeaf()
        return if (leaf < 0) BooleanRegionState.NO_LITERAL else lit(leaf, savedPhase[leaf])
    }

    override fun enter(literal: Int, implied: Boolean) {
        enterLevel(SearchDecision.Bool(literal))
        if (!implied) assignInternal(literal ushr 1, literalValue(literal), REASON_NONE, NO_REASON)
    }

    fun solveBoolean(): Boolean = initialize() && search() == BooleanRegionResult.Witness

    fun search(assumptionsOnly: Boolean = false): BooleanRegionResult =
        checkNotNull(BooleanRegionSearch(this, assumptionsOnly).drive())

    // Traces a subset of assigned nodes back through reason clauses to the assumption indices that forced them.
    fun assumptionCoreForNodes(coreNodes: IntArray): IntArray {
        if (assumptions.isEmpty() || currentLevel == 0) return EMPTY_INT_ARRAY
        val stamp = nextDedupStamp()
        val result = IntArrayList()
        for (i in coreNodes.indices) {
            arithmetic.step()
            val node = coreNodes[i]
            if (trail.levelOf(node shl 1) > 0) dedupSeen[node] = stamp
        }
        collectAssumptionReasons(stamp, result)
        return result.toIntArray()
    }

    fun backtrackTo(targetLevel: Int) {
        if (targetLevel >= currentLevel) return
        trail.retractTo(targetLevel, unassignListener)
        val mark = trail.booleanCount
        learning.onRetraction(mark, trail.decisionLevel)
        baseQhead = mark
        onBacktrack?.invoke(mark)
    }

    private fun analyzeConflictLiterals(rawConflict: IntArray): Boolean {
        if (currentLevel == 0) return false
        conflictBumpStamp = nextDedupStamp()
        conflictLeafScratch.clear()
        collectConflictLeaves(rawConflict)
        val outcome = analyzer.analyze(rawConflict, trail, bindingTop = 0, reasonOf = ::reasonForAnalysis)
        val asserting = when (outcome) {
            is SearchConflictAnalyzer.Outcome.Asserting -> outcome
            SearchConflictAnalyzer.Outcome.Invalid,
            SearchConflictAnalyzer.Outcome.Exhausted,
            is SearchConflictAnalyzer.Outcome.Unasserting,
            -> return false
        }
        val clause = asserting.clause
        collectConflictLeaves(clause)
        val lbd = asserting.levels.size
        conflicts++
        flushConflictBumps()
        restart.recordConflict(lbd = lbd, trailSize = trail.booleanCount)
        backtrackTo(asserting.backjump)
        if (clause.size == 1) {
            val uipLit = clause[0]
            if (isFalse(uipLit)) return false
            if (!isTrue(uipLit)) assignInternal(uipLit ushr 1, literalValue(uipLit), REASON_NONE, NO_REASON)
            return true
        }
        val learnedLbd = learning.learn(clause, learnedWatchHost)
        if (learnedLbd < 0) {
            val recheck = learning.addLemma(clause, learnedWatchHost)
            if (recheck !is ComponentResult.Consistent) return false
        }
        return true
    }

    private fun reasonForAnalysis(variable: Int, implied: Int): SearchExplanation? {
        arithmetic.step()
        val explanation = when (reasonKind[variable]) {
            REASON_BASE -> baseClauses.explanationOf(reasonClause[variable])
            REASON_LEARNED -> {
                learning.onReasonUsed(variable, learnedWatchHost)
                learning.explanationOf(reasonClause[variable])
            }
            else -> return null
        }
        collectConflictLeaves(explanation.literals)
        return explanation
    }

    private fun collectConflictLeaves(literals: IntArray) {
        val stamp = conflictBumpStamp
        for (i in literals.indices) {
            arithmetic.step()
            val v = literals[i] ushr 1
            if (dedupSeen[v] == stamp) continue
            dedupSeen[v] = stamp
            val leafIdx = nodeToLeaf[v]
            if (leafIdx >= 0) conflictLeafScratch.add(leafIdx)
        }
    }

    private fun recordConflictAndBump(literals: IntArray, lbd: Int) {
        conflicts++
        conflictBumpStamp = nextDedupStamp()
        conflictLeafScratch.clear()
        collectConflictLeaves(literals)
        flushConflictBumps()
        restart.recordConflict(lbd = lbd, trailSize = trail.booleanCount)
    }

    private fun flushConflictBumps() {
        val heuristic = ensureVsids() ?: return
        val bumped = if (conflictLeafScratch.size > 0) {
            BranchingConflict(conflictLeafScratch.toIntArray())
        } else {
            BranchingConflict.Empty
        }
        heuristic.onConflict(null, bumped)
    }

    private fun ensureVsids(): Vsids? {
        if (leaves.size == 0) return null
        vsids?.let { return it }
        val heuristic = Vsids.tiered(boolLeafCount)
        // Size the internal heaps once against an empty-need state so the first conflict's bumps are retained.
        val sizingState = object : BranchingState {
            override val numBoolVars: Int get() = leaves.size
            override val numIntVars: Int get() = 0
            override fun needsBoolDecision(variable: Int): Boolean = false
            override fun needsIntDecision(variable: Int): Boolean = false
        }
        heuristic.pick(sizingState, vsidsRng)
        vsids = heuristic
        return heuristic
    }

    // Decide Boolean leaves ahead of numeric atoms so satisfied guard branches avoid spurious partial checks.
    // Before the first conflict all VSIDS activities are equal, so source-order scanning avoids heap work.
    private fun pickUnassignedLeaf(): Int {
        if (leaves.size == 0) return -1
        if (conflicts == 0L) {
            while (boolScanCursor < boolLeafCount) {
                arithmetic.step()
                val node = leaves[boolScanCursor++]
                if (trail.rawBoolValue(node) == UNASSIGNED) return node
            }
            val atomCount = leaves.size - boolLeafCount
            while (atomScanCursor < atomCount) {
                arithmetic.step()
                val node = leaves[boolLeafCount + atomScanCursor++]
                if (trail.rawBoolValue(node) == UNASSIGNED) return node
            }
            return -1
        }
        val heuristic = ensureVsids() ?: return -1
        val picked = heuristic.pick(leafBranchingState, vsidsRng) as? VarRef.Bool ?: return -1
        return leaves[picked.varId]
    }

    private fun enterLevel(decision: SearchDecision) {
        trail.enter(decision)
        learning.onEnterLevel()
    }

    private fun assignInternal(node: Int, value: Int, kind: Byte, clauseId: Int) {
        trail.assignBool(node, value, source = null, atoms = null)
        reasonKind[node] = kind
        reasonClause[node] = clauseId
        savedPhase[node] = value
        witnesses?.changed(node)
        if (nodes[node] is FormulaNode.Atom) numericChanges++
    }

    private fun computeAssumptionConflict(falsifiedAssumption: Int, assumptionIndex: Int): IntArray {
        val stamp = nextDedupStamp()
        val result = IntArrayList()
        result.add(assumptionIndex)
        val node = falsifiedAssumption ushr 1
        if (trail.levelOf(falsifiedAssumption) > 0 && currentLevel > 0) {
            dedupSeen[node] = stamp
            collectAssumptionReasons(stamp, result)
        }
        return result.toIntArray()
    }

    private fun collectAssumptionReasons(stamp: Int, result: IntArrayList) {
        val levelOneStart = trail.levelStart(1)
        for (pos in trail.booleanCount - 1 downTo levelOneStart) {
            arithmetic.step()
            val node = trail.boolTrail[pos] ushr 1
            if (dedupSeen[node] != stamp) continue
            val kind = reasonKind[node]
            if (kind == REASON_NONE) {
                val lvl = trail.levelOf(node shl 1)
                if (lvl in 1..assumptions.size) result.add(lvl - 1)
            } else {
                val lits = if (kind == REASON_LEARNED) {
                    learning.explanationOf(reasonClause[node]).literals
                } else {
                    baseClauses.explanationOf(reasonClause[node]).literals
                }
                for (i in lits.indices) {
                    arithmetic.step()
                    val v = lits[i] ushr 1
                    if (trail.levelOf(v shl 1) > 0) dedupSeen[v] = stamp
                }
            }
        }
    }

    private fun countDistinctLevels(clause: IntArray): Int {
        val levels = IntHashSet(clause.size)
        for (i in clause.indices) {
            arithmetic.step()
            levels.add(trail.levelOf(clause[i]))
        }
        return levels.size
    }

    private fun encodeNode(index: Int, node: FormulaNode): Boolean = when (node) {
        is FormulaNode.Constant -> assign(index, if (node.value) TRUE else FALSE)
        is FormulaNode.BooleanVariable, is FormulaNode.Atom -> true
        is FormulaNode.Not -> {
            addBaseClause(intArrayOf(lit(index, TRUE), lit(node.child, TRUE))) &&
                addBaseClause(intArrayOf(lit(index, FALSE), lit(node.child, FALSE)))
        }
        is FormulaNode.Junction -> encodeJunction(index, node)
    }

    private fun encodeJunction(index: Int, node: FormulaNode.Junction): Boolean {
        val decisive = if (node.conjunction) FALSE else TRUE
        val identity = TRUE - decisive
        val children = node.children
        if (children.isEmpty()) return assign(index, identity)
        val stamp = nextDedupStamp()
        dedupScratch.clear()
        for (i in children.indices) {
            arithmetic.step()
            val child = children[i]
            if (dedupSeen[child] == stamp) continue
            dedupSeen[child] = stamp
            dedupScratch.add(child)
        }
        val uniqueCount = dedupScratch.size
        val longClause = IntArray(uniqueCount + 1)
        longClause[0] = lit(index, identity)
        for (i in 0 until uniqueCount) {
            arithmetic.step()
            longClause[i + 1] = lit(dedupScratch[i], decisive)
        }
        for (i in 0 until uniqueCount) {
            arithmetic.step()
            val child = longClause[i + 1] ushr 1
            if (!addBaseClause(intArrayOf(lit(index, decisive), lit(child, identity)))) return false
        }
        return addBaseClause(longClause)
    }

    private fun addBaseClause(raw: IntArray): Boolean {
        val stamp = nextDedupStamp()
        dedupScratch.clear()
        for (i in raw.indices) {
            arithmetic.step()
            val l = raw[i]
            val v = l ushr 1
            val signedStamp = if ((l and 1) == 0) stamp else -stamp
            val seen = dedupSeen[v]
            if (seen == signedStamp) continue
            if (seen == -signedStamp) return true
            dedupSeen[v] = signedStamp
            dedupScratch.add(l)
        }
        return when (dedupScratch.size) {
            0 -> false
            1 -> assign(dedupScratch[0] ushr 1, literalValue(dedupScratch[0]))
            else -> {
                val id = baseClauses.add(dedupScratch.toIntArray())
                baseClauses.attach(id, baseWatchHost) is ComponentResult.Consistent
            }
        }
    }

    private fun registerLeaf(index: Int) {
        nodeToLeaf[index] = leaves.size
        leaves.add(index)
    }

    private fun buildWitnessTracker() {
        val parentOffsets = IntArray(nodes.size + 1)
        for ((_, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> parentOffsets[node.child + 1]++
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    parentOffsets[child + 1]++
                }
                else -> Unit
            }
        }
        for (i in 1..nodes.size) {
            arithmetic.step()
            parentOffsets[i] += parentOffsets[i - 1]
        }
        val parentTargets = IntArray(parentOffsets[nodes.size])
        val cursor = parentOffsets.copyOf(nodes.size)
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> parentTargets[cursor[node.child]++] = index
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    parentTargets[cursor[child]++] = index
                }
                else -> Unit
            }
        }
        witnesses = PolynomialBooleanWitness(nodes, trail, parentOffsets, parentTargets, arithmetic)
    }

    private fun nextDedupStamp(): Int {
        if (dedupStamp == Int.MAX_VALUE) {
            dedupSeen.fill(0)
            dedupStamp = 0
        }
        return ++dedupStamp
    }

    private fun literalTruth(literal: Int): Boolean? {
        val v = trail.rawBoolValue(literal ushr 1)
        return if (v < 0) null else v == ((literal and 1) xor 1)
    }

    private fun isTrue(literal: Int): Boolean = trail.rawBoolValue(literal ushr 1) == ((literal and 1) xor 1)

    private fun isFalse(literal: Int): Boolean = trail.rawBoolValue(literal ushr 1) == (literal and 1)

    companion object {
        private const val NO_CONFLICT: Int = -1
        private const val NO_REASON: Int = -1
        private const val REASON_NONE: Byte = 0
        private const val REASON_BASE: Byte = 1
        private const val REASON_LEARNED: Byte = 2
        private val EMPTY_INT_ARRAY = IntArray(0)
        private val CONFLICT_SENTINEL = ComponentResult.Conflict(SearchExplanation(EMPTY_INT_ARRAY))

        // Shared search literal encoding: even is TRUE (1), odd is FALSE (0).
        fun lit(node: Int, value: Int): Int = (node shl 1) or (value xor 1)

        private fun literalValue(literal: Int): Int = (literal and 1) xor 1
    }
}
