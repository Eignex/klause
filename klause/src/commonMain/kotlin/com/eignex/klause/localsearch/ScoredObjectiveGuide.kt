package com.eignex.klause.localsearch

import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Captured candidates hold one assignment copy each, so a batch stays small whatever the objective would accept.
private const val MAX_BATCH = 64

// Move scoring for one live state under a caller's objective. Its scores only guide the walk: an incumbent is
// valued by ObjectiveScorer.incumbentScore. A non-finite score reads as positive infinity, so the walk may stand
// on such a point but prefers any finite neighbour.
internal class ScoredObjectiveGuide(
    private val state: LocalSearchState,
    private val scorer: ObjectiveScorer,
) : IncrementalObjective {
    private val batchLimit = minOf(scorer.batchLimit, MAX_BATCH)

    // Searched Boolean variables whose flips can change the score.
    val boolVars: IntArray

    // Searched integer variables whose steps can change the score.
    val intVars: IntArray

    init {
        val bools = IntArrayList()
        val ints = IntArrayList()
        val support = scorer.support
        if (support == null) collectSearched(bools, ints) else collectSupport(support, bools, ints)
        boolVars = bools.toIntArray()
        intVars = ints.toIntArray()
    }

    private var score = Double.POSITIVE_INFINITY
    private var scoreRevision = -1L

    // Score change of every candidate of the current assignment graded so far.
    private val deltas = LinkedHashMap<Move, Double>()

    // Without shaping the feasibility fight ignores the objective, so an infeasible point is never scored.
    private val muted: Boolean get() = state.cost != 0L && state.shaping.shapingLambda == 0.0
    private var probeMuted = false

    private var refusedRevision = -1L
    private var refusedScore = Double.POSITIVE_INFINITY
    private var refusedSample: Sample? = null

    // Score a reported point must beat.
    var incumbentScore: Double = Double.POSITIVE_INFINITY

    override fun evaluate(sample: Sample): Double = scorer.guideScore(sample)

    override fun evaluate(assignment: Assignment): Double =
        if (assignment === state.assignment && scoreRevision == state.assignmentRevision) score
        else scorer.guideScore(assignment)

    // Score of the committed assignment, evaluated once per assignment.
    fun currentScore(): Double {
        if (scoreRevision != state.assignmentRevision) {
            deltas.clear()
            score = scorer.guideScore(state.assignment)
            scoreRevision = state.assignmentRevision
        }
        return score
    }

    override fun deltaIfApplied(assignment: Assignment, move: Move): Double {
        if (muted) return 0.0
        currentScore()
        deltas[move]?.let { return it }
        val incremental = scorer.incremental ?: return state.evaluateMove(move, this).objectiveDelta
        val delta = incremental.deltaIfApplied(assignment, move)
        return (if (delta.isNaN()) Double.POSITIVE_INFINITY else delta).also { deltas[move] = it }
    }

    // Opens a probe on the committed assignment.
    fun beginProbe() {
        probeMuted = muted
        if (!probeMuted) currentScore()
    }

    // Score change of move, which the open probe has applied.
    fun probedDelta(move: Move): Double {
        if (probeMuted) return 0.0
        return deltas.getOrPut(move) {
            state.probe.pollScoring()
            difference(scorer.guideScore(state.assignment))
        }
    }

    // Scores the candidates offerAll offers in batches, leaving their changes for the scan that follows. With
    // feasibleOnly a candidate that breaks a constraint is left unscored. Does nothing for an objective without
    // batch scoring.
    fun prefetch(feasibleOnly: Boolean, offerAll: (offer: (Move) -> Unit) -> Unit) {
        if (batchLimit == 0) return
        currentScore()
        val pending = LinkedHashMap<Move, Sample>()
        offerAll { move ->
            if (move !in deltas && move !in pending) {
                neighbour(move, feasibleOnly)?.let { pending[move] = it }
                if (pending.size == batchLimit) flush(pending)
            }
        }
        if (pending.isNotEmpty()) flush(pending)
    }

    private fun flush(pending: LinkedHashMap<Move, Sample>) {
        state.probe.pollScoring()
        val scores = scorer.guideScores(pending.values.toList())
        var next = 0
        for (move in pending.keys) deltas[move] = difference(scores[next++])
        pending.clear()
    }

    // Whether move improves under the scalar score; a batch score can differ in its last bits, which would let
    // strict descent circle a plateau.
    fun confirms(move: Move): Boolean {
        if (batchLimit == 0) return true
        deltas.remove(move)
        return state.evaluateMove(move, this).objectiveDelta < 0.0
    }

    // The best graded neighbour that would become an incumbent, or null. Strict descent settles on a refused
    // optimum without visiting the reportable points beside it.
    fun admittedNeighbour(): Move? {
        if (!scorer.selects) return null
        val current = currentScore()
        val improving = deltas.entries.filter { current + it.value < incumbentScore }
            .sortedBy { it.value }.map { it.key }
        return improving.firstOrNull { move ->
            val sample = neighbour(move, feasibleOnly = true)
            val value = sample?.let(scorer::incumbentScore)
            value != null && value < incumbentScore
        }
    }

    private fun neighbour(move: Move, feasibleOnly: Boolean): Sample? {
        var sample: Sample? = null
        state.evaluateMove(move, capture = {
            if (!feasibleOnly || (state.cost == 0L && state.intValuesInDomain())) sample = state.assignment.snapshot()
        })
        return sample
    }

    // Whether the committed assignment is already known not to improve on the incumbent.
    fun isRefused(): Boolean = refusedRevision == state.assignmentRevision

    // Records that the committed assignment, completed as sample, cannot be reported.
    fun refuse(sample: Sample, guideScore: Double) {
        refusedRevision = state.assignmentRevision
        if (guideScore < refusedScore) {
            refusedScore = guideScore
            refusedSample = sample
        }
    }

    // The best refused point when it scores below the incumbent.
    fun refusedAnchor(): Sample? = refusedSample.takeIf { refusedScore < incumbentScore }

    private fun difference(neighbour: Double): Double =
        if (neighbour == score) 0.0 else neighbour - score

    private fun collectSearched(bools: IntArrayList, ints: IntArrayList) {
        val net = state.invariants
        for (b in 0 until state.problem.numBoolVars) if (net?.isDefinedBool(b) != true) bools.add(b)
        for (v in state.rootDomains.indices) if (net?.isDefinedInt(v) != true) ints.add(v)
    }

    // A maintained output moves only through its inputs, so the search variables of its definition stand in for it.
    private fun collectSupport(support: ObjectiveSupport, bools: IntArrayList, ints: IntArrayList) {
        val net = state.invariants
        val seenBools = IntHashSet()
        val seenInts = IntHashSet()
        val pending = ArrayDeque<DefinitionalSweep.SweepNode>()
        fun visitBool(b: Int) {
            require(b in 0 until state.problem.numBoolVars) { "objective support names unknown Boolean variable $b" }
            if (!seenBools.add(b)) return
            if (net?.isDefinedBool(b) == true) pending.addLast(net.node(net.boolWriter(b))) else bools.add(b)
        }
        fun visitInt(v: Int) {
            require(v in state.rootDomains.indices) { "objective support names unknown integer variable $v" }
            if (!seenInts.add(v)) return
            if (net?.isDefinedInt(v) == true) pending.addLast(net.node(net.intWriter(v))) else ints.add(v)
        }
        support.boolIds.forEach(::visitBool)
        support.intIds.forEach(::visitInt)
        while (pending.isNotEmpty()) {
            val node = pending.removeFirst()
            node.boolInputs.forEach(::visitBool)
            node.intInputs.forEach(::visitInt)
        }
    }
}
