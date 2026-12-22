package com.eignex.klause.localsearch

import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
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

    // Real variables whose values the score can depend on, leaving out those a definition computes from others.
    val realVars: IntArray

    init {
        val bools = IntArrayList()
        val ints = IntArrayList()
        val reals = IntArrayList()
        val support = scorer.support
        if (support == null) collectSearched(bools, ints, reals) else collectSupport(support, bools, ints, reals)
        boolVars = bools.toIntArray()
        intVars = ints.toIntArray()
        realVars = reals.toIntArray()
    }

    // Moves along the real columns, prepared when a walk first asks for them.
    val realMoves: RealMoves by lazy(LazyThreadSafetyMode.NONE) { RealMoves(state, realVars) }

    // The real columns whose values a completion keeps, or null when the control stops their preparation. A completion
    // runs outside a pick, so the preparation polls and charges the control it is given.
    fun heldReals(cancellation: ExecutionControl): IntArray? =
        state.probe.scoringUnder(cancellation) { realMoves.heldReals() }

    private var score = Double.POSITIVE_INFINITY
    private var scoreRevision = -1L

    // Score changes known for candidates of the current assignment.
    private val deltas = MoveDeltas()

    // Entries of the captured candidates a batch call has yet to score.
    private val pending = IntArrayList()

    // Without shaping the feasibility fight ignores the objective, so an infeasible point is never scored.
    private val muted: Boolean get() = state.cost != 0L && state.shaping.shapingLambda == 0.0
    private var probeMuted = false

    private var refusedRevision = -1L
    private var refusedScore = Double.POSITIVE_INFINITY
    private var refusedSample: Sample? = null

    // Score a reported point must beat.
    var incumbentScore: ObjectiveScore = ObjectiveScore.NONE
        private set

    // What this guide scores the incumbent, the value a graded neighbour is ranked against.
    var incumbentGuide: Double = Double.POSITIVE_INFINITY
        private set

    // An exact score need not agree with the binary64 one that guides the walk, so the incumbent is graded by both. An
    // incumbent the walk stands on ties with itself and needs no second exact score.
    fun holdIncumbent(sample: Sample, score: ObjectiveScore, committed: Boolean = false) {
        incumbentScore = score
        incumbentGuide = if (scorer.exact) scorer.guideScore(sample) else score.value
        if (scorer.exact && committed) refusedRevision = state.assignmentRevision
    }

    // Whether the committed assignment, graded as this score, is worth completing as the next incumbent. Points tied
    // with the incumbent in binary64 can still have a lower exact score, which is asked for before their constraints
    // are checked again.
    fun mayImprove(score: Double): Boolean {
        if (isRefused()) return false
        if (score < incumbentGuide) return true
        if (!scorer.exact || score > incumbentGuide) return false
        val sample = state.assignment.snapshot()
        val improves = scorer.incumbentScore(sample)?.let { it < incumbentScore } == true
        if (!improves) refuse(sample, score)
        return improves
    }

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
        val incremental = scorer.incremental
        if (incremental == null) {
            val graded = deltas[deltas.entryOf(move)]
            return if (graded.isNaN()) state.evaluateMove(move, this).objectiveDelta else graded
        }
        state.probe.pollScoring()
        val change = incremental.deltaIfApplied(assignment, move)
        val delta = if (change.isNaN()) Double.POSITIVE_INFINITY else change
        // A scan asks for an exact change again; only the escape from a refused optimum reads it back.
        if (scorer.selects) deltas[deltas.entryOf(move)] = delta
        return delta
    }

    // Opens a probe on the committed assignment.
    fun beginProbe() {
        probeMuted = muted
        if (!probeMuted) currentScore()
    }

    // Score change of move, which the open probe has applied.
    fun probedDelta(move: Move): Double {
        if (probeMuted) return 0.0
        val entry = deltas.entryOf(move)
        if (deltas[entry].isNaN()) {
            state.probe.pollScoring()
            deltas[entry] = difference(scorer.guideScore(state.assignment))
        }
        return deltas[entry]
    }

    // Scores the candidates offerAll offers in batches, leaving their changes for the scan that follows. With
    // feasibleOnly a candidate that breaks a constraint is left unscored. Does nothing for an objective without
    // batch scoring.
    fun prefetch(feasibleOnly: Boolean, offerAll: (offer: (Move) -> Unit) -> Unit) {
        if (batchLimit == 0) return
        currentScore()
        pending.clear()
        var samples = ArrayList<Sample>()
        offerAll { move ->
            val entry = deltas.entryOf(move)
            if (deltas[entry].isNaN() && entry !in pending) {
                neighbour(move, feasibleOnly)?.let {
                    pending.add(entry)
                    samples.add(it)
                }
                if (samples.size == batchLimit) {
                    gradePending(samples)
                    samples = ArrayList()
                }
            }
        }
        if (samples.isNotEmpty()) gradePending(samples)
    }

    private fun gradePending(samples: List<Sample>) {
        state.probe.pollScoring()
        val scores = scorer.guideScores(samples)
        for (i in scores.indices) deltas[pending[i]] = difference(scores[i])
        pending.clear()
    }

    // Whether move improves under the scalar score; a batch score can differ in its last bits, which would let
    // strict descent circle a plateau.
    fun confirms(move: Move): Boolean {
        if (batchLimit == 0) return true
        deltas[deltas.entryOf(move)] = Double.NaN
        return state.evaluateMove(move, this).objectiveDelta < 0.0
    }

    // The best graded neighbour that would become an incumbent, or null. Strict descent settles on a refused
    // optimum without visiting the reportable points beside it.
    fun admittedNeighbour(): Move? {
        if (!scorer.selects) return null
        val current = currentScore()
        val improving = IntArrayList()
        for (entry in 0 until deltas.size) if (current + deltas[entry] < incumbentGuide) improving.add(entry)
        val order = argsortBy(improving.size) { a, b -> deltas[improving[a]].compareTo(deltas[improving[b]]) }
        for (position in order) {
            val move = deltas.moveAt(improving[position])
            val value = neighbour(move, feasibleOnly = true)?.let(scorer::incumbentScore)
            if (value != null && value < incumbentScore) return move
        }
        return null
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
    fun refusedAnchor(): Sample? = refusedSample.takeIf { refusedScore < incumbentGuide }

    private fun difference(neighbour: Double): Double =
        if (neighbour == score) 0.0 else neighbour - score

    private fun collectSearched(bools: IntArrayList, ints: IntArrayList, reals: IntArrayList) {
        val net = state.invariants
        for (b in 0 until state.problem.numBoolVars) if (net?.isDefinedBool(b) != true) bools.add(b)
        for (v in state.rootDomains.indices) if (net?.isDefinedInt(v) != true) ints.add(v)
        for (r in 0 until state.problem.numRealVars) if (state.realDefiningFactor(r) < 0) reals.add(r)
    }

    // A maintained output moves only through its inputs, so the search variables of its definition stand in for it.
    private fun collectSupport(
        support: ObjectiveSupport,
        bools: IntArrayList,
        ints: IntArrayList,
        reals: IntArrayList,
    ) {
        val net = state.invariants
        val seenBools = IntHashSet()
        val seenInts = IntHashSet()
        val seenReals = IntHashSet()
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

        // A row that defines a real reads no other defined real, so this never nests.
        fun visitReal(r: Int) {
            require(r in 0 until state.problem.numRealVars) { "objective support names unknown real variable $r" }
            val factorId = state.realDefiningFactor(r)
            if (factorId < 0) {
                if (seenReals.add(r)) reals.add(r)
                return
            }
            val row = state.problem.factors[factorId]
            row.boolVars.forEach(::visitBool)
            row.intVars.forEach(::visitInt)
            for (input in row.variables.reals) if (input != r) visitReal(input)
        }
        support.boolIds.forEach(::visitBool)
        support.intIds.forEach(::visitInt)
        support.realIds.forEach(::visitReal)
        while (pending.isNotEmpty()) {
            val node = pending.removeFirst()
            node.boolInputs.forEach(::visitBool)
            node.intInputs.forEach(::visitInt)
        }
    }
}
