package com.eignex.klause.backtrack

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.COLUMN_PROMOTION_MAX_BYTES
import com.eignex.klause.util.PagedByteColumn
import kotlin.random.Random

// Phase-saving and target-phasing state for one search, persisting across restarts: the saved value of each
// variable, the target phase (the deepest conflict-free Boolean prefix), and the rephasing schedule.
//
// Phase saving follows Pipatsrisawat and Darwiche, "A Lightweight Component Caching Scheme for
// Satisfiability Solvers", SAT 2007 (https://doi.org/10.1007/978-3-540-72788-0_28); target phases follow
// Biere and Fleury, "Chasing Target Phases", POS 2020 (https://fmv.jku.at/papers/BiereFleury-POS20.pdf).
//
// Target phasing can fall back to saved polarities, so both modes keep Boolean saves.
internal class PhaseSaving(private var numBoolVars: Int, numIntVars: Int, private val params: BacktrackParams) {
    private val useDenseBool = numBoolVars in 1..COLUMN_PROMOTION_MAX_BYTES
    internal var denseBoolPhase: ByteArray? =
        if (useDenseBool && (params.phaseSaving || params.targetPhasing)) ByteArray(numBoolVars) else null
        private set
    private val boolPhase =
        if (!useDenseBool && (params.phaseSaving || params.targetPhasing)) PagedByteColumn(numBoolVars) else null
    private val intPhase: LongArray? = if (params.phaseSaving) LongArray(numIntVars) else null
    private val intPhaseSet: BooleanArray? = if (params.phaseSaving) BooleanArray(numIntVars) else null
    private var denseBoolTarget: ByteArray? = if (useDenseBool && params.targetPhasing) ByteArray(numBoolVars) else null
    private val boolTarget = if (!useDenseBool && params.targetPhasing) PagedByteColumn(numBoolVars) else null
    private var solutionBools: BooleanArray? = null
    private val solutionInts: LongArray? = if (params.solutionPhasing) LongArray(numIntVars) else null
    private var hasSolution = false

    fun growBoolVars(newCount: Int) {
        if (newCount <= numBoolVars) return
        denseBoolPhase?.let { arr ->
            if (newCount > arr.size) denseBoolPhase = arr.copyOf(maxOf(newCount, arr.size * 2))
        }
        denseBoolTarget?.let { arr ->
            if (newCount > arr.size) denseBoolTarget = arr.copyOf(maxOf(newCount, arr.size * 2))
        }
        boolPhase?.grow(newCount)
        boolTarget?.grow(newCount)
        numBoolVars = newCount
    }

    private var bestTrailSize = -1
    private var rephaseMode = RephaseMode.TARGET
    private var conflictsSinceRephase = 0L

    // Returns the preferred Boolean polarity for `v` without allocating a Sequence, or null when no phase applies.
    fun preferredBool(v: Int, rng: Random? = null): Boolean? {
        val savedFirst = denseBoolPhase?.phaseAt(v) ?: boolPhase?.phaseAt(v)
        val solution = solutionBools
        val solutionFirst: Long? = if (solution != null && hasSolution && v < solution.size) {
            if (solution[v]) 1L else 0L
        } else {
            null
        }
        // Each source falls back to the saved phase when its array isn't populated, so a disabled feature is a
        // no-op.
        val preferred: Long? = when (rephaseMode) {
            RephaseMode.SOLUTION -> solutionFirst ?: savedFirst
            RephaseMode.TARGET -> (denseBoolTarget?.phaseAt(v) ?: boolTarget?.phaseAt(v)) ?: savedFirst
            RephaseMode.SAVED -> savedFirst
            RephaseMode.TRUE -> 1L
            RephaseMode.FALSE -> 0L
            RephaseMode.RANDOM -> if ((rng ?: Random.Default).nextBoolean()) 1L else 0L
        }
        return preferred?.let { it != 0L }
    }

    // Polarity for an active integer conflict literal (`BOUND`: true = `x <= threshold`, false = `x >= threshold + 1`;
    // `EQ`: true = `x == threshold`, false = `x != threshold`), following rephasing and solution phasing when active.
    fun preferredIntLiteralPolarity(
        varId: Int,
        isEq: Boolean,
        threshold: Long,
        savedPreferFirst: Boolean,
        rng: Random? = null,
    ): Boolean {
        val sols = solutionInts
        if (rephaseMode == RephaseMode.SOLUTION && sols != null && hasSolution && varId in sols.indices) {
            val sol = sols[varId]
            return if (isEq) sol == threshold else sol <= threshold
        }
        if (denseBoolTarget == null && boolTarget == null) return savedPreferFirst
        return when (rephaseMode) {
            RephaseMode.SOLUTION, RephaseMode.TARGET, RephaseMode.SAVED -> savedPreferFirst
            RephaseMode.TRUE -> isEq
            RephaseMode.FALSE -> !isEq
            RephaseMode.RANDOM -> (rng ?: Random.Default).nextBoolean()
        }
    }

    // For a Boolean the preferred value is the target phase, the saved phase, or a rephase-mode polarity; for an
    // integer it is the saved value. It is tried first and dropped from the rest of the order.
    fun applyPhase(varRef: VarRef, values: Sequence<Long>, rng: Random? = null): Sequence<Long> = when (varRef) {
        is VarRef.Bool -> {
            val preferred = preferredBool(varRef.varId, rng)?.let { if (it) 1L else 0L }
            if (preferred != null) sequenceOf(preferred) + values.filter { it != preferred } else values
        }

        is VarRef.IntVar -> {
            val vi = varRef.varId
            val sols = solutionInts
            // SOLUTION mode dives on the incumbent's value; otherwise the saved value. An out-of-domain
            // value is harmless: splitIntAlternatives clamps the split into the domain.
            val useSolution = rephaseMode == RephaseMode.SOLUTION
            val preferred: Long? = when {
                useSolution && sols != null && hasSolution && vi < sols.size -> sols[vi]
                intPhase != null && intPhaseSet != null && intPhaseSet[vi] -> intPhase[vi]
                else -> null
            }
            if (preferred != null) sequenceOf(preferred) + values.filter { it != preferred } else values
        }
    }

    fun onSolution(sample: Sample) {
        if (!params.solutionPhasing) return
        val existing = solutionBools
        val bools = if (existing != null && existing.size >= numBoolVars) {
            existing
        } else {
            BooleanArray(numBoolVars).also { solutionBools = it }
        }
        sample.copyBoolsInto(bools, minOf(bools.size, sample.numBoolVars))
        solutionInts?.let { sample.copyIntsInto(it, minOf(it.size, sample.numIntVars)) }
        hasSolution = true
    }

    fun capture(varRef: VarRef, session: PropagationSession) = capture(
        when (varRef) {
            is VarRef.Bool -> varRef.varId
            is VarRef.IntVar -> session.numBoolVars + varRef.varId
        },
        session,
    )

    fun capture(variable: Int, session: PropagationSession) {
        if (variable < session.numBoolVars) {
            val dense = denseBoolPhase
            if (dense != null) {
                if (session.boolAssignedAt(variable)) dense[variable] = encodePhase(session.boolValueAt(variable))
                return
            }
            if (boolPhase == null || !session.boolAssignedAt(variable)) return
            boolPhase[variable] = encodePhase(session.boolValueAt(variable))
        } else {
            if (intPhase == null || intPhaseSet == null) return
            val id = variable - session.numBoolVars
            val domain = session.intDomain(id)
            if (!domain.isFixed) return
            intPhase[id] = domain.min
            intPhaseSet[id] = true
        }
    }

    // Unpinned variables keep their previous target entry; a deeper later descent fills them in.
    fun captureTargetIfDeeper(session: PropagationSession, trailSize: Int) {
        val denseTarget = denseBoolTarget
        if (denseTarget == null && boolTarget == null) return
        if (trailSize <= bestTrailSize) return
        bestTrailSize = trailSize
        if (denseTarget != null) {
            val state = session.explanationState
            val truth = state.assignments.denseTruth
            if (truth != null && state.keepsBoolPinOrder && state.problem.numIntVars == 0) {
                val order = state.boolPinOrder
                for (i in 0 until order.size) {
                    val v = order[i]
                    val code = truth[v]
                    if (code != 0.toByte()) denseTarget[v] = code
                }
                return
            }
            session.forEachAssignedBool { v, value ->
                denseTarget[v] = encodePhase(value)
            }
            return
        }
        val target = checkNotNull(boolTarget)
        session.forEachAssignedBool { v, value ->
            target[v] = encodePhase(value)
        }
    }

    private fun encodePhase(value: Boolean): Byte = if (value) 2 else 1

    private fun ByteArray.phaseAt(variable: Int): Long? {
        val code = this[variable].toInt()
        return if (code == 0) null else (code - 1).toLong()
    }

    private fun PagedByteColumn.phaseAt(variable: Int): Long? {
        val code = this[variable].toInt()
        return if (code == 0) null else (code - 1).toLong()
    }

    // A mode change takes effect on the next fresh descent: rephasing only reorders which polarity a new
    // decision tries first, so no restart is needed.
    fun onConflictTick() {
        if (denseBoolTarget == null && boolTarget == null) return
        conflictsSinceRephase++
        if (conflictsSinceRephase >= params.rephaseInterval) {
            conflictsSinceRephase = 0
            rephaseMode = rephaseMode.next()
            bestTrailSize = -1
        }
    }
}
