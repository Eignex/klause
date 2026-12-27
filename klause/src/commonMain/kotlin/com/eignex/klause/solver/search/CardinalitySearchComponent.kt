package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

/**
 * Boolean cardinalities hosted by the shared session, so `min ≤ #true ≤ max` is enforced on a route
 * that never builds a finite projection.
 *
 * An exact core reading linear rows skips cardinalities as it skips clauses; this component makes that
 * skip sound. A literal's assignment updates only the cardinalities holding it, and forced literals
 * publish lazily so clause-form explanations are constructed only when conflict analysis asks.
 */
class CardinalitySearchComponent(cardinalities: Iterable<Cardinality>) : SearchComponent {
    private val literals: Array<IntArray>
    private val mins: IntArray
    private val maxs: IntArray
    private val varCount: Int

    // Occurrences of variable v sit in occCard[occStart[v] until occStart[v + 1]] with matching occLit.
    private val occStart: IntArray
    private val occCard: IntArray
    private val occLit: IntArray

    private val trueCounts: IntArray
    private val falseCounts: IntArray
    private val varState: ByteArray
    private val varTrailPos: IntArray
    private val deductionOfVar: IntArray
    private val assignedVars = IntArrayList()
    private val assignedLevels = IntArrayList()

    // One compact deduction record per firing bound; shared antecedents materialize lazily on demand.
    private val deductionCard = IntArrayList()
    private val deductionToTrue = IntArrayList()
    private val deductionCutoff = IntArrayList()
    private val deductionLevel = IntArrayList()
    private var deductionAntecedents: Array<IntArray?> = arrayOfNulls(8)

    private val pending = IntArrayList()
    private val queued: BooleanArray
    private var active: SearchContext? = null
    private var rootSettledPrefix: SearchTrail.PremisePrefix? = null

    init {
        val sources = cardinalities.toList()
        literals = Array(sources.size) { sources[it].literals }
        mins = IntArray(sources.size) { sources[it].min }
        maxs = IntArray(sources.size) { sources[it].max }
        trueCounts = IntArray(sources.size)
        falseCounts = IntArray(sources.size)
        queued = BooleanArray(sources.size)
        var maxVar = -1
        for (lits in literals) {
            for (lit in lits) {
                val v = Lit.variable(lit)
                if (v > maxVar) maxVar = v
            }
        }
        varCount = maxVar + 1
        varState = ByteArray(varCount) { UNASSIGNED }
        varTrailPos = IntArray(varCount) { -1 }
        deductionOfVar = IntArray(varCount) { -1 }
        val starts = IntArray(varCount + 1)
        for (lits in literals) for (lit in lits) starts[Lit.variable(lit) + 1]++
        for (v in 1 until starts.size) starts[v] += starts[v - 1]
        occStart = starts
        val totalOccurrences = starts[starts.size - 1]
        occCard = IntArray(totalOccurrences)
        occLit = IntArray(totalOccurrences)
        val cursor = starts.copyOf()
        for (c in literals.indices) {
            for (lit in literals[c]) {
                val slot = cursor[Lit.variable(lit)]++
                occCard[slot] = c
                occLit[slot] = lit
            }
        }
    }

    override fun initialize(context: SearchContext): ComponentResult = withContext(context) {
        rootSettledPrefix = null
        resyncFrom(context)
        val result = drain()
        if (result is ComponentResult.Consistent) {
            rootSettledPrefix = (context as? SearchSession)?.takeIf { it.decisionLevel == 0 }?.premisePrefix()
        }
        result
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (decision !is SearchDecision.Bool) return ComponentResult.Consistent
        return withContext(context) {
            val variable = Lit.variable(decision.literal)
            val value = Lit.isPositive(decision.literal)
            if (variable in 0 until varCount && occStart[variable] < occStart[variable + 1]) {
                val expected: Byte = if (value) 1 else 0
                val existing = varState[variable]
                if (existing == UNASSIGNED) {
                    observe(variable, value, context.decisionLevel, skipCard = -1)
                } else if (existing != expected) {
                    rootSettledPrefix = null
                    resyncFrom(context)
                }
            }
            drain()
        }
    }

    override fun propagate(context: SearchContext): ComponentResult = withContext(context) {
        // A degenerate bound (`min == size`, `max == 0`) deduces from the empty assignment, so it is woken
        // by nothing and re-examined at the root when the trail prefix from the last root pass is not retained.
        val session = context as? SearchSession
        val rootSettled = rootSettledPrefix?.let { session != null && session.retainsPremise(it) } == true
        if (context.decisionLevel == 0 && !rootSettled) {
            resyncFrom(context)
            val result = drain()
            if (result is ComponentResult.Consistent) {
                rootSettledPrefix = session?.premisePrefix()
            }
            return@withContext result
        }
        drain()
    }

    override fun retract(decisionLevel: Int) {
        // Draining is synchronous, so anything still queued was interrupted by a conflict at the level
        // being left. Pop trailed assignments and lazy deductions strictly above the target level.
        for (i in 0 until pending.size) queued[pending[i]] = false
        pending.clear()
        while (!assignedVars.isEmpty() && assignedLevels[assignedLevels.size - 1] > decisionLevel) {
            val top = assignedVars.size - 1
            val v = assignedVars[top]
            assignedVars.truncateTo(top)
            assignedLevels.truncateTo(top)
            val wasTrue = varState[v].toInt() == 1
            varState[v] = UNASSIGNED
            varTrailPos[v] = -1
            deductionOfVar[v] = -1
            for (i in occStart[v] until occStart[v + 1]) {
                val c = occCard[i]
                if (Lit.evaluate(occLit[i], wasTrue)) trueCounts[c]-- else falseCounts[c]--
            }
        }
        while (!deductionLevel.isEmpty() && deductionLevel[deductionLevel.size - 1] > decisionLevel) {
            val top = deductionLevel.size - 1
            deductionCard.truncateTo(top)
            deductionToTrue.truncateTo(top)
            deductionCutoff.truncateTo(top)
            deductionLevel.truncateTo(top)
            deductionAntecedents[top] = null
        }
        val settled = rootSettledPrefix
        if (settled != null && decisionLevel < settled.level) rootSettledPrefix = null
    }

    override fun reasonFor(literal: Int): SearchExplanation? {
        val variable = Lit.variable(literal)
        if (variable !in 0 until varCount) return null
        val id = deductionOfVar[variable]
        if (id < 0) return null
        val assigned = varState[variable]
        if (assigned == UNASSIGNED) return null
        val expected: Byte = if (Lit.isPositive(literal)) 1 else 0
        if (assigned != expected) return null
        val antecedents = deductionAntecedents[id] ?: buildAntecedents(id).also { deductionAntecedents[id] = it }
        val clause = IntArray(antecedents.size + 1)
        antecedents.copyInto(clause)
        clause[antecedents.size] = literal
        return SearchExplanation(clause)
    }

    /**
     * Recounts every cardinality at a candidate leaf. Guards the assumption that every Boolean assignment
     * wakes the cardinalities holding it; a gap there would otherwise surface as a wrong verdict.
     */
    override fun check(context: SearchContext): ComponentCheck {
        val previous = active
        active = context
        try {
            for (c in literals.indices) {
                val counts = count(c)
                if (trueCount(counts) > maxs[c]) {
                    return ComponentCheck.Infeasible(SearchExplanation(violatedAbove(c)))
                }
                if (literals[c].size - falseCount(counts) < mins[c]) {
                    return ComponentCheck.Infeasible(SearchExplanation(violatedBelow(c)))
                }
            }
            return ComponentCheck.Feasible
        } finally {
            active = previous
        }
    }

    private fun resyncFrom(context: SearchContext) {
        for (i in 0 until pending.size) queued[pending[i]] = false
        pending.clear()
        for (i in 0 until assignedVars.size) {
            val v = assignedVars[i]
            varState[v] = UNASSIGNED
            varTrailPos[v] = -1
            deductionOfVar[v] = -1
        }
        assignedVars.clear()
        assignedLevels.clear()
        for (i in 0 until deductionLevel.size) deductionAntecedents[i] = null
        deductionCard.clear()
        deductionToTrue.clear()
        deductionCutoff.clear()
        deductionLevel.clear()
        trueCounts.fill(0)
        falseCounts.fill(0)
        val level = context.decisionLevel
        for (v in 0 until varCount) {
            if (occStart[v] == occStart[v + 1]) continue
            val value = context.boolValue(v) ?: continue
            varState[v] = if (value) 1 else 0
            varTrailPos[v] = assignedVars.size
            assignedVars.add(v)
            assignedLevels.add(level)
            for (i in occStart[v] until occStart[v + 1]) {
                val c = occCard[i]
                if (Lit.evaluate(occLit[i], value)) trueCounts[c]++ else falseCounts[c]++
            }
        }
        for (c in literals.indices) {
            if (needsExamine(c)) enqueue(c)
        }
    }

    private fun observe(variable: Int, value: Boolean, level: Int, skipCard: Int) {
        if (variable !in 0 until varCount || occStart[variable] == occStart[variable + 1]) return
        if (varState[variable] != UNASSIGNED) return
        varState[variable] = if (value) 1 else 0
        varTrailPos[variable] = assignedVars.size
        assignedVars.add(variable)
        assignedLevels.add(level)
        for (i in occStart[variable] until occStart[variable + 1]) {
            val c = occCard[i]
            if (Lit.evaluate(occLit[i], value)) trueCounts[c]++ else falseCounts[c]++
            val trues = trueCounts[c]
            val falses = falseCounts[c]
            val size = literals[c].size
            val conflict = trues > maxs[c] || size - falses < mins[c]
            val forcing = trues + falses < size && (trues == maxs[c] || size - falses == mins[c])
            if (conflict || (forcing && c != skipCard)) enqueue(c)
        }
    }

    private fun needsExamine(c: Int): Boolean {
        val size = literals[c].size
        val trues = trueCounts[c]
        val falses = falseCounts[c]
        if (trues > maxs[c] || size - falses < mins[c]) return true
        return trues + falses < size && (trues == maxs[c] || size - falses == mins[c])
    }

    private fun drain(): ComponentResult {
        while (!pending.isEmpty()) {
            val c = pending[pending.size - 1]
            pending.truncateTo(pending.size - 1)
            queued[c] = false
            val result = examine(c)
            if (result !is ComponentResult.Consistent) return result
        }
        return ComponentResult.Consistent
    }

    private fun examine(c: Int): ComponentResult {
        val lits = literals[c]
        val trues = trueCounts[c]
        val falses = falseCounts[c]
        if (trues > maxs[c]) return ComponentResult.Conflict(SearchExplanation(violatedAbove(c)))
        if (lits.size - falses < mins[c]) return ComponentResult.Conflict(SearchExplanation(violatedBelow(c)))
        if (trues + falses == lits.size) return ComponentResult.Consistent
        if (trues == maxs[c]) return fix(c, toTrue = false)
        if (lits.size - falses == mins[c]) return fix(c, toTrue = true)
        return ComponentResult.Consistent
    }

    // All literals fixed by one bound share one antecedent set; publish lazily and materialize only on conflict.
    private fun fix(c: Int, toTrue: Boolean): ComponentResult {
        val context = session()
        val level = context.decisionLevel
        val cutoff = assignedVars.size
        var deductionId = -1
        for (lit in literals[c]) {
            val v = Lit.variable(lit)
            if (varState[v] != UNASSIGNED) continue
            val implied = if (toTrue) lit else Lit.negate(lit)
            val result = context.publish(implied)
            if (result !is ComponentResult.Consistent) return result
            if (deductionId < 0) deductionId = recordDeduction(c, toTrue, cutoff, level)
            deductionOfVar[v] = deductionId
            // The session does not deliver an implication back to the component that made it.
            observe(v, Lit.isPositive(implied), level, skipCard = c)
        }
        return ComponentResult.Consistent
    }

    private fun recordDeduction(c: Int, toTrue: Boolean, cutoff: Int, level: Int): Int {
        val id = deductionCard.size
        deductionCard.add(c)
        deductionToTrue.add(if (toTrue) 1 else 0)
        deductionCutoff.add(cutoff)
        deductionLevel.add(level)
        if (id >= deductionAntecedents.size) {
            deductionAntecedents = deductionAntecedents.copyOf(deductionAntecedents.size * 2)
        }
        deductionAntecedents[id] = null
        return id
    }

    private fun buildAntecedents(id: Int): IntArray {
        val c = deductionCard[id]
        val toTrue = deductionToTrue[id] == 1
        val cutoff = deductionCutoff[id]
        val wanted = !toTrue
        val negated = !toTrue
        val lits = literals[c]
        var distinct = 0
        var lastOut = -1
        for (lit in lits) {
            val v = Lit.variable(lit)
            val pos = varTrailPos[v]
            if (pos < 0 || pos >= cutoff) continue
            if (Lit.evaluate(lit, varState[v].toInt() == 1) == wanted) {
                val emitted = if (negated) Lit.negate(lit) else lit
                if (distinct == 0 || emitted != lastOut) {
                    lastOut = emitted
                    distinct++
                }
            }
        }
        if (distinct == 0) return emptyIntArray()
        val out = IntArray(distinct)
        var w = 0
        for (lit in lits) {
            val v = Lit.variable(lit)
            val pos = varTrailPos[v]
            if (pos < 0 || pos >= cutoff) continue
            if (Lit.evaluate(lit, varState[v].toInt() == 1) == wanted) {
                val emitted = if (negated) Lit.negate(lit) else lit
                if (w == 0 || out[w - 1] != emitted) out[w++] = emitted
            }
        }
        return out
    }

    // Trimmed to the max + 1 violating literals so the shorter clause enters learning.
    private fun violatedAbove(c: Int): IntArray =
        assignedLiterals(c, wanted = true, negated = true, limit = maxs[c] + 1)

    private fun violatedBelow(c: Int): IntArray =
        assignedLiterals(c, wanted = false, negated = false, limit = literals[c].size - mins[c] + 1)

    // A complementary pair cannot both be wanted, so the result is never a tautology.
    private fun assignedLiterals(c: Int, wanted: Boolean, negated: Boolean, limit: Int): IntArray {
        val context = session()
        val lits = literals[c]
        var matched = 0
        var distinct = 0
        var lastOut = -1
        for (lit in lits) {
            if (matched == limit) break
            val value = context.boolValue(Lit.variable(lit)) ?: continue
            if (Lit.evaluate(lit, value) == wanted) {
                matched++
                val emitted = if (negated) Lit.negate(lit) else lit
                if (distinct == 0 || emitted != lastOut) {
                    lastOut = emitted
                    distinct++
                }
            }
        }
        val out = IntArray(distinct)
        matched = 0
        var w = 0
        for (lit in lits) {
            if (matched == limit) break
            val value = context.boolValue(Lit.variable(lit)) ?: continue
            if (Lit.evaluate(lit, value) == wanted) {
                matched++
                val emitted = if (negated) Lit.negate(lit) else lit
                if (w == 0 || out[w - 1] != emitted) out[w++] = emitted
            }
        }
        return out
    }

    // True count in the high word, false count in the low word.
    private fun count(c: Int): Long {
        val context = session()
        var trues = 0
        var falses = 0
        for (lit in literals[c]) {
            val value = context.boolValue(Lit.variable(lit)) ?: continue
            if (Lit.evaluate(lit, value)) trues++ else falses++
        }
        return (trues.toLong() shl Int.SIZE_BITS) or falses.toLong()
    }

    private fun trueCount(counts: Long): Int = (counts ushr Int.SIZE_BITS).toInt()

    private fun falseCount(counts: Long): Int = counts.toInt()

    private fun enqueue(c: Int) {
        if (queued[c]) return
        queued[c] = true
        pending.add(c)
    }

    private fun session(): SearchContext =
        requireNotNull(active) { "cardinality propagation ran outside a session callback" }

    private inline fun withContext(context: SearchContext, body: () -> ComponentResult): ComponentResult {
        val previous = active
        active = context
        val result = body()
        active = previous
        return result
    }

    private companion object {
        const val UNASSIGNED: Byte = -1
    }
}
