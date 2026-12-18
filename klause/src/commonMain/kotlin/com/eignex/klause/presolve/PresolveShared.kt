package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.gcdMagnitude

internal object PresolveShared {
    internal const val OPEN_INT_SIDE_COMPLEXITY = 65L
    internal const val COMPLETELY_OPEN_INT_COMPLEXITY = 66L

    // Bit length of the closed integer domain span [lo, hi]: 0 when fixed or crossed, else 1..64.
    // Unsigned subtraction avoids signed overflow across full Long ranges.
    fun spanBitLength(lo: Long, hi: Long): Long {
        if (hi <= lo) return 0L
        return (64 - (hi.toULong() - lo.toULong()).countLeadingZeroBits()).toLong()
    }

    fun intColumnComplexity(hasLower: Boolean, lower: Long, hasUpper: Boolean, upper: Long): Long = when {
        hasLower && hasUpper -> spanBitLength(lower, upper)
        hasLower || hasUpper -> OPEN_INT_SIDE_COMPLEXITY
        else -> COMPLETELY_OPEN_INT_COMPLEXITY
    }

    fun problemComplexity(
        factorCount: Int,
        domains: Array<IntDomain>,
        unfixedBools: Int = 0,
        unfixedReals: Int = 0,
    ): Long {
        var complexity = factorCount.toLong() + unfixedBools.toLong() + unfixedReals.toLong()
        for (domain in domains) {
            complexity += spanBitLength(domain.min, domain.max)
        }
        return complexity
    }

    fun finiteProblemComplexity(problem: BakedProblem): Long {
        val rootPinnedBools = (problem.rootDeductions as? PropagationResult.Implied)?.let { implied ->
            var count = 0
            for (v in implied.boolKeys) {
                if (v in 0 until problem.numBoolVars) count++
            }
            count
        } ?: 0
        val unfixedBools = (problem.numBoolVars - rootPinnedBools).coerceAtLeast(0)
        var unfixedReals = 0
        for (r in 0 until problem.numRealVars) {
            if (problem.realLower[r] < problem.realUpper[r]) unfixedReals++
        }
        return problemComplexity(problem.factors.size, problem.rootIntDomainsInPlace, unfixedBools, unfixedReals)
    }

    fun sourceProblemComplexity(problem: Problem): Long {
        var complexity = problem.factors.size.toLong() + problem.numBoolVars.toLong()
        val intBounds = problem.intBounds
        for (v in 0 until problem.numIntVars) {
            val hasLo = intBounds.hasLower(v)
            val hasHi = intBounds.hasUpper(v)
            if (!hasLo || !hasHi) {
                complexity += intColumnComplexity(hasLo, 0L, hasHi, 0L)
                continue
            }
            val rawLo = intBounds.lower(v)
            val rawHi = intBounds.upper(v)
            if (rawLo > rawHi) continue
            var lo = rawLo
            var hi = rawHi
            val declared = problem.intDomainOrNull(v)
            if (declared != null && rawLo <= declared.max && rawHi >= declared.min) {
                var clipped = declared
                if (rawLo > clipped.min) clipped = clipped.withMinAtLeast(rawLo)
                if (rawHi >= clipped.min) {
                    if (rawHi < clipped.max) clipped = clipped.withMaxAtMost(rawHi)
                    lo = clipped.min
                    hi = clipped.max
                }
            }
            complexity += spanBitLength(lo, hi)
        }
        for (r in 0 until problem.numRealVars) {
            if (problem.realLower[r] < problem.realUpper[r]) complexity++
        }
        return complexity
    }

    // Null when [delta] refutes. A proved range intersects the column's declaration rather than replacing
    // it, so a non-contiguous declaration does not widen to its hull; the intersection can itself refute.
    fun Problem.withSourcePassDelta(delta: SourceDelta): Problem? {
        if (delta.infeasible) return null
        if (delta.isEmpty) return this
        val declared = declaredIntDomains.withClippedValueSets(delta.clippedValueSets)
        val rebounded = delta.bounds?.let {
            if (it.crossedColumn() >= 0) return null
            declared.rebounded(it) ?: return null
        } ?: declared
        val spec = if (rebounded === declaredIntDomains) this else withDeclaredIntDomains(rebounded)
        val realUpdated = if (delta.realLower != null || delta.realUpper != null) {
            spec.withRealBounds(delta.realLower ?: spec.realLower, delta.realUpper ?: spec.realUpper)
        } else {
            spec
        }
        return realUpdated.withFactorPassDelta(delta)
    }

    private fun Problem.withFactorPassDelta(delta: SourceDelta): Problem {
        if (delta.droppedIndices.isEmpty() && delta.addedFactors.isEmpty()) return this
        val dropped = if (delta.droppedIndices.isEmpty()) {
            null
        } else {
            IntHashSet().apply { for (index in delta.droppedIndices) add(index) }
        }
        val capacity = factors.size - delta.droppedIndices.size + delta.addedFactors.size
        val kept = ArrayList<Factor>(capacity)
        val implied = impliedFactorMask?.let { ArrayList<Boolean>(capacity) }
        for (index in factors.indices) {
            if (dropped == null || index !in dropped) {
                kept.add(factors[index])
                implied?.add(impliedFactorMask[index])
            }
        }
        for (factor in delta.addedFactors) {
            kept.add(factor)
            implied?.add(false)
        }
        return withFactors(kept.toTypedArray(), implied?.toBooleanArray())
    }

    // Applies a one-shot PassDelta to a BakedProblem, re-baking eagerly through [rebuildProblem].
    fun BakedProblem.withPassDelta(delta: PassDelta, bakeConfig: BakeConfig): BakedProblem {
        val kept = ArrayList<Factor>(factors.size - delta.droppedIndices.size + delta.addedFactors.size)
        val dropped = if (delta.droppedIndices.isEmpty()) {
            null
        } else {
            IntHashSet().apply { for (x in delta.droppedIndices) add(x) }
        }
        for (i in factors.indices) if (dropped == null || i !in dropped) kept.add(factors[i])
        kept.addAll(delta.addedFactors)
        return rebuildProblem(
            this, kept, delta.domains ?: rootIntDomains(), bakeConfig,
            realLower = delta.realLower ?: realLower,
            realUpper = delta.realUpper ?: realUpper,
        )
    }

    // For passes that rebuild their whole factor list. Survivors are matched by identity (`Factor` uses
    // reference equality), so a rewritten factor counts as dropped and added.
    fun identityDelta(
        inputFactors: Array<Factor>,
        out: List<Factor>,
        domains: Array<IntDomain>? = null,
        reconstruct: ((Sample) -> Sample)? = null,
    ): PassDelta {
        val idByFactor = HashMap<Factor, Int>(inputFactors.size)
        for (i in inputFactors.indices) idByFactor[inputFactors[i]] = i
        val kept = IntHashSet()
        val added = ArrayList<Factor>()
        for (f in out) {
            val id = idByFactor[f]
            if (id != null) kept.add(id) else added.add(f)
        }
        val dropped = IntArrayList()
        for (i in inputFactors.indices) if (i !in kept) dropped.add(i)
        return PassDelta(dropped.toIntArray(), added, domains, reconstruct)
    }

    fun sourceIdentityDelta(inputFactors: Array<Factor>, out: List<Factor>, rebuild: SourceRebuilds): SourceDelta {
        val delta = identityDelta(inputFactors, out)
        return SourceDelta(delta.droppedIndices, delta.addedFactors, rebuild = rebuild)
    }

    fun rebuildProblem(
        problem: BakedProblem,
        factors: List<Factor>,
        intDomains: Array<IntDomain> = problem.rootIntDomains(),
        bakeConfig: BakeConfig = BakeConfig.NONE,
        // Substitutions and objective views append Boolean coordinates, so every existing
        // factor still addresses the same variable.
        numBoolVars: Int = problem.numBoolVars,
        // Root deductions the [factors] alone do not imply, carried into the rebuild's own bake.
        seedDeductions: PropagationResult = PropagationResult.Implied.EMPTY,
        cancellation: ExecutionControl = problem.cancellation,
        realLower: DoubleArray = problem.realLower,
        realUpper: DoubleArray = problem.realUpper,
    ): BakedProblem {
        val base = BakedProblem(
            settings = problem.settings,
            semantics = problem.semantics,
            numBoolVars = numBoolVars,
            numIntVars = problem.numIntVars,
            intDomains = intDomains,
            factors = factors,
            seedDeductions = seedDeductions,
            cancellation = cancellation,
            alreadyFolded = false,
            numRealVars = problem.numRealVars,
            realLower = realLower,
            realUpper = realUpper,
            // No pass renumbers the integer namespace, so the open-side marks still address the same columns.
            // A side a pass tightened only leaves the LP column wider than needed, which stays sound;
            // dropping the marks would cost the LP its open-range reasoning and the search its cutoff bound.
            packedOpenIntLo = problem.intBounds.openLowerBits,
            packedOpenIntHi = problem.intBounds.openUpperBits,
            projectionProviders = problem.projectionProviders,
            projectionSelection = problem.factorProjections?.let { captured ->
                { view -> captured.forEngineView(view) }
            },
        )
        return RootBaker.reseed(base, bakeConfig)
    }

    // The Long.MIN_VALUE bit pattern carries the unsigned divisor (2^63) through the compact fold.
    fun gcdOf(xs: LongArray, visit: () -> Unit = {}): Long = gcdOf(xs.size, { xs[it] }, visit)

    fun gcdOf(xs: LongConstList): Long = gcdOf(xs.size, { xs.at(it) }, {})

    private inline fun gcdOf(size: Int, at: (Int) -> Long, visit: () -> Unit): Long {
        var g = 0L
        for (index in 0 until size) {
            val x = at(index)
            visit()
            g = gcdMagnitude(g, x).toLong()
        }
        return g
    }

    // Saturates to [Long.MAX_VALUE] on overflow; reads endpoints only.
    fun maxIntSpan(problem: Problem): Long {
        var widest = 0L
        for (v in 0 until problem.numIntVars) {
            val d = problem.finiteIntDomain(v)
            val span = d.max - d.min
            widest = maxOf(widest, if (span < 0L) Long.MAX_VALUE else span)
        }
        return widest
    }

    fun divAll(xs: LongArray, g: Long): LongArray = LongArray(xs.size) { xs[it] / g }

    fun structuralKeyMultiset(factors: List<Factor>): Map<StructuralKey, Int> {
        val base = HashMap<StructuralKey, Int>()
        for (f in factors) {
            val key = f.structuralKey()
            base[key] = (base[key] ?: 0) + 1
        }
        return base
    }

    // Whether [transform] is an automorphism of the constraint set. A factor it cannot map (null) fails.
    fun matchesMultiset(factors: List<Factor>, base: Map<StructuralKey, Int>, transform: (Factor) -> Factor?): Boolean {
        val counts = HashMap<StructuralKey, Int>(base.size)
        for (f in factors) {
            val key = (transform(f) ?: return false).structuralKey()
            val next = (counts[key] ?: 0) + 1
            if (next > (base[key] ?: 0)) return false
            counts[key] = next
        }
        return counts == base
    }
}
