package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.boundRestrictionWork
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.presolve.presolveLinearRows
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.addExactOrNull
import kotlin.math.abs

// In `Σ aᵢ·xᵢ = b` every other term is a multiple of `m = gcd(aⱼ : j ≠ i)`, so `aᵢ·xᵢ ≡ b (mod m)` confines `xᵢ`
// to one residue class. Both lanes move closed sides inward. Small finite domains can also carve off-class values.
internal object DiophantineReduction {

    private const val SIZE_CAP = 4096

    private const val DIOPHANTINE_WORK_WEIGHT = 10L

    private const val POLL_INTERVAL = 64

    private fun fitsHalfLong(v: Long): Boolean = v > -(1L shl 31) && v < (1L shl 31)

    private fun gcd(a: Long, b: Long): Long {
        var x = abs(a)
        var y = abs(b)
        while (y != 0L) {
            val t = x % y
            x = y
            y = t
        }
        return x
    }

    // `a·x ≡ b (mod m)` as `x ≡ r (mod mod)`, or null when unsolvable. Requires `|a|, |b|, m` to fit [fitsHalfLong].
    private fun solveCongruence(a: Long, b: Long, m: Long): Pair<Long, Long>? {
        val aMod = ((a % m) + m) % m
        // Extended Euclid: `aMod·s ≡ gcd(aMod, m) (mod m)`.
        var oldR = aMod
        var r = m
        var oldS = 1L
        var s = 0L
        while (r != 0L) {
            val q = oldR / r
            val tR = oldR - q * r
            oldR = r
            r = tR
            val tS = oldS - q * s
            oldS = s
            s = tS
        }
        val g = oldR
        val bMod = ((b % m) + m) % m
        if (g == 0L || bMod % g != 0L) return null
        val mod = m / g
        val sMod = ((oldS % mod) + mod) % mod
        val root = (sMod * ((bMod / g) % mod)) % mod
        return root to mod
    }

    private class Residue(val column: Int, val root: Long, val mod: Long) {
        fun contains(value: Long): Boolean = floorMod(value, mod) == root

        fun lower(value: Long): Long? = addExactOrNull(value, floorMod(root - floorMod(value, mod), mod))

        fun upper(value: Long): Long? = addExactOrNull(value, -floorMod(floorMod(value, mod) - root, mod))
    }

    // The residue classes in row order, plus the first column whose congruence is unsolvable (or -1).
    private fun residues(factors: List<Factor>, cancellation: ExecutionControl): Pair<List<Residue>, Int> {
        val out = ArrayList<Residue>()
        if (cancellation()) return out to -1
        for (f in presolveLinearRows(factors, cancellation = cancellation)) {
            if (cancellation()) return out to -1
            if (f.op != LinearOp.EQ) continue
            cancellation.charge(DIOPHANTINE_WORK_WEIGHT * (1L + f.vars.size))
            if (cancellation()) return out to -1
            val row = f.integerConstants ?: continue
            if (f.vars.size < 2 || !fitsHalfLong(row.bound)) continue
            var fits = true
            for (i in f.vars.indices) {
                if (i % POLL_INTERVAL == 0 && cancellation()) return out to -1
                if (!fitsHalfLong(row.coeff(i))) {
                    fits = false
                    break
                }
            }
            if (!fits) continue
            val n = f.vars.size
            // Prefix / suffix gcd of |coeffs| so `gcd(aⱼ : j ≠ i)` is O(1) per variable.
            val pre = LongArray(n + 1)
            val suf = LongArray(n + 1)
            for (i in 0 until n) {
                if (i % POLL_INTERVAL == 0 && cancellation()) return out to -1
                pre[i + 1] = gcd(pre[i], row.coeff(i))
            }
            for (i in n - 1 downTo 0) {
                if (i % POLL_INTERVAL == 0 && cancellation()) return out to -1
                suf[i] = gcd(suf[i + 1], row.coeff(i))
            }
            for (j in 0 until n) {
                if (j % POLL_INTERVAL == 0 && cancellation()) return out to -1
                val m = gcd(pre[j], suf[j + 1])
                if (m <= 1L) continue
                val (root, mod) = solveCongruence(row.coeff(j), row.bound, m) ?: return out to f.vars[j]
                if (mod > 1L) out.add(Residue(f.vars[j], root, mod))
            }
        }
        return out to -1
    }

    fun reduceSource(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): SourceDelta {
        val (found, unsolvable) = residues(problem.factors.asList(), cancellation)
        if (unsolvable >= 0) return SourceDelta(infeasible = true)
        if (found.isEmpty()) return SourceDelta()
        val ranges = ColumnRanges.of(problem.declaredIntDomains)
        val bounds = problem.intBounds
        // The tightening has no getters, so the narrowed sides are tracked here as each residue applies.
        val lo = HashMap<Int, Long>()
        val hi = HashMap<Int, Long>()
        var tightening: IntBounds.Tightening? = null
        fun target(): IntBounds.Tightening =
            tightening ?: bounds.tightening().also { tightening = it }
        for (r in found) {
            if (cancellation()) break
            cancellation.charge(1)
            val v = r.column
            val lower = if (ranges.hasLower(v)) lo[v] ?: ranges.min(v) else null
            val upper = if (ranges.hasUpper(v)) hi[v] ?: ranges.max(v) else null
            val nextLower = if (lower == null) null else r.lower(lower)
            val nextUpper = if (upper == null) null else r.upper(upper)
            // An unrepresentable bound on an open range still leaves integers on its open side.
            if (lower != null && upper != null && (nextLower == null || nextUpper == null || nextLower > nextUpper)) {
                return SourceDelta(infeasible = true)
            }
            if (nextLower != null && nextLower > (lo[v] ?: bounds.lower(v))) {
                lo[v] = nextLower
                target().atLeast(v, nextLower)
            }
            if (nextUpper != null && nextUpper < (hi[v] ?: bounds.upper(v))) {
                hi[v] = nextUpper
                target().atMost(v, nextUpper)
            }
        }
        return SourceDelta(bounds = tightening?.build())
    }

    private fun floorMod(x: Long, m: Long): Long {
        val remainder = x % m
        return if (remainder < 0L) remainder + m else remainder
    }

    fun reduce(problem: BakedProblem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta {
        var out: Array<IntDomain>? = null
        val wideBounds = LinkedHashMap<Int, LongRange>()
        val (found, unsolvable) = residues(problem.factors.asList(), cancellation)
        if (unsolvable >= 0) return PassDelta(infeasible = true)
        for (r in found) {
            if (cancellation()) break
            val v = r.column
            val dom = out?.get(v) ?: problem.rootIntDomain(v)
            val live = dom.spanOrNull(SIZE_CAP.toLong())
            if (live == null) {
                cancellation.charge(1)
                val before = wideBounds[v]
                val priorLo = before?.first ?: dom.min
                val priorHi = before?.last ?: dom.max
                val lo = r.lower(priorLo) ?: return PassDelta(infeasible = true)
                val hi = r.upper(priorHi) ?: return PassDelta(infeasible = true)
                if (lo > hi) return PassDelta(infeasible = true)
                if (lo != priorLo || hi != priorHi) wideBounds[v] = lo..hi
                continue
            }
            // Iterating the live members keeps hole carving proportional to their count.
            val remove = LongArrayList()
            var scanned = 0
            while (scanned < live.size) {
                val end = minOf(scanned + POLL_INTERVAL, live.size)
                for (k in scanned until end) {
                    val x = live.valueAt(k)
                    if (!r.contains(x)) remove.add(x)
                }
                cancellation.charge((end - scanned).toLong())
                if (cancellation()) return if (out == null) PassDelta() else PassDelta(domains = out)
                scanned = end
            }
            if (remove.isEmpty()) continue
            val next = dom.excludeValues(remove.toLongArray()) ?: return PassDelta(infeasible = true)
            (out ?: problem.rootIntDomains().also { out = it })[v] = next
        }
        // Clip each wide domain once, after accumulating the bounds proved for it.
        for ((v, range) in wideBounds) {
            if (cancellation()) break
            val dom = problem.rootIntDomain(v)
            val work = dom.boundRestrictionWork()
            val remaining = cancellation.admission?.quotaAvailable
            if (remaining != null && work > remaining) {
                cancellation.presolveBudget()?.activeInvocation?.interrupted = true
                continue
            }
            val raised = dom.withMinAtLeast(range.first)
            cancellation.charge(work)
            if (raised.min > range.last) return PassDelta(infeasible = true)
            val next = raised.withMaxAtMost(range.last)
            (out ?: problem.rootIntDomains().also { out = it })[v] = next
        }
        return if (out == null) PassDelta() else PassDelta(domains = out)
    }
}
