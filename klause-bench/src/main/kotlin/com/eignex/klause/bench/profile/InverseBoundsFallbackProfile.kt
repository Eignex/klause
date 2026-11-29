package com.eignex.klause.bench.profile

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.propagate
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File

internal object InverseBoundsFallbackProfile {
    @JvmStatic
    fun main(args: Array<String>) {
        require(args.isEmpty())
        File(requireNotNull(System.getenv("OUT")), "bounds-fallback.json").writeText(capture().toString())
    }

    internal fun capture(): JsonObject {
        val size = DEFAULT_DOMAIN_WALK_CAP.toInt() + 1
        val f = IntArray(size) { it }
        val g = IntArray(size) { size + it }
        val star = Array(size) { index -> if (index <= 1) IntDomain(0, index.toLong()) else twoValues(0, index.toLong()) }
        val domains = Array(2 * size) { variable ->
            val index = variable % size
            when {
                index == 0 -> IntDomain(0, size - 1L)
                variable == f[1] -> IntDomain(0, 2)
                variable == f[2] -> twoValues(0, 4)
                variable == g[1] || variable == g[2] -> IntDomain(0, 1)
                variable == g[4] -> IntDomain(0, 4).excludeValue(1)
                index == 3 || index == 4 -> IntDomain(0, 4).excludeValue(1).excludeValue(2)
                else -> star[index]
            }
        }
        val problem = Problem.of(0, domains.size, domains, arrayOf(Inverse(f, g)))
        check(f.all { i -> g.indices.all { j -> (j.toLong() in domains[i]) == (i.toLong() in domains[g[j]]) } })
        check(domains[f[0]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null)
        check(domains[g[0]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null)

        val first = PropagationState(problem, Assumptions.None)
        check(first.projection.propagators.single().propagate(first, 0))
        check(first.intDomains[g[3]].min == 3L)
        check(3L in first.intDomains[f[0]])

        val closure = problem.propagate() as PropagationResult.Implied
        var edgeRemoved = (closure.intMaxOrNullCompat(f[0]) ?: Long.MAX_VALUE) < 3L
        closure.forEachIntHole { id, value -> if (id == f[0] && value == 3L) edgeRemoved = true }
        closure.forEachIntSet { id, values -> if (id == f[0] && 3L !in values) edgeRemoved = true }
        check(edgeRemoved)

        return buildJsonObject {
            put("arity", size)
            put("domainWalkCap", DEFAULT_DOMAIN_WALK_CAP)
            put("forwardInitialSize", domains[f[0]].valueCount)
            put("backwardInitialSize", domains[g[0]].valueCount)
            put("backwardHallLowerBoundAfterFirstFire", first.intDomains[g[3]].min)
            put("forwardEdgeRemovedAtFixpoint", edgeRemoved)
        }
    }

    private fun twoValues(lo: Long, hi: Long): IntDomain {
        // The compact survivor representation avoids materializing the gap.
        return checkNotNull(IntDomain(lo, hi).excludeValues(LongArray((hi - lo - 1).toInt()) { lo + it + 1 }))
    }
}
