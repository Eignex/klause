package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.toSortedLongArray

@InternalKlauseApi
fun BakedProblem.foldRootDeductionsIntoDomains(result: PropagationResult) {
    if (result !is PropagationResult.Implied) return
    val domains = foldedIntDomains
    result.forEachInt { v, value -> domains[v] = domains[v].withMinAtLeast(value).withMaxAtMost(value) }
    result.deductions.forEachIntMin { v, lo -> domains[v] = domains[v].withMinAtLeast(lo) }
    result.deductions.forEachIntMax { v, hi -> domains[v] = domains[v].withMaxAtMost(hi) }
    val holesByVar = MutableIntObjectMap<LongArrayList>()
    result.deductions.forEachIntHole { v, value -> holesByVar.getOrPut(v) { LongArrayList() }.add(value) }
    holesByVar.forEach { v, holes ->
        val sorted = holes.toSortedLongArray()
        domains[v] = requireNotNull(domains[v].excludeValues(sorted)) {
            "baked holes emptied domain $v despite an Implied bake"
        }
    }
    result.deductions.forEachIntSet { v, survivors -> domains[v] = intDomainFromSurvivors(survivors, settings.storage) }
}
