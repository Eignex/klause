package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem

@InternalKlauseApi
class RootIntDomainReader(private val problem: Problem) {
    var refuted = false
        private set

    fun readAll(): Array<IntDomain> = Array(problem.numIntVars, ::domain)

    val rootRefuted: Boolean
        get() = refuted || problem.hasEmptyRealDomain() || (problem as? BakedProblem)?.rootDomainsRefuted == true

    fun domain(variable: Int): IntDomain {
        val source = problem.declaredIntDomains
        val domain = source.rootDomainOrNull(variable)
        if (domain != null) return domain.withStorage(problem.settings.storage)

        refuted = true
        // An empty domain refutes the root. Keep its slot addressable for the refuted projection.
        val lower = source.bounds.lower(variable)
        return (source.statedOrNull(variable) ?: IntDomain(lower, lower)).withStorage(problem.settings.storage)
    }
}
