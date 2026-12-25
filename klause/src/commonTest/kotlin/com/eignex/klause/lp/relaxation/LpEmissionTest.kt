package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.lp.RelaxationProjection
import com.eignex.klause.lp.RelaxationProjectionProvider
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpEmissionTest {
    private fun emissionProblem(vararg factors: Factor, numBoolVars: Int = 1, numIntVars: Int = 1): Problem =
        Problem(numBoolVars, numIntVars, Array(numIntVars) { IntDomain(0, 10) }, arrayOf(*factors))

    // Both rows state that the first Boolean holds exactly when the first integer reaches `bound`.
    private fun reifiedIntRow(bound: Int): Linear =
        Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, bound)

    private fun reifiedDoubleRow(bound: Double): Linear = Linear.reified(
        Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(), doubleArrayOf(), LinearOp.GE, bound,
    )

    // Domains a test narrows and a pin it sets between refreshes.
    private class LiveDomains(problem: Problem) : RelaxationDomains {
        val ints = problem.finiteIntDomains()
        var pin: Boolean? = null

        override fun intDomain(varId: Int): IntDomain = ints[varId]
        override fun boolValue(varId: Int): Boolean? = pin
    }

    @Test
    fun `a scoped layout loses fixed status when its emissions are retracted`() {
        val problem = emissionProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5), numBoolVars = 0, numIntVars = 2,
        )
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))
        cache.refresh(RootDomains(problem), 1)
        assertTrue(cache.domainIndependent)

        cache.retract(0)

        assertFalse(cache.domainIndependent)
    }

    @Test
    fun `reified emissions read the live domain layout`() {
        val problem = emissionProblem(reifiedIntRow(8))
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))

        cache.refresh(RootDomains(problem), 0)

        assertFalse(cache.domainIndependent)
    }

    @Test
    fun `interrupted emission should charge materialized construction`() {
        val problem = emissionProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5), numBoolVars = 0, numIntVars = 2,
        )
        var cancelled = false
        val projections = FactorProjectionProviders(
            relaxation = RelaxationProjectionProvider {
                RelaxationProjection(RelaxationCapability.SOUND) { _, builder ->
                    builder.linearRow(LinearOp.GE, intArrayOf(0), longArrayOf(1), 0)
                    cancelled = true
                    builder.linearRow(LinearOp.GE, intArrayOf(1), longArrayOf(1), 0)
                }
            },
        ).prepare(problem)
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null, projections = projections))
        var work = 0L

        assertFailsWith<LpAssemblyCancelled> {
            cache.prepare(RootDomains(problem), 0, ExecutionControl { cancelled }) { work += it }
        }

        assertEquals(3L, work)
    }

    @Test
    fun `restored cached emissions should add no construction charge`() {
        val problem = emissionProblem(reifiedIntRow(8))
        val domains = LiveDomains(problem)
        val root = domains.ints[0]
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))
        cache.refresh(domains, 0)
        domains.ints[0] = root.withMinAtLeast(2)
        cache.refresh(domains, 1)
        domains.ints[0] = root
        var work = 0L

        cache.prepare(domains, 0, onWork = { work += it }).commit()

        assertEquals(0L, work)
    }

    @Test
    fun `emission cache should restore the enclosing emission on nested retracts`() {
        val problem = emissionProblem(reifiedIntRow(8))
        val domains = LiveDomains(problem)
        val rootDomain = domains.ints[0]
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))
        val root = cache.refresh(domains, 0)
        domains.ints[0] = rootDomain.withMinAtLeast(1)
        cache.refresh(domains, 1)
        val enclosingDomain = rootDomain.withMinAtLeast(2)
        domains.ints[0] = enclosingDomain
        val enclosing = cache.refresh(domains, 1)
        domains.ints[0] = rootDomain.withMinAtLeast(3)
        cache.refresh(domains, 2)

        cache.retract(1)
        domains.ints[0] = enclosingDomain
        val parent = cache.refresh(domains, 1)
        cache.retract(0)
        domains.ints[0] = rootDomain
        val ancestor = cache.refresh(domains, 0)

        assertSame(enclosing.emissions[1], parent.emissions[1])
        assertSame(root.emissions[1], ancestor.emissions[1])
    }

    @Test
    fun `stale prepared emission should fail to overwrite a later publication`() {
        val problem = emissionProblem(reifiedDoubleRow(8.0))
        val domains = LiveDomains(problem)
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))
        val root = cache.refresh(domains, 0)
        domains.pin = true
        val prepared = cache.prepare(domains, 1)
        domains.pin = null
        val later = cache.refresh(domains, 0)

        assertFailsWith<IllegalStateException> { prepared.commit() }

        assertSame(root.emissions[1], later.emissions[1])
        assertEquals(0, cache.depth)
    }

    @Test
    fun `changed live big M should retain the exact fresh row and its premises`() {
        val problem = emissionProblem(reifiedIntRow(8))
        val domains = LiveDomains(problem)
        val relaxer = CpToLpRelaxation(problem, null)
        val cache = LpEmissionCache(relaxer)
        cache.refresh(domains, 0)
        domains.ints[0] = domains.ints[0].withMinAtLeast(2)

        val child = cache.refresh(domains, 1)

        assertEquals(listOf(1), child.changed)
        val cached = assertNotNull(child.emissions[1].relaxation.model.authoritativeModel())
        val fresh = assertNotNull(relaxer.build(domains).model.authoritativeModel())
            .recentered(List(cached.n) { cached.column(it).origin })
        assertTrue(cached.copy(columns = List(fresh.numVars) { fresh.column(it) }).sameAuthority(fresh))
    }

    @Test
    fun `live reification should invalidate only its own source region`() {
        val problem = emissionProblem(
            reifiedDoubleRow(8.0), Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 2), numIntVars = 2,
        )
        val domains = LiveDomains(problem)
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))
        val root = cache.refresh(domains, 0)

        domains.pin = true
        val child = cache.refresh(domains, 1)

        assertEquals(listOf(1), child.changed)
        assertSame(root.emissions[2], child.emissions[2])
        assertEquals(-8.0, child.emissions[1].relaxation.model.doubleView!!.rhs[0])
    }

    @Test
    fun `cancelled refresh should leave the published ancestor unchanged`() {
        val problem = emissionProblem(reifiedDoubleRow(8.0))
        val domains = LiveDomains(problem)
        val cache = LpEmissionCache(CpToLpRelaxation(problem, null))
        val root = cache.refresh(domains, 0)
        domains.pin = true
        assertFailsWith<LpAssemblyCancelled> { cache.refresh(domains, 1, ExecutionControl { true }) }
        domains.pin = null

        val unchanged = cache.refresh(domains, 0)

        assertSame(root.emissions[1], unchanged.emissions[1])
        assertEquals(0, cache.depth)
    }
}
