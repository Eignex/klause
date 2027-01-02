package com.eignex.klause.solver.portfolio
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.cut.CutSharing
import com.eignex.klause.lp.cut.SharedCut
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.portfolio.SharingMeter
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SharedCutPoolTest {

    private val problem = intProblem(
        Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 4),
        *Array(3) { IntDomain(0, 5) },
    )

    private fun relax(obj: LinearObjective): LpRelaxation =
        CpToLpRelaxation(problem, obj).build(PropagationSession(problem))

    private fun sharing(local: CutPool, rel: LpRelaxation) = object : CutSharing {
        override fun exportGlobalCuts(): List<SharedCut> =
            local.cuts().mapNotNull { if (it.global) SharedCut.fromCut(it, rel) else null }

        override fun importCuts(cuts: List<SharedCut>, origins: IntArray) {
            for (c in cuts) c.toCut(rel)?.let { local.add(it) }
        }
    }

    @Test
    fun `a global cut published by one arm should reach another arm`() {
        val rA = relax(LinearObjective(intCoefficients = longArrayOf(1, 0, 0)))
        val rB = relax(LinearObjective(intCoefficients = longArrayOf(0, 0, 1)))
        val pool = SharedCutPool()

        val localA = CutPool().apply {
            add(Cut(intArrayOf(rA.intColOf[0], rA.intColOf[1]), longArrayOf(1, 1), Relation.LE, 1, global = true))
        }
        PoolCutExchange(pool).exchange(sharing(localA, rA))

        val localB = CutPool()
        PoolCutExchange(pool).exchange(sharing(localB, rB))

        assertEquals(1, localB.size)
        val imported = localB.cuts().single()
        assertEquals(setOf(0, 1), imported.cols.map { rB.colVarId[it] }.toSet())
        assertEquals(Relation.LE, imported.rel)
        assertEquals(1, imported.rhs)
    }

    @Test
    fun `re-exchange should import nothing new and the pool should de-duplicate`() {
        val r = relax(LinearObjective(intCoefficients = longArrayOf(1, 0, 0)))
        val pool = SharedCutPool()
        val localA = CutPool().apply {
            add(Cut(intArrayOf(r.intColOf[0], r.intColOf[1]), longArrayOf(1, 1), Relation.LE, 1, global = true))
        }
        val exA = PoolCutExchange(pool)
        exA.exchange(sharing(localA, r))
        exA.exchange(sharing(localA, r))

        val localB = CutPool()
        val exB = PoolCutExchange(pool)
        exB.exchange(sharing(localB, r))
        val afterFirst = localB.size
        exB.exchange(sharing(localB, r))
        assertEquals(afterFirst, localB.size)
        assertEquals(1, afterFirst)
    }

    @Test
    fun `pool should drain since a cursor and ignore duplicate keys`() {
        val pool = SharedCutPool()
        val r = relax(LinearObjective(intCoefficients = longArrayOf(1, 1, 1)))
        val a = assertNotNull(
            SharedCut.fromCut(Cut(intArrayOf(0, 1), longArrayOf(1, 1), Relation.LE, 2, global = true), r),
        )
        val aGain = assertNotNull(
            SharedCut.fromCut(Cut(intArrayOf(1, 0), longArrayOf(1, 1), Relation.LE, 2, global = true), r),
        )
        val b = assertNotNull(
            SharedCut.fromCut(Cut(intArrayOf(0, 2), longArrayOf(2, 1), Relation.LE, 3, global = true), r),
        )
        pool.publish(listOf(a, aGain), origin = 3)
        pool.publish(listOf(b), origin = 4)

        val first = pool.drainSince(0)
        assertEquals(2, first.cuts.size)
        assertContentEquals(intArrayOf(3, 4), first.origins)
        assertTrue(pool.drainSince(first.cursor).cuts.isEmpty())
    }

    @Test
    fun `incremental cut export should emit only newly added global cuts`() {
        val r = relax(LinearObjective(intCoefficients = longArrayOf(1, 1, 1)))
        val pool = SharedCutPool()
        val localA = CutPool()
        val exportedCounts = mutableListOf<Int>()
        val sharingA = object : CutSharing {
            override fun exportGlobalCuts(): List<SharedCut> = localA.exportGlobalCuts()
            override fun exportNewGlobalCuts(): List<SharedCut> = localA.drainNewGlobalCuts().also {
                exportedCounts.add(it.size)
            }
            override fun importCuts(cuts: List<SharedCut>, origins: IntArray) {
                for (i in cuts.indices) cuts[i].toCut(r)?.let { localA.add(it, r, origins[i]) }
            }
        }
        val exA = PoolCutExchange(pool, origin = 1)

        localA.add(Cut(intArrayOf(r.intColOf[0], r.intColOf[1]), longArrayOf(1, 1), Relation.LE, 2, global = true), r)
        exA.exchange(sharingA)
        exA.exchange(sharingA)

        localA.add(Cut(intArrayOf(r.intColOf[1], r.intColOf[2]), longArrayOf(1, 1), Relation.LE, 3, global = true), r)
        exA.exchange(sharingA)
        exA.exchange(sharingA)

        assertEquals(listOf(1, 0, 1, 0), exportedCounts)
        assertEquals(2, localA.exportGlobalCuts().size)
        assertEquals(2, pool.drainSince(0).cuts.size)
    }

    @Test
    fun `evicting an unexported global cut should not retain it for later export`() {
        val r = relax(LinearObjective(intCoefficients = longArrayOf(1, 1, 1)))
        val local = CutPool(maxCuts = 1)
        local.add(Cut(intArrayOf(r.intColOf[0], r.intColOf[1]), longArrayOf(1, 1), Relation.LE, 2, global = true), r)
        local.retainMostActive(limit = 0)

        assertTrue(local.drainNewGlobalCuts().isEmpty())
    }
}
