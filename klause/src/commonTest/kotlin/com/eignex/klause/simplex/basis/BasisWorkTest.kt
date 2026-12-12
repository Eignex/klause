package com.eignex.klause.simplex.basis

import com.eignex.koblas.SparseMatrix
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BasisWorkTest {
    @Test
    fun `operation phases should saturate independently of unit totals`() {
        for (kind in BasisOperationKind.entries) {
            val meter = BasisOperationMeter()
            meter.success(kind, Long.MAX_VALUE)
            val report = meter.snapshot()

            assertEquals(Long.MAX_VALUE, report.units)
            assertTrue(report.saturated)
            assertEquals(UNMEASURED_BASIS_WORK, meter.measuredUnits(kind))
        }
        for (phase in listOf(
            BasisPhaseWork(attempts = Long.MAX_VALUE, declines = 0),
            BasisPhaseWork(successes = Long.MAX_VALUE, declines = 0),
            BasisPhaseWork(declines = Long.MAX_VALUE),
        )) {
            assertTrue(BasisOperationWork(update = phase).saturated)
        }
    }

    @Test
    fun `a phase measurement should withhold saturated owner totals`() {
        val meter = BasisOperationMeter()
        meter.success(BasisOperationKind.BTRAN, Long.MAX_VALUE - 1L)

        meter.success(BasisOperationKind.REPAIR, 1L)

        assertEquals(UNMEASURED_BASIS_WORK, meter.measuredUnits(BasisOperationKind.BTRAN))
    }

    @Test
    fun `a phase measurement should withhold incomplete owner work`() {
        val meter = BasisOperationMeter()
        meter.success(BasisOperationKind.BTRAN, 5L)

        meter.declineUnknown(BasisOperationKind.FTRAN, 1L)

        assertEquals(UNMEASURED_BASIS_WORK, meter.measuredUnits(BasisOperationKind.BTRAN))
    }

    @Test
    fun `successful reuse should lower build work and reset phase totals`() {
        val source = ftSource("dense", 16)
        val basis = IntArray(16) { 15 - it }
        val solver = KotlinBasisSolver(source)
        assertTrue(solver.refactorize(basis))
        val fresh = assertNotNull(solver.basisWork.build)
        val rhs = IndexedVector(16).also { it.unit(3) }
        solver.ftran(rhs, 0.0)
        assertTrue(solver.basisWork.workSinceBuild > 0)

        assertTrue(solver.refactorize(basis))

        val reused = assertNotNull(solver.basisWork.build)
        assertEquals(1, reused.orderingAttempts)
        assertEquals(1, reused.reusedOrders)
        assertEquals(0, reused.fallbacks)
        assertEquals(reused.units, reused.installedBuildUnits)
        assertTrue(reused.units * 100 <= fresh.units * 95, "fresh=$fresh reused=$reused")
        assertEquals(0, solver.basisWork.workSinceBuild)
    }

    @Test
    fun `failed build should charge fallback work and keep only a reusable hint`() {
        val source = SparseMatrix.ofColumns(
            2,
            4,
            listOf(
                listOf(0 to 1.0),
                listOf(1 to 1.0),
                listOf(1 to 1.0),
                listOf(0 to 1.0, 1 to 1.0),
            ),
        )
        val solver = KotlinBasisSolver(source, denseDimensionLimit = 0)
        assertTrue(solver.refactorize(intArrayOf(0, 1)))

        assertTrue(solver.refactorize(intArrayOf(2, 3)))
        val fallback = assertNotNull(solver.basisWork.build)
        assertEquals(1, fallback.orderingAttempts)
        assertEquals(0, fallback.reusedOrders)
        assertEquals(1, fallback.fallbacks)
        assertTrue(fallback.units > assertNotNull(fallback.installedBuildUnits) / 2)

        assertTrue(!solver.refactorize(intArrayOf(0, 0)))
        val failed = assertNotNull(solver.basisWork.build)
        assertTrue(!failed.successful)
        assertEquals(null, failed.installedBuildUnits)
        assertEquals(1, failed.fallbacks)
        assertTrue(solver.singular)

        assertTrue(solver.refactorize(intArrayOf(0, 1)))
        val recovered = assertNotNull(solver.basisWork.build)
        assertEquals(1, recovered.orderingAttempts)
        assertTrue(recovered.successful)
    }

    @Test
    fun `operation work should retain prior solves after a fresh factorization`() {
        val source = ftSource("dense", 5)
        KotlinBasisSolver(source).use { solver ->
            assertTrue(solver.refactorize(IntArray(5) { it }))
            solver.ftran(IndexedVector(5).also { it.unit(0) }, 0.0)
            val before = solver.basisOperationWork

            assertTrue(solver.refactorize(IntArray(5) { it }))

            val after = solver.basisOperationWork
            assertTrue(after.units > before.units)
            assertEquals(2, after.refactorization.successes)
            assertEquals(before.ftran, after.ftran)
            assertEquals(after.ftran.units, solver.measuredOperationUnits(BasisOperationKind.FTRAN))
            assertEquals(0, solver.basisWork.workSinceBuild)
        }
    }
}
