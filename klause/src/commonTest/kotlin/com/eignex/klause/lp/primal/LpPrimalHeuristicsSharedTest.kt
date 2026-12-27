package com.eignex.klause.lp.primal

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpPrimalHeuristicsSharedTest {
    @Test
    fun `pinTowardLp rounds discrete coordinates according to rounding mode`() {
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 3)),
            factors = emptyList(),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L), intCoefficients = longArrayOf(1L))
        val cases = listOf(
            Triple(LpRoundingMode.UP, true, 2L),
            Triple(LpRoundingMode.DOWN, false, 1L),
        )
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val primal = DoubleArray(relaxation.model.n)
            primal[relaxation.boolColOf[0]] = 0.5
            primal[relaxation.intColOf[0]] = 1.5
            for ((mode, expectedBool, expectedInt) in cases) {
                val sample = session.withProbeInvocation(ExecutionControl.Never) {
                    pinTowardLp(problem, session, relaxation, mode) { col -> primal.getOrNull(col) }
                }
                session.popToLevel(0)
                val leaf = assertNotNull(sample)
                assertEquals(expectedBool, leaf.bools[0])
                assertEquals(expectedInt, leaf.ints[0])
            }
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `pinTowardLp breaks half ties toward guide assignment`() {
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 3)),
            factors = emptyList(),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L), intCoefficients = longArrayOf(1L))
        val guides = listOf(
            Sample(booleanArrayOf(false), longArrayOf(1L)),
            Sample(booleanArrayOf(true), longArrayOf(2L)),
        )
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val primal = DoubleArray(relaxation.model.n)
            primal[relaxation.boolColOf[0]] = 0.5
            primal[relaxation.intColOf[0]] = 1.5
            for (guide in guides) {
                val sample = session.withProbeInvocation(ExecutionControl.Never) {
                    pinTowardLp(
                        problem, session, relaxation, LpRoundingMode.NEAREST, guide = guide,
                    ) { col -> primal.getOrNull(col) }
                }
                session.popToLevel(0)
                val leaf = assertNotNull(sample)
                assertEquals(guide.bools[0], leaf.bools[0])
                assertEquals(guide.ints[0], leaf.ints[0])
            }
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runFeasibilityPump escapes repeated roundings via perturbation`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val stuckPrimal = DoubleArray(relaxation.model.n) { 0.4 }
            val rejected = listOf(0L, 0L)
            val seenTargets = ArrayList<List<Long>>()

            val witness = runFeasibilityPump(
                problem = problem,
                initialRelaxation = relaxation,
                initialPrimal = stuckPrimal,
                rounds = 5,
                maxRestarts = 2,
                minFlip = 1,
                randomSeed = 7L,
                stop = ExecutionControl.Never,
                solveDistanceLp = { _, _ -> relaxation to stuckPrimal },
                tryPinAndAccept = { _, intTarget, _, _ ->
                    val target = intTarget.toList()
                    seenTargets += target
                    if (target == rejected || target.sum() < 1L) {
                        PumpPinOutcome.Continue
                    } else {
                        PumpPinOutcome.Accepted(Sample(BooleanArray(0), intTarget.copyOf()))
                    }
                },
            )

            val found = assertNotNull(witness)
            assertEquals(rejected, seenTargets.first())
            assertNotEquals(rejected, found.ints.toList())
            assertTrue(found.ints.sum() >= 1L)
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runLpDiving updates primal guidance across steps to find a feasible leaf`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L, 1L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val initialPrimal = DoubleArray(relaxation.model.n)
            initialPrimal[relaxation.intColOf[0]] = 0.2
            initialPrimal[relaxation.intColOf[1]] = 0.4
            initialPrimal[relaxation.intColOf[2]] = 0.4
            initialPrimal[relaxation.intColOf[3]] = 0.4

            val steppedPrimal = DoubleArray(relaxation.model.n)
            steppedPrimal[relaxation.intColOf[0]] = 0.0
            steppedPrimal[relaxation.intColOf[1]] = 1.0
            steppedPrimal[relaxation.intColOf[2]] = 1.0
            steppedPrimal[relaxation.intColOf[3]] = 0.0
            val basis = Basis(IntArray(0), emptyArray())

            val saved = session.decisionLevel
            val found = session.withProbeInvocation(ExecutionControl.Never) {
                runLpDiving(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    initialPrimal = initialPrimal,
                    guide = null,
                    integralityTolerance = 1e-6,
                    maxSteps = 4,
                    stepIterations = 20,
                    stop = ExecutionControl.Never,
                    resolveLp = { _, _ ->
                        LpDiveStep.Optimal(FloatLpResult(basis, 2.0, DoubleArray(0), steppedPrimal, optimal = true))
                    },
                    completeLeaf = { snapshotDiscreteAssignment(session) },
                )
            }
            session.popToLevel(saved)

            assertEquals(listOf(0L, 1L, 1L, 0L), assertNotNull(found).ints.toList())
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runLpDiving aborts before leaf completion when scoped LP is infeasible`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L, 1L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val initialPrimal = DoubleArray(relaxation.model.n)
            initialPrimal[relaxation.intColOf[0]] = 0.2
            initialPrimal[relaxation.intColOf[1]] = 0.4
            initialPrimal[relaxation.intColOf[2]] = 0.4
            initialPrimal[relaxation.intColOf[3]] = 0.4

            var completedAfterInfeasible = false
            val saved = session.decisionLevel
            val aborted = session.withProbeInvocation(ExecutionControl.Never) {
                runLpDiving(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    initialPrimal = initialPrimal,
                    guide = null,
                    integralityTolerance = 1e-6,
                    maxSteps = 4,
                    stepIterations = 20,
                    stop = ExecutionControl.Never,
                    resolveLp = { _, _ -> LpDiveStep.Infeasible },
                    completeLeaf = {
                        completedAfterInfeasible = true
                        snapshotDiscreteAssignment(session)
                    },
                )
            }
            session.popToLevel(saved)

            assertNull(aborted)
            assertTrue(!completedAfterInfeasible, "LP infeasibility during dive must abort before leaf completion")
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runLpRins fixes agreeing columns and improves incumbent on disagreeing neighborhood`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.GE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 5L, 2L, 4L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val primal = DoubleArray(relaxation.model.n)
            primal[relaxation.intColOf[0]] = 1.0
            primal[relaxation.intColOf[1]] = 0.0
            primal[relaxation.intColOf[2]] = 0.5
            primal[relaxation.intColOf[3]] = 0.5
            val guide = Sample(BooleanArray(0), longArrayOf(1L, 0L, 0L, 1L))

            val improvedPrimal = DoubleArray(relaxation.model.n)
            improvedPrimal[relaxation.intColOf[0]] = 1.0
            improvedPrimal[relaxation.intColOf[1]] = 0.0
            improvedPrimal[relaxation.intColOf[2]] = 1.0
            improvedPrimal[relaxation.intColOf[3]] = 0.0
            val basis = Basis(IntArray(0), emptyArray())

            val saved = session.decisionLevel
            val improved = session.withProbeInvocation(ExecutionControl.Never) {
                runLpRins(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    primal = primal,
                    guide = guide,
                    cutoff = 5.0,
                    objectiveConstant = 0.0,
                    objectiveClosureTolerance = 1e-6,
                    agreementTolerance = rinsAgreementTolerance(),
                    integralityTolerance = 1e-6,
                    tuning = LpPrimalTuning.DEFAULT,
                    stop = ExecutionControl.Never,
                    resolveLp = { _, _ ->
                        assertEquals(1L, session.intDomain(0).min)
                        assertEquals(1L, session.intDomain(0).max)
                        assertEquals(0L, session.intDomain(1).min)
                        assertEquals(0L, session.intDomain(1).max)
                        LpDiveStep.Optimal(FloatLpResult(basis, 3.0, DoubleArray(0), improvedPrimal, optimal = true))
                    },
                    completeLeaf = { snapshotDiscreteAssignment(session) },
                )
            }
            session.popToLevel(saved)

            assertEquals(listOf(1L, 0L, 1L, 0L), assertNotNull(improved).ints.toList())
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runLpRins returns null when restricted sub LP bound cannot beat cutoff`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.GE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 5L, 2L, 4L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val primal = DoubleArray(relaxation.model.n)
            primal[relaxation.intColOf[0]] = 1.0
            primal[relaxation.intColOf[1]] = 0.0
            primal[relaxation.intColOf[2]] = 0.5
            primal[relaxation.intColOf[3]] = 0.5
            val guide = Sample(BooleanArray(0), longArrayOf(1L, 0L, 0L, 1L))

            val subPrimal = DoubleArray(relaxation.model.n)
            subPrimal[relaxation.intColOf[0]] = 1.0
            subPrimal[relaxation.intColOf[1]] = 0.0
            subPrimal[relaxation.intColOf[2]] = 1.0
            subPrimal[relaxation.intColOf[3]] = 0.0
            val basis = Basis(IntArray(0), emptyArray())

            val saved = session.decisionLevel
            val pruned = session.withProbeInvocation(ExecutionControl.Never) {
                runLpRins(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    primal = primal,
                    guide = guide,
                    cutoff = 3.0,
                    objectiveConstant = 0.0,
                    objectiveClosureTolerance = 1e-6,
                    agreementTolerance = rinsAgreementTolerance(),
                    integralityTolerance = 1e-6,
                    tuning = LpPrimalTuning.DEFAULT,
                    stop = ExecutionControl.Never,
                    resolveLp = { _, _ ->
                        LpDiveStep.Optimal(FloatLpResult(basis, 3.0, DoubleArray(0), subPrimal, optimal = true))
                    },
                    completeLeaf = { snapshotDiscreteAssignment(session) },
                )
            }
            session.popToLevel(saved)

            assertNull(pruned)
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `pinGuidedCrossover retains agreeing guide coordinates and moves differing columns toward LP`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 5L, 2L, 4L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val primal = DoubleArray(relaxation.model.n)
            primal[relaxation.intColOf[0]] = 0.8
            primal[relaxation.intColOf[1]] = 0.2
            primal[relaxation.intColOf[2]] = 0.9
            primal[relaxation.intColOf[3]] = 0.1
            val guide = Sample(BooleanArray(0), longArrayOf(1L, 0L, 0L, 1L))

            val crossed = session.withProbeInvocation(ExecutionControl.Never) {
                pinGuidedCrossover(problem, session, relaxation, primal, guide, ExecutionControl.Never)
            }
            session.popToLevel(0)

            assertEquals(listOf(1L, 0L, 1L, 0L), assertNotNull(crossed).ints.toList())
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runLpRens fixes integral columns and dives on fractional neighborhood`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.GE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 5L, 2L, 4L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val primal = DoubleArray(relaxation.model.n)
            primal[relaxation.intColOf[0]] = 1.0
            primal[relaxation.intColOf[1]] = 0.0
            primal[relaxation.intColOf[2]] = 0.5
            primal[relaxation.intColOf[3]] = 0.5
            val resolved = DoubleArray(relaxation.model.n)
            resolved[relaxation.intColOf[0]] = 1.0
            resolved[relaxation.intColOf[1]] = 0.0
            resolved[relaxation.intColOf[2]] = 1.0
            resolved[relaxation.intColOf[3]] = 0.0
            val basis = Basis(IntArray(0), emptyArray())

            val saved = session.decisionLevel
            val witness = session.withProbeInvocation(ExecutionControl.Never) {
                runLpRens(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    primal = primal,
                    guide = null,
                    cutoff = 5.0,
                    objectiveConstant = 0.0,
                    objectiveClosureTolerance = 1e-6,
                    integralityTolerance = 1e-6,
                    tuning = LpPrimalTuning.DEFAULT,
                    stop = ExecutionControl.Never,
                    resolveLp = { _, _ ->
                        assertEquals(1L, session.intDomain(0).min)
                        assertEquals(1L, session.intDomain(0).max)
                        assertEquals(0L, session.intDomain(1).min)
                        assertEquals(0L, session.intDomain(1).max)
                        LpDiveStep.Optimal(FloatLpResult(basis, 3.0, DoubleArray(0), resolved, optimal = true))
                    },
                    completeLeaf = { snapshotDiscreteAssignment(session) },
                )
            }
            session.popToLevel(saved)

            assertEquals(listOf(1L, 0L, 1L, 0L), assertNotNull(witness).ints.toList())
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `runLocalBranching appends Hamming neighborhood row around guide and improves incumbent`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.GE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 5L, 2L, 4L))
        val session = PropagationSession(problem)
        try {
            val relaxation = CpToLpRelaxation(problem, objective).build(session)
            val guide = Sample(BooleanArray(0), longArrayOf(1L, 0L, 0L, 1L))
            val improved = DoubleArray(relaxation.model.n)
            improved[relaxation.intColOf[0]] = 1.0
            improved[relaxation.intColOf[1]] = 0.0
            improved[relaxation.intColOf[2]] = 1.0
            improved[relaxation.intColOf[3]] = 0.0
            val basis = Basis(IntArray(0), emptyArray())
            val tuning = LpPrimalTuning.DEFAULT.copy(localBranchingMinBinaryCount = 4, localBranchingRadius = 2)
            var capturedRhs: Long? = null

            val saved = session.decisionLevel
            val witness = session.withProbeInvocation(ExecutionControl.Never) {
                runLocalBranching(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    guide = guide,
                    cutoff = 5.0,
                    objectiveConstant = 0.0,
                    objectiveClosureTolerance = 1e-6,
                    integralityTolerance = 1e-6,
                    tuning = tuning,
                    rowId = 99L,
                    stop = ExecutionControl.Never,
                    resolveWithRow = { row, _, _ ->
                        capturedRhs = row.rhs.exactLong()
                        LpDiveStep.Optimal(FloatLpResult(basis, 3.0, DoubleArray(0), improved, optimal = true))
                    },
                    resolveLp = { _, _ ->
                        LpDiveStep.Optimal(FloatLpResult(basis, 3.0, DoubleArray(0), improved, optimal = true))
                    },
                    completeLeaf = { snapshotDiscreteAssignment(session) },
                )
            }
            session.popToLevel(saved)

            // Guide has two 1-entries (vars 0, 3) and radius is 2 -> Hamming row rhs is radius - onesCount = 0.
            assertEquals(0L, capturedRhs)
            assertEquals(listOf(1L, 0L, 1L, 0L), assertNotNull(witness).ints.toList())
        } finally {
            session.releaseRetainedState()
        }
    }
}
