package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.objective.BooleanObjectiveDelta
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

/**
 * Topologically ordered functional definitions over integer, Boolean, set-membership and element outputs. Sweeping
 * evaluates defined variables from free ones so local search repairs only the remaining constraints. Integer results
 * are clamped to their domains and an out-of-range element access leaves its output untouched, so affected factors
 * stay violated and the sweep cannot fabricate feasibility.
 */
class DefinitionalSweep internal constructor(
    // Every node's inputs are free vars or earlier nodes.
    private val nodes: List<SweepNode>,
) {
    private val intOutputs = DefinitionOutputRange()
    private val boolOutputs = DefinitionOutputRange()

    init {
        for (node in nodes) (if (node.outIsBool) boolOutputs else intOutputs).include(node.out)
    }

    private val maintainedBools: (Int) -> Boolean = run {
        val columns = boolOutputs.width
        val first = boolOutputs.first
        if (columns <= minOf(Int.MAX_VALUE.toLong(), 32L * boolOutputs.count)) {
            val outputs = Bits(columns.toInt())
            for (node in nodes) if (node.outIsBool) outputs.set((node.out.toLong() - first).toInt())
            val contains: (Int) -> Boolean = { id ->
                val offset = id.toLong() - first
                offset >= 0L && offset < outputs.size && outputs[offset.toInt()]
            }
            contains
        } else {
            val outputs = IntHashSet()
            for (node in nodes) if (node.outIsBool) outputs.add(node.out)
            val contains: (Int) -> Boolean = { id -> id in outputs }
            contains
        }
    }

    private val unitBooleanLinks: MutableIntObjectMap<IntArray> = run {
        val links = MutableIntObjectMap<IntArrayList>()
        for (node in nodes) {
            if (node !is SweepNode.BoolFold || node.ins.size != 1) continue
            val source = Lit.variable(node.ins[0])
            links.getOrPut(node.out) { IntArrayList() }.add(source)
            links.getOrPut(source) { IntArrayList() }.add(node.out)
        }
        MutableIntObjectMap<IntArray>(links.size).also { result ->
            links.forEach { variable, neighbors -> result.put(variable, neighbors.toIntArray()) }
        }
    }

    internal fun expandUnitBooleanScope(variables: IntArray, cancellation: ExecutionControl): IntArray? {
        if (variables.isEmpty() || unitBooleanLinks.isEmpty()) return variables
        val seen = IntHashSet()
        val result = IntArrayList()
        var visits = 0
        for (variable in variables) {
            if (visits++ % INITIALIZATION_BATCH == 0 && cancellation()) return null
            if (seen.add(variable)) result.add(variable)
        }
        var index = 0
        while (index < result.size) {
            if (visits++ % INITIALIZATION_BATCH == 0 && cancellation()) return null
            val neighbors = unitBooleanLinks[result[index++]] ?: continue
            for (neighbor in neighbors) {
                if (visits++ % INITIALIZATION_BATCH == 0 && cancellation()) return null
                if (seen.add(neighbor)) result.add(neighbor)
            }
        }
        return result.toIntArray()
    }

    /** Factory for sweeps inferred from the factor IR. */
    companion object {
        /** Sweep from source definition [hints]; competing outputs, cyclic cones and outputs admitting
         *  [SweepNode.NO_WRITE] stay searched. Null when nothing applies or [cancellation] stops it. */
        fun fromSource(
            problem: Problem,
            hints: List<DefinitionHint>,
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): DefinitionalSweep? = sourceDefinitionSweep(problem, hints, cancellation)

        /** Infers definitions from [problem], adding hinted literal channels, element results and div/mod
         *  outputs. Competing definitions and cyclic cones stay searched. */
        fun infer(
            problem: Problem,
            definedHints: IntArray = IntArray(0),
            boolFolds: List<BoolFoldDefinition> = emptyList(),
        ): DefinitionalSweep? = infer(problem, definedHints, boolFolds, ExecutionControl.Never)

        internal fun infer(
            problem: Problem,
            definedHints: IntArray,
            boolFolds: List<BoolFoldDefinition>,
            cancellation: ExecutionControl,
            clausesOnly: Boolean = false,
        ): DefinitionalSweep? {
            if (cancellation()) return null
            if (clausesOnly && definedHints.isEmpty()) return inferClauseFolds(problem, boolFolds, cancellation)
            val nodes = inferNodes(problem.factors, problem.numIntVars, definedHints, boolFolds, cancellation)
                ?: return null
            if (cancellation()) return null
            nodes += elementResultDefinitions(problem, definedHints, cancellation)
            if (cancellation()) return null
            nodes += divModDefinitions(problem, cancellation)
            if (cancellation()) return null
            nodes += wideDivModDefinitions(problem, cancellation)
            if (cancellation()) return null
            val ordered = literalDefinitions(problem, definedHints, nodes, cancellation)
            return if (cancellation() || ordered.isEmpty()) null else DefinitionalSweep(ordered)
        }

        private fun inferClauseFolds(
            problem: Problem,
            boolFolds: List<BoolFoldDefinition>,
            cancellation: ExecutionControl,
        ): DefinitionalSweep? {
            val factors = problem.numFactors.toLong()
            // The profile has already proved every row is a clause. Abs, Product, Power and the three extremum
            // passes cannot claim an output here. Preserve their inspection debit ahead of the source folds.
            if (cancellation.emptyDefinitionScans(6 * factors)) return null
            val nodes = ArrayList<SweepNode>(boolFolds.size)
            if (!nodes.appendBooleanFolds(boolFolds, cancellation)) return null
            // Element and the two div/mod passes precede the channel scan, which also visits the inferred nodes.
            if (cancellation.emptyDefinitionScans(4 * factors + nodes.size)) return null
            val ordered = orderedDefinitions(problem, nodes, cancellation)
            return if (cancellation() || ordered.isEmpty()) null else DefinitionalSweep(ordered)
        }

        private fun ExecutionControl.emptyDefinitionScans(visits: Long): Boolean {
            if (accounting == null && !workScheduled) return this()
            // A work owner can cancel on any visit, so charge one unit and check before advancing.
            var remaining = visits
            while (remaining > 0) {
                if (definitionStopped()) return true
                remaining--
            }
            return this()
        }

        internal fun withSource(
            problem: Problem,
            inferred: DefinitionalSweep?,
            hints: List<DefinitionHint>,
            cancellation: ExecutionControl,
        ): DefinitionalSweep? {
            if (cancellation()) return null
            if (hints.isEmpty()) return inferred
            val source = fromSource(problem, hints, cancellation)
            if (cancellation()) return null
            val integerOutputs = IntHashSet()
            val booleanOutputs = IntHashSet()
            for (hint in hints) {
                if (cancellation.definitionStopped()) return null
                (if (hint is DefinitionHint.Boolean) booleanOutputs else integerOutputs).add(hint.output)
            }
            val nodes = ArrayList<SweepNode>()
            for (node in inferred?.nodes.orEmpty()) {
                if (cancellation.definitionStopped()) return null
                if (node.out !in (if (node.outIsBool) booleanOutputs else integerOutputs)) nodes += node
            }
            nodes.addAll(source?.nodes.orEmpty())
            val ordered = orderedDefinitions(problem, nodes, cancellation)
            return if (cancellation() || ordered.isEmpty()) null else DefinitionalSweep(ordered)
        }

        /**
         * Infers definitions from the factor IR: integer [Abs], `Product` and integer-base [Power] outputs, plus
         * hinted linear equalities, extrema and affine indexes. An unhinted equality is never oriented, since it
         * could derive a decision var to an infeasible value. A var claimed twice or by its own cone stays searched;
         * null when nothing is definable.
         */
        fun infer(
            factors: Array<Factor>,
            numIntVars: Int,
            definedHints: IntArray = IntArray(0),
            boolFolds: List<BoolFoldDefinition> = emptyList(),
        ): DefinitionalSweep? = infer(factors, numIntVars, definedHints, boolFolds, ExecutionControl.Never)

        internal fun infer(
            factors: Array<Factor>,
            numIntVars: Int,
            definedHints: IntArray,
            boolFolds: List<BoolFoldDefinition>,
            cancellation: ExecutionControl,
        ): DefinitionalSweep? = inferNodes(factors, numIntVars, definedHints, boolFolds, cancellation)
            ?.takeIf { it.isNotEmpty() }
            ?.let(::DefinitionalSweep)

        private fun inferNodes(
            factors: Array<Factor>,
            numIntVars: Int,
            definedHints: IntArray,
            boolFolds: List<BoolFoldDefinition>,
            cancellation: ExecutionControl,
        ): ArrayList<SweepNode>? {
            if (cancellation()) return null
            val def = arrayOfNulls<Factor>(numIntVars)
            val defOut = IntArray(numIntVars) { -1 } // for a Linear definer, the output var's index
            val overDefined = BooleanArray(numIntVars)
            fun claim(v: Int, f: Factor, outIdx: Int) {
                if (v !in 0 until numIntVars) return
                if (def[v] != null || overDefined[v]) {
                    def[v] = null
                    overDefined[v] = true
                } else {
                    def[v] = f
                    defOut[v] = outIdx
                }
            }
            for (factor in factors) {
                if (cancellation.definitionStopped()) return null
                if (factor is Abs && factor.isSimpleInteger) claim(factor.result, factor, -1)
            }
            val isProductResult = BooleanArray(numIntVars)
            for (f in factors) {
                if (cancellation.definitionStopped()) return null
                if (f is Product && f.isInteger) {
                    claim(f.result, f, -1)
                    if (f.result in 0 until numIntVars) isProductResult[f.result] = true
                }
            }
            for (f in factors) {
                if (cancellation.definitionStopped()) return null
                if (f is Power && f.base is Power.Coordinate.Integer) {
                    val output = (f.result as Power.Coordinate.Integer).id.index
                    claim(output, f, -1)
                    if (output in 0 until numIntVars) isProductResult[output] = true
                }
            }
            if (definedHints.isNotEmpty()) {
                val hinted = BooleanArray(numIntVars)
                for (v in definedHints) {
                    if (cancellation.definitionStopped()) return null
                    if (v in 0 until numIntVars) hinted[v] = true
                }
                // A hinted sum is derived only atop a product cone: its sole non-product occurrence is its definer
                // and every summand is a product result. Otherwise deriving it removes feasibility-critical
                // decision vars from search and stalls repair.
                val nonProductOcc = IntArray(numIntVars)
                for (f in factors) {
                    if (cancellation.definitionStopped()) return null
                    for (v in f.intVars) {
                        if (cancellation.definitionStopped()) return null
                        if (v in 0 until numIntVars) {
                            if (!(f is Product && f.isInteger) && f !is Power) nonProductOcc[v]++
                        }
                    }
                }
                for (f in factors) {
                    if (cancellation.definitionStopped()) return null
                    if (f !is Linear || !f.isPlainIntegerRow || f.op != LinearOp.EQ) continue
                    val row = f.integerConstants ?: continue
                    val j = f.vars.indices.firstOrNull {
                        if (cancellation.definitionStopped()) return null
                        hinted[f.vars[it]] && (row.coeff(it) == 1L || row.coeff(it) == -1L) &&
                            nonProductOcc[f.vars[it]] == 1 &&
                            f.vars.indices.all { k ->
                                if (cancellation.definitionStopped()) return null
                                k == it || isProductResult[f.vars[k]]
                            }
                    }
                    if (j != null) claim(f.vars[j], f, j)
                }
                for (definition in affineIndexDefinitions(factors, numIntVars, definedHints, cancellation)) {
                    claim(definition.variable, definition.factor, definition.outputIndex)
                }
            }
            if (cancellation()) return null
            val extrema = extremumDefinitions(factors, numIntVars, definedHints, cancellation)
            if (cancellation()) return null
            val priorDefinitions = def.copyOf()
            val extremumOutputs = BooleanArray(numIntVars)
            for (definition in extrema) {
                if (cancellation.definitionStopped()) return null
                extremumOutputs[definition.variable] = true
                if (priorDefinitions[definition.variable] !== definition.factor) {
                    claim(definition.variable, definition.factor, definition.outputIndex)
                }
            }
            if (cancellation()) return null
            val nodes = ArrayList<SweepNode>(boolFolds.size)
            val state = ByteArray(numIntVars) // 0 unseen, 1 on-stack, 2 done
            val cyclic = BooleanArray(numIntVars)
            fun visit(v: Int) {
                if (cancellation.definitionStopped()) return
                if (v < 0 || v >= numIntVars || state[v].toInt() == 2) return
                if (state[v].toInt() == 1) {
                    cyclic[v] = true
                    return
                }
                val f = def[v] ?: return
                state[v] = 1
                val node: FunctionalObjective.Node
                val inputs: IntArray
                if (f is Product) {
                    visit(f.a)
                    if (cancellation()) return
                    visit(f.b)
                    if (cancellation()) return
                    node = FunctionalObjective.Times(
                        v,
                        FunctionalObjective.Operand.v(f.a),
                        FunctionalObjective.Operand.v(f.b),
                    )
                    inputs = intArrayOf(f.a, f.b)
                } else if (f is Abs) {
                    visit(f.operand)
                    if (cancellation()) return
                    node = FunctionalObjective.Abs(v, FunctionalObjective.Operand.v(f.operand))
                    inputs = intArrayOf(f.operand)
                } else if (f is Power) {
                    val input = (f.base as Power.Coordinate.Integer).id.index
                    visit(input)
                    if (cancellation()) return
                    node = FunctionalObjective.Power(v, FunctionalObjective.Operand.v(input), f.exponent)
                    inputs = intArrayOf(input)
                } else if (f is ArrayMinMax) {
                    for (input in f.xs) {
                        if (cancellation.definitionStopped()) return
                        visit(input)
                    }
                    node = FunctionalObjective.Extreme(
                        v,
                        Array(f.xs.size) { FunctionalObjective.Operand.v(f.xs[it]) },
                        f.max,
                    )
                    inputs = f.xs
                } else {
                    val lin = f as Linear
                    val linRow = checkNotNull(lin.integerConstants) { "a claimed definition is an integer row" }
                    val j = defOut[v]
                    val ins = ArrayList<FunctionalObjective.Operand>(lin.vars.size - 1)
                    val inc = LongArrayList(lin.vars.size - 1)
                    for (k in lin.vars.indices) {
                        if (cancellation.definitionStopped()) return
                        if (k != j) {
                            visit(lin.vars[k])
                            ins.add(FunctionalObjective.Operand.v(lin.vars[k]))
                            inc.add(linRow.coeff(k))
                        }
                    }
                    node = FunctionalObjective.Lin(
                        v,
                        linRow.coeff(j),
                        inc.toLongArray(),
                        ins.toTypedArray(),
                        linRow.bound,
                    )
                    inputs = IntArray(ins.size) { lin.vars[if (it < j) it else it + 1] }
                }
                if (cancellation()) return
                if (inputs.any { it in cyclic.indices && cyclic[it] }) cyclic[v] = true
                if (!cyclic[v]) nodes.add(SweepNode.IntDef(node, inputs, extremumOutputs[v]))
                state[v] = 2
            }
            for (v in 0 until numIntVars) {
                if (cancellation.definitionStopped()) return null
                visit(v)
            }
            // Bool AND/OR definitions supplied by the front-end (e.g. OPB Tseitin product indicators),
            // which the factor IR alone can't recover from the reified clauses. Appended after the int
            // cone; callers list them so an input fold precedes any fold that reads it.
            if (!nodes.appendBooleanFolds(boolFolds, cancellation)) return null
            return if (cancellation()) null else nodes
        }

        private fun MutableList<SweepNode>.appendBooleanFolds(
            boolFolds: List<BoolFoldDefinition>,
            cancellation: ExecutionControl,
        ): Boolean {
            for (fold in boolFolds) {
                if (cancellation.definitionStopped()) return false
                for (i in fold.literalValues.indices) if (cancellation.definitionStopped()) return false
                add(SweepNode.BoolFold(fold))
            }
            return true
        }
    }

    /** Incremental view of [objective] over this sweep's definitions, or null when none applies. */
    fun functionalObjective(objective: LinearObjective): IncrementalObjective? =
        functionalObjective(objective, ExecutionControl.Never)

    internal fun functionalObjective(
        objective: LinearObjective,
        cancellation: ExecutionControl,
        captureBooleanCosts: Boolean = false,
        compactBoolean: Boolean = false,
    ): IncrementalObjective? {
        if (cancellation()) return null
        for (coefficient in objective.realCoefficientValues) {
            cancellation.charge(1)
            if (cancellation() || coefficient != 0.0) return null
        }
        val integers = IntArrayList()
        val booleans = IntArrayList()
        for (id in objective.intCoefficientValues.indices) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (objective.intCoefficientValues[id] != 0L) integers.add(id)
        }
        for (id in objective.boolWeightValues.indices) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (objective.boolWeightValues[id] != 0L) booleans.add(id)
        }
        return functionalObjective(
            integers.toIntArray(),
            LongArray(integers.size) { objective.intCoefficientValues[integers[it]] },
            objective.constant,
            true,
            booleans.toIntArray(),
            LongArray(booleans.size) { objective.boolWeightValues[booleans[it]] },
            cancellation,
            captureBooleanCosts,
            objective.takeIf { compactBoolean && integers.size == 0 && nodes.all { it is SweepNode.BoolFold } },
        )
    }

    /**
     * Objective `Σ termCoeffs·terms + Σ boolTermCoeffs·[boolTerm holds] + constant` over this sweep's cones, so
     * local search descends it on the leaf vars. Null when no term is defined here or a reachable definition has
     * no exact evaluator.
     */
    fun functionalObjective(
        terms: IntArray,
        termCoeffs: LongArray,
        constant: Long,
        minimize: Boolean,
        boolTerms: IntArray = emptyIntArray(),
        boolTermCoeffs: LongArray = emptyLongArray(),
    ): IncrementalObjective? = functionalObjective(
        terms,
        termCoeffs,
        constant,
        minimize,
        boolTerms,
        boolTermCoeffs,
        ExecutionControl.Never,
        false,
    )

    private fun functionalObjective(
        terms: IntArray,
        termCoeffs: LongArray,
        constant: Long,
        minimize: Boolean,
        boolTerms: IntArray,
        boolTermCoeffs: LongArray,
        cancellation: ExecutionControl,
        captureBooleanCosts: Boolean,
        compactBooleanObjective: LinearObjective? = null,
    ): IncrementalObjective? {
        if (cancellation()) return null
        val intDefinitions = intOutputs.slots()
        val boolDefinitions = boolOutputs.slots()
        for ((index, node) in nodes.withIndex()) {
            cancellation.charge(1)
            if (cancellation()) return null
            (if (node.outIsBool) boolDefinitions else intDefinitions)[node.out] = index
        }
        var defined = false
        for (term in terms) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (intDefinitions[term] >= 0) defined = true
        }
        for (term in boolTerms) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (boolDefinitions[term] >= 0) defined = true
        }
        if (!defined) return null
        val reachable = Bits(nodes.size)
        fun reached(index: Int): Boolean = index >= 0 && reachable[index]
        val leaves = IntArrayList()
        val boolLeaves = IntArrayList()
        val seenLeaves = IntHashSet()
        val seenBoolLeaves = IntHashSet()
        val work = LongArrayList()
        repeat(terms.size) {
            cancellation.charge(1)
            if (cancellation()) return null
        }
        repeat(boolTerms.size) {
            cancellation.charge(1)
            if (cancellation()) return null
        }
        var pendingIntTerms = terms.size
        var pendingBoolTerms = boolTerms.size
        while (work.size > 0 || pendingBoolTerms > 0 || pendingIntTerms > 0) {
            cancellation.charge(1)
            if (cancellation()) return null
            // Unread objective roots sit below any descendants on the stack.
            val reference = when {
                work.size > 0 -> work.last().also { work.truncateTo(work.size - 1) }
                pendingBoolTerms > 0 -> (boolTerms[--pendingBoolTerms].toLong() shl 1) or 1
                else -> terms[--pendingIntTerms].toLong() shl 1
            }
            val index = (if (reference and 1L != 0L) boolDefinitions else intDefinitions)[(reference shr 1).toInt()]
            if (index < 0 || reached(index)) continue
            reachable.set(index)
            val definition = nodes[index]
            if (!definition.supportsObjective()) return null
            for (input in definition.intInputs) {
                cancellation.charge(1)
                if (cancellation()) return null
                work.add(input.toLong() shl 1)
            }
            definition.forEachBooleanInput { input ->
                cancellation.charge(1)
                if (cancellation()) return null
                work.add((input.toLong() shl 1) or 1)
            }
        }
        val compactFolds = compactBooleanObjective?.let { ArrayList<BoolFoldDefinition>(reachable.cardinality()) }
        val cone = ArrayList<SweepNode>(if (compactFolds == null) reachable.cardinality() else 0)
        for (node in nodes) {
            cancellation.charge(1)
            if (cancellation()) return null
            val selected = (if (node.outIsBool) boolDefinitions else intDefinitions)[node.out]
            if (!reached(selected)) continue
            if (!node.supportsObjective()) return null
            if (compactFolds != null) compactFolds.add((node as SweepNode.BoolFold).definition) else cone.add(node)
            for (input in node.intInputs) {
                cancellation.charge(1)
                if (cancellation()) return null
                if (!reached(intDefinitions[input]) && seenLeaves.add(input)) leaves.add(input)
            }
            node.forEachBooleanInput { input ->
                cancellation.charge(1)
                if (cancellation()) return null
                if (!reached(boolDefinitions[input]) && seenBoolLeaves.add(input)) boolLeaves.add(input)
            }
        }
        for (term in terms) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (!reached(intDefinitions[term]) && seenLeaves.add(term)) leaves.add(term)
        }
        for (term in boolTerms) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (!reached(boolDefinitions[term]) && seenBoolLeaves.add(term)) boolLeaves.add(term)
        }
        val deltaTermsFit = compactFolds == null ||
            BooleanObjectiveDelta.supportsTerms(boolTerms.size, compactFolds.size)
        val result = FunctionalObjective(
            terms, termCoeffs, constant, minimize, emptyList(), leaves.toIntArray(),
            if (deltaTermsFit) boolTerms else emptyIntArray(),
            if (deltaTermsFit) boolTermCoeffs else emptyLongArray(),
            emptyList(), boolLeaves.toIntArray(), cone,
            booleanCostSweep = if (captureBooleanCosts) {
                completeBooleanCostSweep(terms, boolTerms, boolTermCoeffs, cancellation)
            } else null,
            compactFolds = compactFolds.orEmpty(),
            booleanTerms = compactBooleanObjective,
        )
        return if (cancellation()) null else result
    }

    private fun completeBooleanCostSweep(
        terms: IntArray,
        boolTerms: IntArray,
        coefficients: LongArray,
        cancellation: ExecutionControl,
    ): DefinitionalSweep? {
        if (terms.isNotEmpty() || nodes.size !in 1..250_000 || boolTerms.size > 250_000) return null
        val priced = IntHashSet()
        for (i in boolTerms.indices) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (boolTerms[i] !in 0 until 1_000_000) return null
            if (coefficients[i] != 0L) priced.add(boolTerms[i])
        }
        val outputs = IntHashSet()
        for (node in nodes) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (node !is SweepNode.BoolFold || node.out !in priced || !outputs.add(node.out)) return null
        }
        if (outputs.size != priced.size) return null
        var readers = 0
        for (node in nodes) {
            val fold = node as SweepNode.BoolFold
            for (literal in fold.ins) {
                cancellation.charge(1)
                if (cancellation()) return null
                val input = Lit.variable(literal)
                if (input !in 0 until 1_000_000 || input in outputs || ++readers > 2_000_000) return null
            }
        }
        return this
    }

    /** One evaluable definition `out = f(inputs)` with its read-set exposed for cone indexing. */
    sealed interface SweepNode {
        /** The defined output var id ([outIsBool] selects the value space). */
        val out: Int

        /** Whether [out] lives in the bool var space. */
        val outIsBool: Boolean

        /** Int vars read by [eval] (cone-index edges). */
        val intInputs: IntArray

        /** Bool vars read by [eval] (cone-index edges). */
        val boolInputs: IntArray

        /** Compute the defined value from current values — bools encoded 0/1, int results
         *  domain-clamped — or [NO_WRITE] when the definition cannot fire (element index out
         *  of range). */
        fun eval(assignment: Assignment, domains: Array<IntDomain>): Long

        /** Evaluate and write the defined var. */
        fun apply(assignment: Assignment, domains: Array<IntDomain>) {
            val v = eval(assignment, domains)
            if (v == NO_WRITE) return
            if (outIsBool) assignment.setBool(out, v != 0L) else assignment.setInt(out, v)
        }

        /** Shared [SweepNode] constants. */
        companion object {
            /** Sentinel: the definition cannot fire; leave the output untouched. */
            const val NO_WRITE: Long = Long.MIN_VALUE
        }

        /** An int definition from the functional-objective node algebra (abs / min / max /
         *  times / plus / power / lin_eq), domain-clamped. */
        class IntDef internal constructor(
            internal val node: FunctionalObjective.Node,
            override val intInputs: IntArray,
            internal val inverseRepair: Boolean = false,
        ) : SweepNode {
            override val out: Int get() = node.out
            override val outIsBool: Boolean get() = false
            override val boolInputs: IntArray get() = emptyIntArray()
            override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long =
                domains[node.out].clamp(node.compute { id -> assignment.intValue(id) })
        }

        /** `out ↔ (Σ coeffs·vars ⟨op⟩ rhs)` — every `int_*_reif` / `int_lin_*_reif` shape as a
         *  linear comparison over int vars; strict forms are normalized into LE/GE at build. */
        class CmpReif(
            /** The defined output var id. */
            override val out: Int,
            private val coeffs: LongArray,
            private val vars: IntArray,
            private val rhs: Long,
            private val op: LinearOp,
        ) : SweepNode {
            override val outIsBool: Boolean get() = true
            override val intInputs: IntArray get() = vars
            override val boolInputs: IntArray get() = emptyIntArray()
            override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
                var sum = 0L
                for (k in vars.indices) sum += coeffs[k] * assignment.intValue(vars[k])
                val holds = when (op) {
                    LinearOp.LE -> sum <= rhs
                    LinearOp.GE -> sum >= rhs
                    LinearOp.EQ -> sum == rhs
                    LinearOp.NE -> sum != rhs
                }
                return if (holds) 1L else 0L
            }
        }

        /** `out ↔ (x ∈ values)` for a constant literal set ([values] sorted ascending). */
        class SetInReif(
            /** The defined output var id. */
            override val out: Int,
            private val x: Int,
            private val values: LongArray,
        ) : SweepNode {
            override val outIsBool: Boolean get() = true
            override val intInputs: IntArray = intArrayOf(x)
            override val boolInputs: IntArray get() = emptyIntArray()
            override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
                val v = assignment.intValue(x)
                var lo = 0
                var hi = values.size - 1
                while (lo <= hi) {
                    val mid = (lo + hi) ushr 1
                    val m = values[mid]
                    when {
                        m == v -> return 1L
                        m < v -> lo = mid + 1
                        else -> hi = mid - 1
                    }
                }
                return 0L
            }
        }

        /** `out = bool2int(b)`. */
        class Bool2Int(
            /** The defined output var id. */
            override val out: Int,
            private val b: Int,
        ) : SweepNode {
            override val outIsBool: Boolean get() = false
            override val intInputs: IntArray get() = emptyIntArray()
            override val boolInputs: IntArray = intArrayOf(b)
            override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long =
                domains[out].clamp(if (assignment.boolValue(b)) 1L else 0L)
        }

        /** `out ↔ ⋀ ins` or `out ↔ ⋁ ins` over polarity-encoded [Lit] literals. */
        class BoolFold internal constructor(internal val definition: BoolFoldDefinition) : SweepNode {
            /** A fold with output [out] and signed inputs [ins]. */
            constructor(out: Int, ins: IntArray, isAnd: Boolean) :
                this(BoolFoldDefinition(out, ins, isAnd))

            override val out: Int get() = definition.out
            internal val ins: IntArray get() = definition.literalValues
            internal val isAnd: Boolean get() = definition.isAnd
            override val outIsBool: Boolean get() = true
            override val intInputs: IntArray get() = emptyIntArray()
            override val boolInputs: IntArray get() = IntArray(ins.size) { Lit.variable(ins[it]) }
            override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long = compute(assignment::boolValue)

            internal inline fun compute(boolValue: (Int) -> Boolean): Long = definition.objectiveValue(boolValue)
        }

        /** `out = arr[idx − offset]` over a var array ([arrVars]) or constant table ([arrConsts]).
         *  An out-of-range index yields [NO_WRITE] (the factor stays violated). */
        class ElementDef(
            /** The defined output var id. */
            override val out: Int,
            private val idx: Int,
            private val arrVars: IntArray?,
            private val arrConsts: LongArray?,
            private val offset: Int,
        ) : SweepNode {
            override val outIsBool: Boolean get() = false
            override val intInputs: IntArray =
                if (arrVars != null) intArrayOf(idx) + arrVars else intArrayOf(idx)
            override val boolInputs: IntArray get() = emptyIntArray()
            internal val indexVar: Int get() = idx
            internal val indexOffset: Int get() = offset
            internal val isVariableArray: Boolean get() = arrVars != null
            internal val arraySize: Int get() = arrVars?.size ?: arrConsts?.size ?: 0
            internal fun entryAt(position: Int): Long =
                arrVars?.get(position)?.toLong() ?: checkNotNull(arrConsts)[position]
            internal fun reads(variable: Int, assignment: Assignment): Boolean {
                if (variable == idx) return true
                val vars = arrVars ?: return false
                val index = assignment.intValue(idx)
                return index >= offset && index < offset.toLong() + vars.size &&
                    vars[(index - offset).toInt()] == variable
            }
            internal fun compute(intOf: (Int) -> Long): Long {
                val index = intOf(idx)
                val vars = arrVars
                val consts = arrConsts
                return when {
                    vars != null && index >= offset && index < offset.toLong() + vars.size ->
                        intOf(vars[(index - offset).toInt()])
                    consts != null && index >= offset && index < offset.toLong() + consts.size ->
                        consts[(index - offset).toInt()]
                    else -> NO_WRITE
                }
            }
            override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
                val index = assignment.intValue(idx)
                val vars = arrVars
                val consts = arrConsts
                val v = when {
                    vars != null && index >= offset && index < offset.toLong() + vars.size ->
                        assignment.intValue(vars[(index - offset).toInt()])
                    consts != null && index >= offset && index < offset.toLong() + consts.size ->
                        consts[(index - offset).toInt()]
                    else -> return NO_WRITE
                }
                return domains[out].clamp(v)
            }
        }
    }

    internal fun sweepPinned(
        assignment: Assignment,
        domains: Array<IntDomain>,
        factors: Array<out Factor>,
        assumptions: Assumptions,
    ) {
        pinnedSteps(assignment, domains, factors, assumptions).forEach { }
    }

    internal fun pinnedSteps(
        assignment: Assignment,
        domains: Array<IntDomain>,
        factors: Array<out Factor>,
        assumptions: Assumptions,
    ): Sequence<Unit> = sequence {
        val effective = if (assumptions.intKeys.isEmpty()) domains else domains.copyOf()
        yield(Unit)
        for (i in assumptions.intKeys.indices) {
            val value = assumptions.intValues[i]
            effective[assumptions.intKeys[i]] = IntDomain(value, value)
            if ((i + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
        }
        yieldAll(sweepSteps(assignment, effective, factors) { assumptions.isFrozenBool(it) })
    }

    /** Number of swept definitions. */
    val size: Int get() = nodes.size

    internal fun searchingChannels(
        values: Boolean,
        predicates: Boolean,
        cancellation: ExecutionControl,
    ): DefinitionalSweep? {
        val retained = ArrayList<SweepNode>(nodes.size)
        for (node in nodes) {
            if (cancellation.definitionStopped()) return null
            val valueChannel = node is LiteralIntDefinition || node is SweepNode.Bool2Int ||
                node is ElementResultDefinition || node is SweepNode.ElementDef
            val predicateChannel = node is CapturedBooleanDefinition || node is UnaryPredicateDefinition ||
                node is SweepNode.CmpReif || node is SweepNode.SetInReif
            if (!((values && valueChannel) || (predicates && predicateChannel))) retained += node
        }
        return if (cancellation() || retained.isEmpty()) null else DefinitionalSweep(retained)
    }

    /** Build the per-move invariant index over these nodes. */
    fun network(numIntVars: Int, numBoolVars: Int): InvariantNetwork = InvariantNetwork(nodes, numIntVars, numBoolVars)

    internal fun networkPreparation(numIntVars: Int, numBoolVars: Int): Sequence<InvariantNetwork?> =
        InvariantNetwork.preparation(nodes, numIntVars, numBoolVars)

    /**
     * Evaluates every defined var bottom-up from [assignment], then sets each reified-linear aux Boolean in
     * [factors] that no node maintains and [frozenBool] leaves free to the truth of its row. Factors reading a
     * defined var stay searched; callers must recompute incremental solver state afterwards.
     */
    fun sweep(
        assignment: Assignment,
        domains: Array<IntDomain>,
        factors: Array<out Factor> = emptyArray(),
        frozenBool: (Int) -> Boolean = { false },
    ) {
        sweepSteps(assignment, domains, factors, frozenBool).forEach { }
    }

    private fun sweepSteps(
        assignment: Assignment,
        domains: Array<IntDomain>,
        factors: Array<out Factor>,
        frozenBool: (Int) -> Boolean,
    ): Sequence<Unit> = sequence {
        for (i in nodes.indices) {
            if (i % INITIALIZATION_BATCH == 0) yield(Unit)
            val n = nodes[i]
            if (n.outIsBool && frozenBool(n.out)) continue
            n.apply(assignment, domains)
        }
        for (i in factors.indices) {
            if (i % INITIALIZATION_BATCH == 0) yield(Unit)
            val f = factors[i]
            if (f !is Linear || !f.isReifiedIntegerRow) continue
            val aux = f.activatorBoolVar
            if (maintainedBools(aux)) continue
            if (frozenBool(aux)) continue
            val row = f.integerConstants
            val holds = if (row != null) {
                var sum = 0L
                for (k in f.vars.indices) sum += row.coeff(k) * assignment.intValue(f.vars[k])
                when (f.op) {
                    LinearOp.LE -> sum <= row.bound
                    LinearOp.GE -> sum >= row.bound
                    LinearOp.EQ -> sum == row.bound
                    LinearOp.NE -> sum != row.bound
                }
            } else {
                val wide = f.wideConstants ?: continue
                var sum = BIG_ZERO
                for (k in f.vars.indices) sum += wide.exactCoeff(k) * bigIntOf(assignment.intValue(f.vars[k]))
                when (f.op) {
                    LinearOp.LE -> sum <= wide.bound
                    LinearOp.GE -> sum >= wide.bound
                    LinearOp.EQ -> sum == wide.bound
                    LinearOp.NE -> sum != wide.bound
                }
            }
            assignment.setBool(aux, holds)
        }
    }
}

private fun DefinitionalSweep.SweepNode.supportsObjective(): Boolean = when (this) {
    is DefinitionalSweep.SweepNode.IntDef, is DefinitionalSweep.SweepNode.BoolFold,
    is LiteralIntDefinition, is UnaryPredicateDefinition,
    is CapturedBooleanDefinition, is ElementResultDefinition,
    is DefinitionalSweep.SweepNode.ElementDef, -> true
    else -> false
}

internal fun DefinitionalSweep.SweepNode.objectiveValue(
    intOf: (Int) -> Long,
    boolOf: (Int) -> Boolean,
    intBase: (Int) -> Long,
): Long = when (this) {
    is DefinitionalSweep.SweepNode.IntDef -> node.compute(intOf)
    is DefinitionalSweep.SweepNode.BoolFold -> compute(boolOf)
    is LiteralIntDefinition -> if (boolOf(Lit.variable(literal)) == Lit.isPositive(literal)) 1L else 0L
    is UnaryPredicateDefinition -> if (holds(intOf(input))) 1L else 0L
    is CapturedBooleanDefinition -> if (holds(intOf)) 1L else 0L
    is ElementResultDefinition ->
        compute(intOf).let { if (it == DefinitionalSweep.SweepNode.NO_WRITE) intBase(out) else it }
    is DefinitionalSweep.SweepNode.ElementDef ->
        compute(intOf).let { if (it == DefinitionalSweep.SweepNode.NO_WRITE) intBase(out) else it }
    else -> error("sweep node has no objective evaluator")
}

internal inline fun DefinitionalSweep.SweepNode.forEachBooleanInput(visit: (Int) -> Unit) {
    if (this is DefinitionalSweep.SweepNode.BoolFold) {
        for (literal in ins) visit(Lit.variable(literal))
    } else {
        for (input in boolInputs) visit(input)
    }
}

internal inline fun BoolFoldDefinition.objectiveValue(boolOf: (Int) -> Boolean): Long {
    for (literal in literalValues) {
        if ((boolOf(Lit.variable(literal)) == Lit.isPositive(literal)) != isAnd) return if (isAnd) 0L else 1L
    }
    return if (isAnd) 1L else 0L
}
