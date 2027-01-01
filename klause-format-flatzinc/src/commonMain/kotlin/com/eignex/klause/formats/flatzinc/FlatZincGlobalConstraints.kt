package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.global.Sort
import com.eignex.klause.factor.scheduling.BoxPacking
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.Automaton
import com.eignex.klause.lowering.LayeredMddBuilder
import com.eignex.klause.lowering.postIntervalMembership
import com.eignex.klause.lowering.postValuePrecedence
import com.eignex.klause.lowering.reifyLinear
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.checkedAdd

internal fun FlatZincCompiler.emitAllDifferent(c: FznConstraint, exceptZero: Boolean = false) {
    expectArity(c, 1)
    val vars = evalIntVarArray(c.args[0])
    if (vars.size < 2) return
    val exceptSet = if (exceptZero) longArrayOf(0) else emptyLongArray()
    val bounds = !exceptZero && c.annotations.any { it.name == "bounds" }
    factors.add(AllDifferent(vars, exceptSet = exceptSet, boundsConsistent = bounds))
}

internal fun FlatZincCompiler.emitAllEqual(c: FznConstraint) {
    expectArity(c, 1)
    val vars = evalIntVarArray(c.args[0])
    if (vars.size < 2) return
    for (i in 1 until vars.size) {
        factors.add(Linear(intArrayOf(1, -1), intArrayOf(vars[i], vars[0]), LinearOp.EQ, 0))
    }
}

internal fun FlatZincCompiler.emitMember(c: FznConstraint) {
    expectArity(c, 2)
    val xs = evalIntVarArray(c.args[0])
    val y = resolveIntVar(c.args[1])
    if (xs.isEmpty()) {
        postFalseFactor()
        return
    }
    val eqLits = IntArray(xs.size) { reifyLinear(intArrayOf(1, -1), intArrayOf(xs[it], y), LinearOp.EQ, 0) }
    factors.add(Cardinality(eqLits, min = 1, max = xs.size))
}

internal fun FlatZincCompiler.emitSort(c: FznConstraint) {
    expectArity(c, 2)
    val xs = evalIntVarArray(c.args[0])
    val ys = evalIntVarArray(c.args[1])
    if (xs.size != ys.size) failHere("sort: input and output arrays must have the same length")
    if (xs.isEmpty()) return
    factors.add(Sort(xs, ys))
}

internal fun FlatZincCompiler.emitSymmetricAllDifferent(c: FznConstraint) {
    expectArity(c, 1)
    val xs = evalIntVarArray(c.args[0])
    if (xs.isEmpty()) return
    factors.add(Inverse(f = xs, g = xs, fOffset = 1, gOffset = 1))
}

internal fun FlatZincCompiler.emitRegular(c: FznConstraint) {
    expectArity(c, 6)
    val seq = evalIntVarArray(c.args[0])
    val numStates = checkedIntConstant(evalIntConst(c.args[1]))
    val numSymbols = checkedIntConstant(evalIntConst(c.args[2]))
    val transitions = evalIntConstArrayLong(c.args[3])
    val q0 = checkedIntConstant(evalIntConst(c.args[4]))
    val accepting = resolveSetLiteral(c.args[5])
    validateRegularDfa(numStates, numSymbols, transitions.size, q0)
    if (seq.isEmpty()) {
        if (q0 !in accepting) postFalseFactor()
        return
    }
    factors.add(Automaton.ofTable(numStates, numSymbols, transitions, q0, accepting).toMdd(seq))
}

private fun FlatZincCompiler.validateRegularDfa(numStates: Int, numSymbols: Int, transitionCount: Int, q0: Int) {
    if (numStates < 1) failHere("regular: Q must be at least 1, got $numStates")
    if (numSymbols < 1) failHere("regular: S must be at least 1, got $numSymbols")
    val expected = numStates.toLong() * numSymbols.toLong()
    if (transitionCount.toLong() != expected) {
        failHere("regular: transitions must have $expected entries, got $transitionCount")
    }
    if (q0 !in 1..numStates) failHere("regular: q0 ($q0) must be in 1..$numStates")
}

internal fun FlatZincCompiler.emitMdd(c: FznConstraint) {
    expectArity(c, 7)
    val seq = evalIntVarArray(c.args[0])
    val n = seq.size
    val level = evalIntConstArray(c.args[2]) // level(node − 1), nodes 1..N
    val from = evalIntConstArray(c.args[4]) // edge source node (1..N)
    val to = evalIntConstArray(c.args[6]) // edge target node (0=terminal, else 1..N)

    val labels: List<FlatZincIntSet> = when (val la = c.args[5]) {
        is FznExpr.ArrayLit -> la.elements.map(::resolveCompactSet)

        is FznExpr.Ident -> (arrays[la.name] as? FlatZincArray.IntSetParam)?.values
            ?: failHere("mdd: `${la.name}` is not a set-of-int parameter array")

        else -> unsupportedHere("mdd: unsupported label arg ${la::class.simpleName}")
    }
    // Node zero in the source is the synthetic terminal. Explicit final-level nodes also map to it.
    val terminal = level.size
    val layers = IntArray(terminal + 1) { if (it == terminal) n else level[it] - 1 }
    val diagram = LayeredMddBuilder(n, layers, singleTerminal = true, intervals = true)
    for (e in from.indices) {
        val src = from[e] - 1
        if (layers[src] !in 0 until n) continue
        val dst = if (to[e] == 0) terminal else to[e] - 1
        val label = labels[e]
        for (k in 0 until label.intervalCount) diagram.add(src, label.starts[k], dst, label.ends[k])
    }
    factors.add(diagram.build().toMdd(seq))
}

private fun FlatZincCompiler.discreteArray(e: FznExpr, bool: Boolean): IntArray =
    if (bool) evalBoolVarArray(e) else evalIntVarArray(e)

// Delay Boolean channels until all inputs have been read and the factor is known to be needed.
private fun FlatZincCompiler.columns(ids: IntArray, bool: Boolean): IntArray =
    if (bool) channelBoolsToInts(ids) else ids

private fun FlatZincCompiler.discreteConstants(e: FznExpr, bool: Boolean): LongArray =
    if (bool) evalBoolConstArray(e) else evalIntConstArrayLong(e)

internal fun FlatZincCompiler.emitArrayElement(c: FznConstraint, varArray: Boolean) {
    expectArity(c, 3)
    val bool = c.name.endsWith("_bool_element")
    val idx = resolveIntVar(c.args[0])
    val result = if (bool) resolveBoolLit(c.args[2]) else resolveIntVar(c.args[2])
    val arr = if (varArray) {
        val ids = discreteArray(c.args[1], bool)
        LongArray(ids.size) { (if (bool) booleanElementView(ids[it]) else ids[it]).toLong() }
    } else {
        discreteConstants(c.args[1], bool)
    }
    if (arr.isEmpty()) return postFalseFactor()
    val column = if (bool) booleanElementView(result) else result
    factors.add(Element(idx = idx, result = column, arr = arr, arrIsVars = varArray, indexOffset = 1))
}

internal fun FlatZincCompiler.emitTable(c: FznConstraint) {
    expectArity(c, 2)
    val bool = c.name.endsWith("_bool")
    val xs = discreteArray(c.args[0], bool)
    val tuples = discreteConstants(c.args[1], bool)
    val name = if (bool) "table_bool" else "table"
    val arity = xs.size
    val cells = tuples.size
    if (arity == 0) {
        if (cells != 0) failHere("$name: tuple table must be empty when variable array is empty")
        unsupportedHere("$name: empty variable array cannot distinguish empty from nonempty row sets")
    }
    if (cells % arity != 0) failHere("$name: tuples length $cells is not a multiple of arity $arity")
    if (cells == 0) postFalseFactor() else factors.add(Table(columns(xs, bool), tuples))
}

internal fun FlatZincCompiler.emitDiffnK(c: FznConstraint, nonStrict: Boolean) {
    expectArity(c, 3)
    val dimensions = checkedIntConstant(evalIntConst(c.args[0]))
    val origins = evalIntVarArray(c.args[1])
    val sizes = if (dimensions == 2) tryEvalIntConstArrayLong(c.args[2]) else null
    val lengths = if (sizes == null) evalIntVarArray(c.args[2]) else null
    val cells = sizes?.size ?: checkNotNull(lengths).size
    if (dimensions <= 0 || origins.size % dimensions != 0 || origins.size != cells) {
        failHere("inconsistent box matrices for $dimensions dimensions")
    }
    val count = origins.size / dimensions
    if (count < 2) return
    if (dimensions == 2) {
        factors.add(
            Diffn(
                xs = IntArray(count) { origins[2 * it] },
                ys = IntArray(count) { origins[2 * it + 1] },
                widths = if (sizes == null) emptyLongArray() else LongArray(count) { sizes[2 * it] },
                heights = if (sizes == null) emptyLongArray() else LongArray(count) { sizes[2 * it + 1] },
                widthVars = lengths?.let { row -> IntArray(count) { row[2 * it] } },
                heightVars = lengths?.let { row -> IntArray(count) { row[2 * it + 1] } },
                nonStrict = nonStrict,
            ),
        )
    } else {
        factors.add(BoxPacking(dimensions, origins, checkNotNull(lengths), nonStrict))
    }
}

internal fun FlatZincCompiler.emitDiffn(c: FznConstraint, nonStrict: Boolean) {
    expectArity(c, 4)
    val xs = evalIntVarArray(c.args[0])
    val ys = evalIntVarArray(c.args[1])
    val wConst = tryEvalIntConstArrayLong(c.args[2])
    val hConst = tryEvalIntConstArrayLong(c.args[3])
    val wVars = if (wConst == null) evalIntVarArray(c.args[2]) else null
    val hVars = if (hConst == null) evalIntVarArray(c.args[3]) else null
    factors.add(
        Diffn(
            xs = xs,
            ys = ys,
            widths = wConst ?: emptyLongArray(),
            heights = hConst ?: emptyLongArray(),
            widthVars = wVars,
            heightVars = hVars,
            nonStrict = nonStrict,
        ),
    )
}

internal fun FlatZincCompiler.emitValuePrecede(c: FznConstraint) {
    expectArity(c, 3)
    val s = evalIntConst(c.args[0])
    val t = evalIntConst(c.args[1])
    val xs = evalIntVarArray(c.args[2])
    factors.postValuePrecedence(xs, longArrayOf(s, t))
}

internal fun FlatZincCompiler.emitValuePrecedeChain(c: FznConstraint) {
    expectArity(c, 2)
    val values = evalIntConstArrayLong(c.args[0])
    val xs = evalIntVarArray(c.args[1])
    factors.postValuePrecedence(xs, values)
}

internal fun FlatZincCompiler.emitMonotone(c: FznConstraint, op: MonotoneOp) {
    expectArity(c, 1)
    val bool = c.name.endsWith("_bool")
    val ids = discreteArray(c.args[0], bool)
    if (ids.size < 2) return
    val xs = columns(ids, bool)
    factors.add(Increasing(if (op.ascending) xs else xs.reversedArray(), strict = op.strict))
}

internal fun FlatZincCompiler.emitLexLess(c: FznConstraint, strict: Boolean) {
    expectArity(c, 2)
    val bool = c.name.endsWith("_bool")
    val xs = discreteArray(c.args[0], bool)
    val ys = discreteArray(c.args[1], bool)
    factors.add(LexLess(columns(xs, bool), columns(ys, bool), strict))
}

internal fun FlatZincCompiler.emitNValue(c: FznConstraint, mode: NValue.Mode) {
    expectArity(c, 2)
    val n = resolveIntVar(c.args[0])
    val xs = evalIntVarArray(c.args[1])
    if (xs.isEmpty()) {
        val op = when (mode) {
            NValue.Mode.Eq -> LinearOp.EQ
            NValue.Mode.AtLeast -> LinearOp.LE
            NValue.Mode.AtMost -> LinearOp.GE
        }
        factors.add(Linear(intArrayOf(1), intArrayOf(n), op, 0))
        return
    }
    factors.add(NValue(n, xs, mode))
}

internal fun FlatZincCompiler.emitInverse(c: FznConstraint, withOffsets: Boolean) {
    expectArity(c, if (withOffsets) 4 else 2)
    val f = evalIntVarArray(c.args[0])
    val fOff = if (withOffsets) checkedIntConstant(evalIntConst(c.args[1])) else 1
    val g = evalIntVarArray(c.args[if (withOffsets) 2 else 1])
    val gOff = if (withOffsets) checkedIntConstant(evalIntConst(c.args[3])) else 1
    factors.add(Inverse(f, g, fOff, gOff))
}

// Successor values refer to FlatZinc positions, independently of their declared bounds.
internal fun FlatZincCompiler.emitCircuit(c: FznConstraint, sub: Boolean) {
    expectArity(c, 1)
    val srcIds = evalIntVarArray(c.args[0])
    val n = srcIds.size
    if (n == 0) return
    val ids = IntArray(n) { i ->
        val auxId = newInt(0L, (n - 1).toLong())
        factors.add(
            Linear(
                coeffs = intArrayOf(1, -1),
                vars = intArrayOf(srcIds[i], auxId),
                op = LinearOp.EQ,
                bound = 1,
            ),
        )
        auxId
    }
    factors.add(Circuit(succ = ids, subcircuit = sub))
}

internal fun FlatZincCompiler.emitCumulative(c: FznConstraint) {
    expectArity(c, 4)
    val starts = evalIntVarArray(c.args[0])
    val (durations, durationVars) = resolveIntArrayConstOrVars(c.args[1])
    val (resources, resourceVars) = resolveIntArrayConstOrVars(c.args[2])
    val (capacity, capacityVar) = resolveLongConstOrVar(c.args[3])
    if (starts.size != durations.size || starts.size != resources.size) {
        failHere("${c.name}: arrays must have the same length")
    }
    if (hasNegative(durations, durationVars)) {
        unsupportedHere("${c.name}: negative durations are not supported")
    }
    if (hasNegative(resources, resourceVars)) {
        unsupportedHere("${c.name}: negative resource demands are not supported")
    }
    if (starts.isEmpty()) return
    // With nonnegative demands and at least one task, empty time points still require capacity >= 0.
    if (capacity < 0L) return postFalseFactor()
    if (capacityVar >= 0 && intDomains[capacityVar].min < 0L) {
        factors.add(Linear(longArrayOf(1L), intArrayOf(capacityVar), LinearOp.GE, 0L))
    }
    factors.add(
        Cumulative(
            starts = starts,
            durations = durations,
            resources = resources,
            capacity = capacity,
            durationVars = durationVars,
            resourceVars = resourceVars,
            capacityVar = capacityVar,
        ),
    )
}

private fun FlatZincCompiler.hasNegative(values: LongArray, vars: IntArray): Boolean =
    values.any { it < 0L } || vars.any { intDomains[it].min < 0L }

internal fun FlatZincCompiler.emitSlidingSum(c: FznConstraint) {
    expectArity(c, 4)
    val low = evalIntConst(c.args[0])
    val up = evalIntConst(c.args[1])
    val seq = checkedIntConstant(evalIntConst(c.args[2]))
    if (seq <= 0) unsupportedHere("sliding_sum requires a positive window length")
    val vs = evalIntVarArray(c.args[3])
    if (vs.size < seq) return
    if (low > up) {
        postFalseFactor()
        return
    }
    SlidingSum(this, vs, seq, low, up).post()
}

private enum class BlockBoundStatus { OK, INFEASIBLE, OVERFLOW }

// Each window joins a suffix of the previous block to a prefix of this one (Van Herk).
private class SlidingSum(
    private val compiler: FlatZincCompiler,
    private val vs: IntArray,
    private val width: Int,
    private val low: Long,
    private val up: Long,
) {
    fun post() {
        if (width <= 2 || width == vs.size) return direct()
        // A nonnegative partial sum cannot exceed the window containing it.
        val cap = up.takeIf { vs.all { compiler.intDomains[it].min >= 0L } }
        // Check before allocating any columns. Overflow in a signed sum needs the direct encoding.
        when (blocks(cap, null)) {
            BlockBoundStatus.INFEASIBLE -> compiler.postFalseFactor()
            BlockBoundStatus.OVERFLOW -> direct()
            BlockBoundStatus.OK -> check(blocks(cap, IntArray(width)) == BlockBoundStatus.OK)
        }
    }

    private fun direct() {
        for (start in 0..vs.size - width) window(IntArray(width) { vs[start + it] })
    }

    private fun window(vars: IntArray) {
        val coeffs = LongArray(vars.size) { 1L }
        if (low == up) {
            compiler.factors.add(Linear(coeffs, vars, LinearOp.EQ, low))
        } else {
            compiler.factors.add(Linear(coeffs, vars.copyOf(), LinearOp.GE, low))
            compiler.factors.add(Linear(coeffs.copyOf(), vars, LinearOp.LE, up))
        }
    }

    private fun blocks(cap: Long?, suffix: IntArray?): BlockBoundStatus {
        var start = 0
        while (start < vs.size) {
            val end = start + minOf(width, vs.size - start) - 1
            if (start > 0) {
                val status = scan(start, end, cap, suffix, forward = true)
                if (status != BlockBoundStatus.OK) return status
            }
            if (end < vs.lastIndex) {
                val status = scan(start, end, cap, suffix, forward = false)
                if (status != BlockBoundStatus.OK) return status
                if (start == 0 && suffix != null) window(intArrayOf(suffix[0]))
            }
            start = end + 1
        }
        return BlockBoundStatus.OK
    }

    private fun scan(start: Int, end: Int, cap: Long?, suffix: IntArray?, forward: Boolean): BlockBoundStatus {
        val first = if (forward) start else end
        // Later full blocks are already posted by the forward scan.
        val last = if (forward) end else if (start == 0) start else start + 1
        var sum = vs[first]
        var lo = 0L
        var hi = 0L
        var i = first
        while (true) {
            val x = vs[i]
            val domain = compiler.intDomains[x]
            lo = checkedAdd(lo, domain.min) {
                return if (cap == null) BlockBoundStatus.OVERFLOW else BlockBoundStatus.INFEASIBLE
            }
            if (cap != null && lo > cap) return BlockBoundStatus.INFEASIBLE
            val upper = checkedAdd(hi, domain.max) { cap ?: return BlockBoundStatus.OVERFLOW }
            hi = if (cap == null) upper else minOf(upper, cap)
            if (suffix != null) {
                if (i != first) sum = if (forward) add(sum, x, lo, hi) else add(x, sum, lo, hi)
                val offset = i - start
                when {
                    !forward -> suffix[offset] = sum
                    offset == width - 1 -> window(intArrayOf(sum))
                    else -> window(intArrayOf(suffix[offset + 1], sum))
                }
            }
            if (i == last) return BlockBoundStatus.OK
            i += if (forward) 1 else -1
        }
    }

    private fun add(a: Int, b: Int, lo: Long, hi: Long): Int {
        val sum = compiler.newInt(lo, hi)
        compiler.factors.add(Linear(intArrayOf(1, 1, -1), intArrayOf(a, b, sum), LinearOp.EQ, 0))
        return sum
    }
}

internal fun FlatZincCompiler.emitDisjunctive(c: FznConstraint, strict: Boolean) {
    expectArity(c, 2)
    val starts = evalIntVarArray(c.args[0])
    val (durations, durationVars) = resolveIntArrayConstOrVars(c.args[1])
    // The source relation contains `d[i] >= 0`, while the factor lets a task of negative duration run nowhere.
    if (durations.any { it < 0L }) return postFalseFactor()
    for (v in durationVars) {
        if (intDomains[v].min < 0L) factors.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.GE, 0L))
    }
    factors.add(Cumulative.unary(starts = starts, durations = durations, durationVars = durationVars))
    val canBeEmpty = if (durationVars.isEmpty()) durations.any { it == 0L } else
        durationVars.any { 0L in intDomains[it] }
    if (strict && canBeEmpty) {
        // A zero-duration task must still be ordered outside every other task's interior.
        val zero = resolveIntVar(FznExpr.IntLit(0))
        factors.add(Diffn(starts, IntArray(starts.size) { zero }, durations,
            LongArray(starts.size) { 1L }, widthVars = durationVars.takeIf { it.isNotEmpty() }))
    }
}

internal fun FlatZincCompiler.emitOptionalDisjunctive(c: FznConstraint) {
    expectArity(c, 3)
    val presents = evalBoolVarArray(c.args[0])
    val starts = evalIntVarArray(c.args[1])
    val durations = evalIntConstArrayLong(c.args[2])
    if (presents.size != starts.size || durations.size != starts.size) {
        unsupportedHere("klause_disjunctive_opt arrays must have the same length")
    }
    if (durations.any { it <= 0L }) {
        unsupportedHere("klause_disjunctive_opt requires fixed strictly positive durations")
    }
    factors.add(Cumulative.unary(starts = starts, durations = durations, presents = presents))
}

private fun FlatZincCompiler.resolveIntArrayConstOrVars(e: FznExpr): Pair<LongArray, IntArray> {
    val asConst = tryEvalIntConstArrayLong(e)
    if (asConst != null) return asConst to emptyIntArray()
    val vars = evalIntVarArray(e)
    val ubs = LongArray(vars.size) { intDomains[vars[it]].max }
    return ubs to vars
}

// Returns `(constOrUb, varId)` for int scalar arguments whose value may exceed 32-bit range.
private fun FlatZincCompiler.resolveLongConstOrVar(e: FznExpr): Pair<Long, Int> {
    val asConst = evalIntConstOrNull(e)
    if (asConst != null) return asConst to -1
    val varId = resolveIntVar(e)
    return intDomains[varId].max to varId
}

// Shared body for `{exactly,at_least,at_most}_int`.
internal fun FlatZincCompiler.emitCountComparison(
    c: FznConstraint,
    bounds: (n: Long, count: Long) -> Pair<Long, Long>,
) {
    expectArity(c, 3)
    val n = evalIntConst(c.args[0])
    val xs = evalIntVarArray(c.args[1])
    val v = evalIntConst(c.args[2])
    val (low, high) = bounds(n, xs.size.toLong())
    val min = maxOf(0L, low)
    val max = minOf(xs.size.toLong(), high)
    if (min > max) {
        postFalseFactor()
        return
    }
    postGccBounds(xs, longArrayOf(v), intArrayOf(min.toInt()), intArrayOf(max.toInt()), closed = false)
}

internal fun FlatZincCompiler.emitGcc(c: FznConstraint, variant: GccVariant) {
    expectArity(c, if (variant.lowUp) 4 else 3)
    val xs = evalIntVarArray(c.args[0])
    val cover = evalIntConstArrayLong(c.args[1])
    if (variant.lowUp) {
        val lo = evalIntConstArray(c.args[2])
        val up = evalIntConstArray(c.args[3])
        postGccBounds(xs, cover, lo, up, variant.closed)
        return
    }
    val countsAsConst = tryEvalIntConstArray(c.args[2])
    if (countsAsConst != null) {
        postGccBounds(xs, cover, countsAsConst, countsAsConst, variant.closed)
    } else {
        postGccVars(xs, cover, evalIntVarArray(c.args[2]), variant.closed)
    }
}

internal fun FlatZincCompiler.emitDistribute(c: FznConstraint) {
    expectArity(c, 3)
    val card = evalIntVarArray(c.args[0])
    val value = evalIntConstArrayLong(c.args[1])
    val base = evalIntVarArray(c.args[2])
    postGccVars(base, value, card, closed = false)
}

private fun FlatZincCompiler.postGccVars(xs: IntArray, cover: LongArray, countVars: IntArray, closed: Boolean) {
    if (countVars.size != cover.size) {
        failHere("global_cardinality: counts length ${countVars.size} != cover length ${cover.size}")
    }
    when {
        xs.isEmpty() -> for (count in countVars) factors.add(Linear(intArrayOf(1), intArrayOf(count), LinearOp.EQ, 0))
        cover.isEmpty() -> if (closed) postFalseFactor()
        else -> factors.add(GlobalCardinality(xs = xs, cover = cover, countVars = countVars, closed = closed))
    }
}

private fun FlatZincCompiler.postGccBounds(
    xs: IntArray,
    cover: LongArray,
    countLow: IntArray,
    countHigh: IntArray,
    closed: Boolean,
) {
    if (countLow.size != cover.size || countHigh.size != cover.size) {
        failHere(
            "global_cardinality: bound lengths (${countLow.size}, ${countHigh.size}) != cover length ${cover.size}",
        )
    }
    when {
        xs.isEmpty() -> if (countLow.indices.any { countLow[it] > 0 || countHigh[it] < 0 }) postFalseFactor()
        cover.isEmpty() -> if (closed) postFalseFactor()
        else -> factors.add(
            GlobalCardinality(xs = xs, cover = cover, countLow = countLow, countHigh = countHigh, closed = closed),
        )
    }
}

// Through GCC, for a constant y.
internal fun FlatZincCompiler.emitCountEq(c: FznConstraint) {
    expectArity(c, 3)
    val xs = evalIntVarArray(c.args[0])
    val value = evalIntConst(c.args[1])
    val (countConst, countVar) = resolveLongConstOrVar(c.args[2])
    val cover = longArrayOf(value)
    when {
        countVar >= 0 -> postGccVars(xs, cover, intArrayOf(countVar), closed = false)
        countConst !in 0L..xs.size.toLong() -> postFalseFactor()
        else -> intArrayOf(countConst.toInt()).let { postGccBounds(xs, cover, it, it, closed = false) }
    }
}

internal fun FlatZincCompiler.emitAmong(c: FznConstraint) {
    expectArity(c, 3)
    val n = resolveIntVar(c.args[0])
    val xs = evalIntVarArray(c.args[1])
    val set = resolveCompactSet(c.args[2])
    val vars = IntArrayList()
    val coeffs = IntArrayList()
    vars.add(n)
    coeffs.add(1)
    var fixed = 0
    for ((x, occurrences) in xs.asIterable().groupingBy { it }.eachCount()) {
        val domain = intDomains[x]
        val reachable = set.restrictedTo(domain)
        when {
            reachable.isEmpty -> continue
            reachable.covers(domain) -> fixed += occurrences
            else -> {
                val member = Lit.make(newBool(), true)
                postIntervalMembership(x, reachable.starts, reachable.ends, member)
                vars.add(booleanElementView(member))
                coeffs.add(-occurrences)
            }
        }
    }
    factors.add(Linear(coeffs.toIntArray(), vars.toIntArray(), LinearOp.EQ, fixed))
}

internal fun FlatZincCompiler.emitAnnotationConstraint(c: FznConstraint) {
    expectArity(c, 1)
    val lit = resolveBoolLit(c.args[0])
    factors.add(Clause(intArrayOf(lit)))
}
