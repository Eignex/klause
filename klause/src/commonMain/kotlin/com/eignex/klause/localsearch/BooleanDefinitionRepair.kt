package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal class BooleanDefinitionRepair(
    private val state: LocalSearchState,
    private val sink: MoveSink,
    private val channelRepair: LiteralChannelRepair,
) {
    fun propose(node: DefinitionalSweep.SweepNode, desired: Boolean, depth: Int, remaining: Int): Int = when (node) {
        is DefinitionalSweep.SweepNode.BoolFold -> proposeFold(node, desired, depth, remaining)
        is CapturedBooleanDefinition -> proposeCaptured(node, desired, depth, remaining)
        is DefinitionalSweep.SweepNode.CmpReif -> proposeLinear(
            node.vars, node.coeffs, node.rhs, node.op, strict = false, desired = desired, depth = depth,
            remaining = remaining,
        )
        is DefinitionalSweep.SweepNode.SetInReif -> proposeMembership(node.x, node.values, desired, depth, remaining)
        else -> 0
    }

    private fun proposeCaptured(node: CapturedBooleanDefinition, desired: Boolean, depth: Int, remaining: Int): Int =
        when (val hint = node.hint) {
            is DefinitionHint.Comparison -> {
                val linear = extractComparison(hint) ?: return 0
                proposeLinear(
                    linear.vars, linear.coeffs, linear.rhs, hint.relation, hint.strict, desired, depth, remaining,
                )
            }
            is DefinitionHint.Membership -> proposeMembership(hint.input, hint.values, desired, depth, remaining)
            else -> 0
        }

    private fun proposeFold(
        node: DefinitionalSweep.SweepNode.BoolFold,
        desired: Boolean,
        depth: Int,
        remaining: Int,
    ): Int {
        val ins = node.ins
        if (ins.isEmpty()) return 0
        val singleWitness = (node.isAnd && !desired) || (!node.isAnd && desired)
        if (singleWitness) {
            return proposeAnyInput(ins, litTarget = !node.isAnd, depth = depth, remaining = remaining)
        }
        val litTarget = node.isAnd
        val unsatisfied = collectUnsatisfied(ins, litTarget, MAX_FOLD_COMPOUND_PARTS + 1)
        if (unsatisfied.size == 0) return 0
        var added = 0
        if (unsatisfied.size <= MAX_FOLD_COMPOUND_PARTS) {
            added += proposeFoldCompounds(unsatisfied, litTarget, depth, remaining)
        }
        if (added == 0) {
            added += proposeAnyInput(ins, litTarget = litTarget, depth = depth, remaining = remaining)
        }
        return added
    }

    private fun proposeAnyInput(ins: IntArray, litTarget: Boolean, depth: Int, remaining: Int): Int {
        val offset = state.rng.nextInt(ins.size)
        var added = 0
        for (i in ins.indices) {
            if (!channelRepair.hasBudget()) break
            val lit = ins[(offset + i) % ins.size]
            val v = Lit.variable(lit)
            val target = litTarget == Lit.isPositive(lit)
            if (state.assignment.boolValue(v) == target) continue
            added += proposeBoolTarget(v, target, depth + 1, remaining - added)
            if (added >= remaining) break
        }
        return added
    }

    private fun proposeBoolTarget(v: Int, target: Boolean, depth: Int, remaining: Int): Int {
        if (remaining <= 0 || state.assumptions.isFrozenBool(v) || state.assignment.boolValue(v) == target) return 0
        if (sink.allowsBool(v)) {
            val before = sink.size
            sink.addBoolFlip(v)
            return sink.size - before
        }
        return channelRepair.proposeNestedPredicate(v, target, depth, remaining)
    }

    private fun collectUnsatisfied(ins: IntArray, litTarget: Boolean, cap: Int): IntArrayList {
        val out = IntArrayList()
        for (lit in ins) {
            val v = Lit.variable(lit)
            val target = litTarget == Lit.isPositive(lit)
            if (state.assignment.boolValue(v) != target) {
                out.add(lit)
                if (out.size >= cap) break
            }
        }
        return out
    }

    private fun proposeFoldCompounds(
        unsatisfied: IntArrayList,
        litTarget: Boolean,
        depth: Int,
        remaining: Int,
    ): Int {
        var added = 0
        var firstParts: List<Move>? = null
        for (branchChoice in 0 until minOf(2, remaining)) {
            val ctx = CompoundContext()
            var ok = true
            for (i in 0 until unsatisfied.size) {
                val lit = unsatisfied[i]
                val v = Lit.variable(lit)
                val target = litTarget == Lit.isPositive(lit)
                if (!resolveBoolEdit(v, target, branchChoice, depth + 1, ctx)) {
                    ok = false
                    break
                }
            }
            if (!ok || ctx.parts.isEmpty()) continue
            if (firstParts != null && ctx.parts == firstParts) continue
            firstParts = ctx.parts
            val before = sink.size
            emitParts(ctx.parts)
            if (sink.size > before) added++
        }
        return added
    }

    private fun emitParts(parts: List<Move>) {
        if (parts.size == 1) {
            when (val m = parts[0]) {
                is Move.BoolFlip -> sink.addBoolFlip(m.varId)
                is Move.IntSet -> sink.addChannelingIntSet(state, m.varId, m.newValue)
                else -> sink.addCompound(parts)
            }
        } else {
            sink.addChannelingCompound(state, parts)
        }
    }

    private class CompoundContext {
        val intEdits = MutableIntLongMap()
        val boolFlips = IntHashSet()
        val parts = ArrayList<Move>()
        var visitsLeft: Int = MAX_COMPOUND_VISITS
    }

    private fun resolveBoolEdit(
        v: Int,
        target: Boolean,
        branchChoice: Int,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean {
        if (depth >= MAX_DEPTH || ctx.visitsLeft <= 0 || state.assumptions.isFrozenBool(v)) return false
        ctx.visitsLeft--
        val current = state.assignment.boolValue(v) != ctx.boolFlips.contains(v)
        if (current == target) return true
        if (sink.allowsBool(v)) {
            if (ctx.boolFlips.add(v)) ctx.parts.add(Move.BoolFlip(v))
            if (ctx.parts.size > MAX_FOLD_COMPOUND_PARTS) return false
            return satisfyImpliedRows(v, target, branchChoice, depth, ctx)
        }
        if (!sink.allowsDefinedBool(v)) return false
        val network = state.invariants ?: return false
        val literal = network.booleanLiteral(v)
        if (literal != null) {
            return resolveBoolEdit(
                Lit.variable(literal),
                target == Lit.isPositive(literal),
                branchChoice,
                depth + 1,
                ctx,
            )
        }
        val unary = network.unaryPredicate(v)
        if (unary != null) {
            val linear = LinearSpec(intArrayOf(unary.input), longArrayOf(1L), unary.value)
            return resolveLinearEdit(linear, unary.op, false, target, branchChoice, depth, ctx)
        }
        val writerIdx = network.boolWriter(v)
        if (writerIdx < 0) return false
        return resolveNodeEdit(network.node(writerIdx), target, branchChoice, depth, ctx)
    }

    // Aligns implied or reified integer rows activated by flipping a searched Boolean in a fold compound.
    private fun satisfyImpliedRows(
        boolVar: Int,
        target: Boolean,
        branchChoice: Int,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean {
        val occ = state.projection.boolOccurrences[boolVar]
        val scanCap = minOf(occ.size, MAX_IMPLIED_SCAN)
        var checked = 0
        for (i in 0 until scanCap) {
            val row = state.problem.factors[occ[i]] as? Linear ?: continue
            if (!row.isImpliedIntegerRow && !row.isReifiedIntegerRow) continue
            if (row.activatorBoolVar != boolVar) continue
            val activates = Lit.isPositive(row.activatorLit) == target
            if (row.isImpliedIntegerRow && !activates) continue
            if (++checked > MAX_IMPLIED_ROWS) break
            val constants = row.integerConstants ?: continue
            val coeffs = LongArray(row.vars.size) { constants.coeff(it) }
            val spec = LinearSpec(row.vars, coeffs, constants.bound)
            if (!resolveLinearEdit(spec, row.op, row.strict, activates, branchChoice, depth, ctx)) {
                return false
            }
        }
        return true
    }

    private fun resolveNodeEdit(
        node: DefinitionalSweep.SweepNode,
        target: Boolean,
        branchChoice: Int,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean = when (node) {
        is CapturedBooleanDefinition -> when (val hint = node.hint) {
            is DefinitionHint.Comparison -> {
                val linear = extractComparison(hint) ?: return false
                resolveLinearEdit(linear, hint.relation, hint.strict, target, branchChoice, depth, ctx)
            }
            is DefinitionHint.Membership -> resolveMembershipEdit(hint.input, hint.values, target, depth, ctx)
            else -> false
        }
        is DefinitionalSweep.SweepNode.CmpReif -> resolveLinearEdit(
            LinearSpec(node.vars, node.coeffs, node.rhs), node.op, false, target, branchChoice, depth, ctx,
        )
        is DefinitionalSweep.SweepNode.SetInReif -> resolveMembershipEdit(node.x, node.values, target, depth, ctx)
        is DefinitionalSweep.SweepNode.BoolFold -> resolveFoldEdit(node, target, branchChoice, depth, ctx)
        else -> false
    }

    private fun resolveFoldEdit(
        node: DefinitionalSweep.SweepNode.BoolFold,
        target: Boolean,
        branchChoice: Int,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean {
        val ins = node.ins
        if (ins.isEmpty()) return false
        val singleWitness = (node.isAnd && !target) || (!node.isAnd && target)
        if (singleWitness) {
            val litTarget = !node.isAnd
            for (lit in ins) {
                val v = Lit.variable(lit)
                val vTarget = litTarget == Lit.isPositive(lit)
                if (state.assignment.boolValue(v) == vTarget) return true
            }
            for (lit in ins) {
                if (ctx.visitsLeft <= 0) return false
                val v = Lit.variable(lit)
                val vTarget = litTarget == Lit.isPositive(lit)
                if (resolveBoolEdit(v, vTarget, branchChoice, depth + 1, ctx)) return true
            }
            return false
        }
        val litTarget = node.isAnd
        for (lit in ins) {
            if (!resolveBoolEdit(Lit.variable(lit), litTarget == Lit.isPositive(lit), branchChoice, depth + 1, ctx)) {
                return false
            }
        }
        return true
    }

    private fun resolveLinearEdit(
        linear: LinearSpec,
        op: LinearOp,
        strict: Boolean,
        desired: Boolean,
        branchChoice: Int,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean {
        val (effOp, effRhs) = normalizeOp(op, strict, desired, linear.rhs) ?: return false
        val vars = linear.vars
        val coeffs = linear.coeffs
        if (vars.isEmpty()) return false
        val activity = computeActivity(vars, coeffs) { v -> currentInt(v, ctx) } ?: return false
        if (holds(activity, effOp, effRhs)) return true
        val start = if (vars.size > 1) branchChoice % vars.size else 0
        for (offset in vars.indices) {
            val k = (start + offset) % vars.size
            val v = vars[k]
            val c = coeffs[k]
            val cur = currentInt(v, ctx)
            val target = singleVarTarget(v, c, cur, activity, effOp, effRhs) ?: continue
            if (recordIntEdit(v, target, branchChoice, depth, ctx)) return true
        }
        return false
    }

    private fun resolveMembershipEdit(
        variable: Int,
        values: LongArray,
        desired: Boolean,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean {
        val cur = currentInt(variable, ctx)
        val inSet = containsSorted(values, cur)
        if (inSet == desired) return true
        val target = membershipTarget(variable, values, desired, cur) ?: return false
        return recordIntEdit(variable, target, 0, depth, ctx)
    }

    private fun recordIntEdit(
        variable: Int,
        target: Long,
        branchChoice: Int,
        depth: Int,
        ctx: CompoundContext,
    ): Boolean {
        if (target !in state.rootDomains[variable] || !sink.allowsDefinedInt(variable)) return false
        val channel = state.invariants?.literalChannel(variable)
        if (channel != null) {
            if (target !in 0L..1L) return false
            val b = Lit.variable(channel.literal)
            val desired = (target == 1L) == Lit.isPositive(channel.literal)
            return resolveBoolEdit(b, desired, branchChoice, depth + 1, ctx)
        }
        if (!sink.allowsInt(variable)) return false
        if (ctx.intEdits.containsKey(variable)) {
            return ctx.intEdits.getOrDefault(variable, 0L) == target
        }
        ctx.intEdits.put(variable, target)
        if (target != state.assignment.intValue(variable)) {
            ctx.parts.add(Move.IntSet(variable, target))
        }
        return ctx.parts.size <= MAX_FOLD_COMPOUND_PARTS
    }

    private fun currentInt(v: Int, ctx: CompoundContext): Long =
        if (ctx.intEdits.containsKey(v)) ctx.intEdits.getOrDefault(v, 0L) else state.assignment.intValue(v)

    @Suppress("LongParameterList")
    private fun proposeLinear(
        vars: IntArray,
        coeffs: LongArray,
        rhs: Long,
        op: LinearOp,
        strict: Boolean,
        desired: Boolean,
        depth: Int,
        remaining: Int,
    ): Int {
        val (effOp, effRhs) = normalizeOp(op, strict, desired, rhs) ?: return 0
        if (vars.isEmpty()) return 0
        val activity = computeActivity(vars, coeffs) { v -> state.assignment.intValue(v) } ?: return 0
        if (holds(activity, effOp, effRhs)) return 0
        var added = 0
        val offset = if (vars.size > 1) state.rng.nextInt(vars.size) else 0
        for (i in vars.indices) {
            val k = (offset + i) % vars.size
            val v = vars[k]
            val cur = state.assignment.intValue(v)
            val target = singleVarTarget(v, coeffs[k], cur, activity, effOp, effRhs) ?: continue
            added += channelRepair.proposeIntInput(v, target, depth, remaining - added)
            if (added >= remaining) break
        }
        return added
    }

    private fun proposeMembership(
        variable: Int,
        values: LongArray,
        desired: Boolean,
        depth: Int,
        remaining: Int,
    ): Int {
        val cur = state.assignment.intValue(variable)
        val target = membershipTarget(variable, values, desired, cur) ?: return 0
        return channelRepair.proposeIntInput(variable, target, depth, remaining)
    }

    private fun membershipTarget(variable: Int, values: LongArray, desired: Boolean, cur: Long): Long? {
        val domain = state.rootDomains[variable]
        if (desired) {
            if (values.isEmpty()) return null
            val offset = state.rng.nextInt(values.size)
            for (i in values.indices) {
                val candidate = values[(offset + i) % values.size]
                if (candidate != cur && candidate in domain) return candidate
            }
            return null
        }
        if (cur < domain.max) {
            val hi = domain.higher(cur)
            if (!containsSorted(values, hi)) return hi
        }
        if (cur > domain.min) {
            val lo = domain.lower(cur)
            if (!containsSorted(values, lo)) return lo
        }
        val span = domain.spanOrNull(MAX_MEMBERSHIP_SCAN) ?: return null
        val offset = state.rng.nextInt(span.size)
        for (i in 0 until span.size) {
            val candidate = span.valueAt((offset + i) % span.size)
            if (candidate != cur && !containsSorted(values, candidate)) return candidate
        }
        return null
    }

    private class LinearSpec(val vars: IntArray, val coeffs: LongArray, val rhs: Long)

    private fun extractComparison(hint: DefinitionHint.Comparison): LinearSpec? {
        var rhs = hint.bound
        val vars = IntArrayList()
        val coeffs = LongArrayList()
        try {
            for (i in hint.inputs.indices) {
                val c = hint.coefficients[i]
                if (c == 0L) continue
                when (val op = hint.inputs[i]) {
                    is DefinitionHint.Operand.Constant -> rhs = subExact(rhs, mulExact(c, op.value))
                    is DefinitionHint.Operand.Variable -> {
                        var existing = -1
                        for (j in 0 until vars.size) {
                            if (vars[j] == op.id) {
                                existing = j
                                break
                            }
                        }
                        if (existing >= 0) {
                            coeffs[existing] = addExact(coeffs[existing], c)
                        } else {
                            vars.add(op.id)
                            coeffs.add(c)
                        }
                    }
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        val compactVars = IntArrayList()
        val compactCoeffs = LongArrayList()
        for (i in 0 until vars.size) {
            if (coeffs[i] != 0L) {
                compactVars.add(vars[i])
                compactCoeffs.add(coeffs[i])
            }
        }
        return LinearSpec(compactVars.toIntArray(), compactCoeffs.toLongArray(), rhs)
    }

    private fun normalizeOp(op: LinearOp, strict: Boolean, desired: Boolean, rhs: Long): Pair<LinearOp, Long>? {
        val effOp = if (desired) op else when (op) {
            LinearOp.EQ -> LinearOp.NE
            LinearOp.NE -> LinearOp.EQ
            LinearOp.LE -> LinearOp.GE
            LinearOp.GE -> LinearOp.LE
        }
        val effStrict = if (desired) strict else (op == LinearOp.LE || op == LinearOp.GE) && !strict
        val shift = when {
            !effStrict -> 0L
            effOp == LinearOp.LE -> -1L
            effOp == LinearOp.GE -> 1L
            else -> 0L
        }
        val effRhs = try {
            addExact(rhs, shift)
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        return effOp to effRhs
    }

    private fun computeActivity(vars: IntArray, coeffs: LongArray, intOf: (Int) -> Long): Long? = try {
        var sum = 0L
        for (i in vars.indices) sum = addExact(sum, mulExact(coeffs[i], intOf(vars[i])))
        sum
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun singleVarTarget(
        v: Int,
        c: Long,
        cur: Long,
        activity: Long,
        effOp: LinearOp,
        rhsDeltaPairRhs: Long,
    ): Long? {
        if (c == 0L) return null
        val domain = state.rootDomains[v]
        if (domain.isFixed) return null
        val rem = try {
            val other = subExact(activity, mulExact(c, cur))
            subExact(rhsDeltaPairRhs, other)
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        return when (effOp) {
            LinearOp.EQ -> {
                if (rem == Long.MIN_VALUE && c == -1L) return null
                if (rem % c != 0L) return null
                val target = rem / c
                if (target != cur && target in domain) target else null
            }
            LinearOp.NE -> {
                val forbidden = if ((rem == Long.MIN_VALUE && c == -1L) || rem % c != 0L) null else rem / c
                when {
                    cur < domain.max && domain.higher(cur) != forbidden -> domain.higher(cur)
                    cur > domain.min && domain.lower(cur) != forbidden -> domain.lower(cur)
                    else -> null
                }
            }
            LinearOp.LE, LinearOp.GE -> {
                val upper = (effOp == LinearOp.LE && c > 0L) || (effOp == LinearOp.GE && c < 0L)
                if (upper) {
                    val bound = floorDivOrNull(rem, c) ?: return null
                    if (bound < domain.min) return null
                    val clamped = domain.clamp(bound)
                    val target = if (clamped > bound) domain.lower(clamped) else clamped
                    if (target <= bound && target != cur) target else null
                } else {
                    val bound = ceilDivOrNull(rem, c) ?: return null
                    if (bound > domain.max) return null
                    val clamped = domain.clamp(bound)
                    val target = if (clamped < bound) domain.higher(clamped) else clamped
                    if (target >= bound && target != cur) target else null
                }
            }
        }
    }

    private fun holds(activity: Long, op: LinearOp, rhs: Long): Boolean = when (op) {
        LinearOp.EQ -> activity == rhs
        LinearOp.NE -> activity != rhs
        LinearOp.LE -> activity <= rhs
        LinearOp.GE -> activity >= rhs
    }

    private fun containsSorted(values: LongArray, target: Long): Boolean {
        for (v in values) if (v == target) return true
        return false
    }

    private fun floorDivOrNull(a: Long, b: Long): Long? {
        if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) return null
        val q = a / b
        val r = a % b
        return if (r != 0L && (a xor b) < 0L) q - 1L else q
    }

    private fun ceilDivOrNull(a: Long, b: Long): Long? {
        if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) return null
        val q = a / b
        val r = a % b
        return if (r != 0L && (a xor b) >= 0L) q + 1L else q
    }

    private companion object {
        const val MAX_DEPTH = 16
        const val MAX_FOLD_COMPOUND_PARTS = 64
        const val MAX_COMPOUND_VISITS = 128
        const val MAX_MEMBERSHIP_SCAN = 32L
        const val MAX_IMPLIED_SCAN = 64
        const val MAX_IMPLIED_ROWS = 4
    }
}
