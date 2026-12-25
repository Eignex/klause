package com.eignex.klause.formats.minizinc

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.coroutines.cancellation.CancellationException
import kotlin.math.abs

internal class OznEvaluator(items: List<OznItem>) {
    private val decls: Map<String, OznItem.VarDecl> = items
        .filterIsInstance<OznItem.VarDecl>()
        .associateBy { it.name }

    private val output: OznItem.Output? = items.filterIsInstance<OznItem.Output>().singleOrNull()

    fun render(
        bindings: Map<String, OznValue>,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): String = render(bindings::get, cancellation)

    fun render(
        resolveBinding: (String) -> OznValue?,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): String = try {
        renderValues(resolveBinding, cancellation)
    } catch (e: CheckedLongOverflowException) {
        throw OznParseException("integer overflow in .ozn output: ${e.message}", e)
    }

    private fun renderValues(resolveBinding: (String) -> OznValue?, cancellation: ExecutionControl): String {
        val ctx = Context(resolveBinding, HashMap(), work = WorkCounter(cancellation))
        val sb = StringBuilder()
        if (output == null) {
            for ((name, decl) in decls) {
                val v = resolveTopLevelDecl(decl, ctx) ?: continue
                sb.append("$name = ").append(stringifyForShow(v, cancellation)).append(";\n")
            }
        } else {
            for (e in output.items) {
                val v = eval(e, ctx)
                sb.append(stringifyForOutput(v, cancellation))
            }
        }
        if (!sb.endsWith("\n")) sb.append("\n")
        return sb.toString()
    }

    private class WorkCounter(val cancellation: ExecutionControl) {
        fun charge(count: Long = 1L) {
            checkOznWork(count, cancellation)
        }

        fun poll() {
            if (cancellation()) throw CancellationException(".ozn evaluation interrupted")
        }
    }

    private class Context(
        val bindings: (String) -> OznValue?,
        val locals: HashMap<String, OznValue>,
        val globals: HashMap<String, OznValue> = HashMap(),
        val evaluatingGlobals: HashSet<String> = HashSet(),
        val work: WorkCounter = WorkCounter(ExecutionControl.Never),
    )

    // Evaluate top-level initializers in the lexical top-level scope, never under a caller's locals.
    private fun resolveTopLevelDecl(decl: OznItem.VarDecl, ctx: Context): OznValue? {
        ctx.globals[decl.name]?.let { return it }
        val initializer = decl.initializer ?: return ctx.bindings(decl.name)
        if (!ctx.evaluatingGlobals.add(decl.name)) {
            throw OznParseException("cyclic declaration `${decl.name}`")
        }
        val topLevel = Context(ctx.bindings, HashMap(), ctx.globals, ctx.evaluatingGlobals, ctx.work)
        val value = try {
            eval(initializer, topLevel)
        } finally {
            ctx.evaluatingGlobals.remove(decl.name)
        }
        ctx.globals[decl.name] = value
        return value
    }

    private fun resolveIdent(name: String, ctx: Context): OznValue {
        ctx.locals[name]?.let { return it }
        decls[name]?.let {
            return resolveTopLevelDecl(it, ctx)
                ?: throw OznParseException("decl `$name` has no value (no initializer, not in bindings)")
        }
        ctx.bindings(name)?.let { return it }
        throw OznParseException("unresolved identifier `$name`")
    }

    private fun eval(e: OznExpr, ctx: Context): OznValue {
        ctx.work.poll()
        return when (e) {
            is OznExpr.IntLit -> OznValue.IntV(e.value)

            is OznExpr.FloatLit -> OznValue.FloatV(e.value)

            is OznExpr.BoolLit -> OznValue.BoolV(e.value)

            is OznExpr.StringLit -> OznValue.StringV(e.value)

            is OznExpr.Ident -> resolveIdent(e.name, ctx)

            is OznExpr.Range -> {
                val lo = integer(eval(e.lo, ctx))
                val hi = integer(eval(e.hi, ctx))
                OznValue.RangeV(lo, hi)
            }

            is OznExpr.ArrayLit -> {
                checkMaterializationSize(e.elements.size.toLong(), ctx.work.cancellation)
                OznValue.ArrayV(e.elements.map { eval(it, ctx) })
            }

            is OznExpr.SetLit -> {
                val vals = ArrayList<Long>()
                for (elem in e.elements) {
                    val values = when (val v = eval(elem, ctx)) {
                        is OznValue.IntV -> listOf(v.value)
                        is OznValue.RangeV -> materializeRange(v, ctx.work.cancellation)
                        is OznValue.SetV -> v.values.toList()
                        else -> throw OznParseException("non-int element in set literal: $v")
                    }
                    checkMaterializationSize(
                        addExact(vals.size.toLong(), values.size.toLong()),
                        ctx.work.cancellation,
                        charge = values.size.toLong(),
                    )
                    vals.addAll(values)
                }
                OznValue.SetV(vals.distinct().sorted().toLongArray())
            }

            is OznExpr.Comprehension -> evalComprehension(e, ctx)

            is OznExpr.Call -> evalCall(e, ctx)

            is OznExpr.Subscript -> evalSubscript(e, ctx)

            is OznExpr.Unary -> evalUnary(e, ctx)

            is OznExpr.Binary -> evalBinary(e, ctx)

            is OznExpr.If -> {
                var taken: OznValue? = null
                for ((cond, body) in e.branches) {
                    if ((eval(cond, ctx) as OznValue.BoolV).value) {
                        taken = eval(body, ctx)
                        break
                    }
                }
                taken ?: eval(e.elseExpr, ctx)
            }

            is OznExpr.Let -> {
                val saved = HashMap(ctx.locals)
                try {
                    for (d in e.decls) {
                        val v = d.initializer?.let { eval(it, ctx) }
                            ?: ctx.bindings(d.name)
                            ?: throw OznParseException("let-binding `${d.name}` has no value")
                        ctx.locals[d.name] = v
                    }
                    eval(e.body, ctx)
                } finally {
                    ctx.locals.clear()
                    ctx.locals.putAll(saved)
                }
            }
        }
    }

    private fun evalComprehension(c: OznExpr.Comprehension, ctx: Context): OznValue {
        val out = ArrayList<OznValue>()
        val saved = HashMap(ctx.locals)
        val boundNames = HashSet<String>()
        var precharged = 0L
        var credit = 0L
        fun consumeStep() {
            if (credit > 0L) {
                credit--
                ctx.work.poll()
            } else {
                ctx.work.charge(1L)
            }
        }
        fun recurse(genIdx: Int, unfilteredPrefix: Long) {
            if (genIdx == c.generators.size) {
                consumeStep()
                if (out.size == Int.MAX_VALUE) {
                    throw OznParseException(".ozn materialization exceeds supported size")
                }
                out.add(eval(c.body, ctx))
                return
            }
            val gen = c.generators[genIdx]
            val values = when (val src = eval(gen.source, ctx)) {
                is OznValue.RangeV -> materializeRange(src, ctx.work.cancellation).map { OznValue.IntV(it) }
                is OznValue.SetV -> src.values.map { OznValue.IntV(it) }
                is OznValue.ArrayV -> src.elements
                else -> throw OznParseException("comprehension source is not iterable: $src")
            }
            var combinations = 1L
            repeat(gen.names.size) {
                combinations = mulExact(combinations, values.size.toLong())
            }
            val independent = unfilteredPrefix > 0L && !exprReferencesAny(gen.source, boundNames)
            val cumulative = if (independent) mulExact(unfilteredPrefix, combinations) else 0L
            val guaranteed = maxOf(combinations, cumulative)
            if (independent && guaranteed > precharged) {
                val delta = guaranteed - precharged
                ctx.work.charge(delta)
                precharged = guaranteed
                credit = addExact(credit, delta)
            } else if (!independent && combinations > 0L) {
                ctx.work.charge(combinations)
                credit = addExact(credit, combinations)
            }
            if (values.isEmpty()) {
                consumeStep()
                return
            }
            val nextPrefix = if (independent && gen.where == null) cumulative else 0L
            val added = gen.names.filter { boundNames.add(it) }
            try {
                fun loopOver(nameIdx: Int) {
                    if (nameIdx == gen.names.size) {
                        val whereOk = gen.where?.let { (eval(it, ctx) as OznValue.BoolV).value } ?: true
                        if (whereOk) recurse(genIdx + 1, nextPrefix) else consumeStep()
                        return
                    }
                    for (v in values) {
                        ctx.locals[gen.names[nameIdx]] = v
                        loopOver(nameIdx + 1)
                    }
                }
                loopOver(0)
            } finally {
                boundNames.removeAll(added.toSet())
            }
        }
        try {
            recurse(0, 1L)
        } finally {
            ctx.locals.clear()
            ctx.locals.putAll(saved)
        }
        if (c.isSet) {
            val ints = out.map { integer(it) }.distinct().sorted().toLongArray()
            return OznValue.SetV(ints)
        }
        return OznValue.ArrayV(out)
    }

    @Suppress("ThrowsCount") // one guarded throw per malformed-call shape; splitting would obscure the dispatch
    private fun evalCall(c: OznExpr.Call, ctx: Context): OznValue {
        val args = c.args.map { eval(it, ctx) }
        return when (c.name) {
            "show", "showInt", "showFloat", "show_int", "show_float",
            "format", "format_justify_string", "showDzn", "show_dzn", "show2dDzn",
            "showJSON", "show_json",
            ->
                OznValue.StringV(formatShowCall(c.name, args, ctx.work.cancellation))

            "fix" -> args[0]

            "show2d" -> OznValue.StringV(stringify2d(args[0], ctx.work.cancellation))

            "show3d" -> OznValue.StringV(stringify3d(args[0], ctx.work.cancellation))

            "array1d", "array2d", "array3d", "array4d", "array5d", "array6d" ->
                reshapeArray(c.name, args)

            "bool2int" -> OznValue.IntV(if ((args[0] as OznValue.BoolV).value) 1 else 0)

            "int2float" -> OznValue.FloatV((args[0] as OznValue.IntV).value.toDouble())

            "abs" -> when (val v = args[0]) {
                is OznValue.IntV -> OznValue.IntV(if (v.value < 0) subExact(0L, v.value) else v.value)
                is OznValue.FloatV -> OznValue.FloatV(abs(v.value))
                else -> throw OznParseException("abs: unsupported arg $v")
            }

            "min" -> reduceNumeric(args, takeMin = true)

            "max" -> reduceNumeric(args, takeMin = false)

            "sum" -> {
                val list = when (val a = args[0]) {
                    is OznValue.ArrayV -> a.elements
                    else -> throw OznParseException("sum: expected array, got $a")
                }
                if (list.isEmpty()) {
                    OznValue.IntV(0)
                } else if (list[0] is OznValue.FloatV) {
                    OznValue.FloatV(list.sumOf { (it as OznValue.FloatV).value })
                } else {
                    OznValue.IntV(list.fold(0L) { acc, v -> addExact(acc, integer(v)) })
                }
            }

            "product" -> {
                val list = (args[0] as OznValue.ArrayV).elements
                if (list.isEmpty()) {
                    OznValue.IntV(1)
                } else {
                    list.fold(OznValue.IntV(1) as OznValue) { acc, v ->
                        when {
                            acc is OznValue.IntV && v is OznValue.IntV -> OznValue.IntV(mulExact(acc.value, v.value))

                            else -> {
                                val a = (acc as? OznValue.IntV)?.value?.toDouble() ?: (acc as OznValue.FloatV).value
                                val b = (v as? OznValue.IntV)?.value?.toDouble() ?: (v as OznValue.FloatV).value
                                OznValue.FloatV(a * b)
                            }
                        }
                    }
                }
            }

            "concat" -> {
                val list = (args[0] as OznValue.ArrayV).elements
                ctx.work.charge(list.size.toLong())
                OznValue.StringV(list.joinToString("") { (it as OznValue.StringV).value })
            }

            "join" -> {
                val sep = (args[0] as OznValue.StringV).value
                val list = (args[1] as OznValue.ArrayV).elements
                ctx.work.charge(list.size.toLong())
                OznValue.StringV(list.joinToString(sep) { stringifyForShow(it, ctx.work.cancellation) })
            }

            else -> throw OznParseException("unknown function `${c.name}` in .ozn output")
        }
    }

    private fun reduceNumeric(args: List<OznValue>, takeMin: Boolean): OznValue {
        val list = if (args.size == 1) {
            when (val a = args[0]) {
                is OznValue.ArrayV -> a.elements
                else -> args
            }
        } else {
            args
        }
        if (list.isEmpty()) throw OznParseException("min/max: empty")
        if (list.all { it is OznValue.IntV }) {
            val v = if (takeMin) {
                list.minOf { (it as OznValue.IntV).value }
            } else {
                list.maxOf { (it as OznValue.IntV).value }
            }
            return OznValue.IntV(v)
        }
        val v = if (takeMin) {
            list.minOf { (it as? OznValue.FloatV)?.value ?: (it as OznValue.IntV).value.toDouble() }
        } else {
            list.maxOf { (it as? OznValue.FloatV)?.value ?: (it as OznValue.IntV).value.toDouble() }
        }
        return OznValue.FloatV(v)
    }

    private fun reshapeArray(name: String, args: List<OznValue>): OznValue.ArrayV {
        val dimensions = name[5].digitToInt()
        if (name == "array1d" && args.size == 1) {
            return OznValue.ArrayV(arrayElements(args.single()))
        }
        if (args.size != dimensions + 1) {
            throw OznParseException("$name: expected ${dimensions + 1} arguments, got ${args.size}")
        }
        val elements = arrayElements(args.last())
        val axes = args.dropLast(1).map { indexRange(it) }
        val sizes = axes.map { it.size }
        val cardinality = arrayCardinality(sizes)
        if (cardinality != elements.size.toLong()) {
            throw OznParseException("$name size mismatch: $cardinality != ${elements.size}")
        }
        return OznValue.ArrayV(elements, axes)
    }

    private fun arrayCardinality(sizes: List<Int>): Long {
        var cardinality = if (0 in sizes) 0L else 1L
        for (size in sizes) {
            cardinality = mulExact(cardinality, size.toLong())
            if (cardinality > Int.MAX_VALUE) {
                throw OznParseException("array cardinality exceeds supported size")
            }
        }
        return cardinality
    }

    private fun indexRange(value: OznValue): OznValue.RangeV = when (value) {
        is OznValue.RangeV -> value
        is OznValue.SetV -> {
            val sorted = value.values.distinct().sorted()
            if (sorted.isEmpty()) {
                OznValue.RangeV(1, 0)
            } else {
                val range = OznValue.RangeV(sorted.first(), sorted.last())
                if (range.size != sorted.size) {
                    throw OznParseException("array index set must be contiguous")
                }
                range
            }
        }
        else -> throw OznParseException("array index set must be an integer set or range")
    }

    private fun arrayElements(value: OznValue): List<OznValue> =
        (value as? OznValue.ArrayV)?.elements ?: throw OznParseException("expected array, got $value")

    private fun integer(value: OznValue): Long =
        (value as? OznValue.IntV)?.value ?: throw OznParseException("expected integer, got $value")

    @Suppress("ThrowsCount") // Each check rejects a distinct invalid subscript before list access.
    private fun evalSubscript(e: OznExpr.Subscript, ctx: Context): OznValue {
        val target = eval(e.target, ctx) as? OznValue.ArrayV
            ?: throw OznParseException("subscript on non-array")
        if (e.indices.size != target.axes.size) {
            throw OznParseException("subscript arity mismatch: ${e.indices.size} != ${target.axes.size}")
        }
        var offset = 0L
        for ((dimension, expr) in e.indices.withIndex()) {
            val index = integer(eval(expr, ctx))
            val axis = target.axes[dimension]
            if (index !in axis.lo..axis.hi) {
                throw OznParseException("subscript $index outside axis ${dimension + 1}: ${axis.lo}..${axis.hi}")
            }
            offset = addExact(mulExact(offset, axis.size.toLong()), subExact(index, axis.lo))
        }
        if (offset !in 0L until target.elements.size.toLong()) {
            throw OznParseException("subscript offset outside array")
        }
        return target.elements[offset.toInt()]
    }

    private fun evalUnary(e: OznExpr.Unary, ctx: Context): OznValue {
        val v = eval(e.operand, ctx)
        return when (e.op) {
            "-" -> when (v) {
                is OznValue.IntV -> OznValue.IntV(subExact(0L, v.value))
                is OznValue.FloatV -> OznValue.FloatV(-v.value)
                else -> throw OznParseException("unary -: $v")
            }

            "+" -> v

            "not" -> OznValue.BoolV(!(v as OznValue.BoolV).value)

            else -> throw OznParseException("unary `${e.op}`")
        }
    }

    private fun evalBinary(e: OznExpr.Binary, ctx: Context): OznValue = when (e.op) {
        "/\\", "\\/", "->", "<-" -> evalShortCircuitLogical(e, ctx)
        else -> {
            val l = eval(e.left, ctx)
            val r = eval(e.right, ctx)
            when {
                e.op == "<->" || e.op == "xor" -> evalBoolBinary(e.op, l, r)
                e.op in SET_BINARY_OPS -> evalSetBinary(e.op, l, r, ctx)
                e.op == "++" -> evalConcat(l, r, ctx)
                e.op == "in" -> evalMembership(l, r)
                (e.op == "=" || e.op == "!=") && isSetValue(l) && isSetValue(r) -> {
                    val eq = setElements(l, e.op, ctx).contentEquals(setElements(r, e.op, ctx))
                    OznValue.BoolV(if (e.op == "=") eq else !eq)
                }
                else -> evalNumericBinary(e.op, l, r)
            }
        }
    }

    private fun evalShortCircuitLogical(e: OznExpr.Binary, ctx: Context): OznValue {
        val l = (eval(e.left, ctx) as OznValue.BoolV).value
        return when (e.op) {
            "/\\" -> OznValue.BoolV(l && (eval(e.right, ctx) as OznValue.BoolV).value)
            "\\/" -> OznValue.BoolV(l || (eval(e.right, ctx) as OznValue.BoolV).value)
            "->" -> OznValue.BoolV(!l || (eval(e.right, ctx) as OznValue.BoolV).value)
            "<-" -> OznValue.BoolV(l || !(eval(e.right, ctx) as OznValue.BoolV).value)
            else -> error("unreachable")
        }
    }

    private fun evalBoolBinary(op: String, left: OznValue, right: OznValue): OznValue {
        val lb = (left as? OznValue.BoolV)?.value ?: throw OznParseException("$op: expected bool, got $left")
        val rb = (right as? OznValue.BoolV)?.value ?: throw OznParseException("$op: expected bool, got $right")
        return OznValue.BoolV(if (op == "<->") lb == rb else lb != rb)
    }

    private fun evalConcat(left: OznValue, right: OznValue, ctx: Context): OznValue = when {
        left is OznValue.StringV && right is OznValue.StringV -> OznValue.StringV(left.value + right.value)
        left is OznValue.ArrayV && right is OznValue.ArrayV -> concatenateArrays(left, right, ctx)
        else -> OznValue.StringV(
            stringifyForShow(left, ctx.work.cancellation) + stringifyForShow(right, ctx.work.cancellation),
        )
    }

    private fun evalMembership(left: OznValue, right: OznValue): OznValue {
        val i = integer(left)
        return when (right) {
            is OznValue.RangeV -> OznValue.BoolV(i in right.lo..right.hi)
            is OznValue.SetV -> OznValue.BoolV(i in right.values)
            else -> throw OznParseException("in: rhs not a set/range")
        }
    }

    private fun evalNumericBinary(op: String, left: OznValue, right: OznValue): OznValue {
        val (li, lf, isFloat) = numeric(left)
        val (ri, rf, isFloatR) = numeric(right)
        val asFloat = isFloat || isFloatR
        return when (op) {
            "+" -> if (asFloat) OznValue.FloatV(lf + rf) else OznValue.IntV(addExact(li, ri))

            "-" -> if (asFloat) OznValue.FloatV(lf - rf) else OznValue.IntV(subExact(li, ri))

            "*" -> if (asFloat) OznValue.FloatV(lf * rf) else OznValue.IntV(mulExact(li, ri))

            // MiniZinc `/` is always float division; integer division is the separate `div` operator.
            "/" -> OznValue.FloatV(lf / rf)

            "div" -> OznValue.IntV(intDivMod(li, ri, "div"))

            "mod" -> OznValue.IntV(intDivMod(li, ri, "mod"))

            "<" -> OznValue.BoolV(if (asFloat) lf < rf else li < ri)

            "<=" -> OznValue.BoolV(if (asFloat) lf <= rf else li <= ri)

            ">" -> OznValue.BoolV(if (asFloat) lf > rf else li > ri)

            ">=" -> OznValue.BoolV(if (asFloat) lf >= rf else li >= ri)

            "=" -> OznValue.BoolV(if (asFloat) lf == rf else li == ri)

            "!=" -> OznValue.BoolV(if (asFloat) lf != rf else li != ri)

            else -> throw OznParseException("binary `$op`")
        }
    }

    private fun concatenateArrays(
        left: OznValue.ArrayV,
        right: OznValue.ArrayV,
        ctx: Context,
    ): OznValue.ArrayV {
        if (left.axes.size != 1 || right.axes.size != 1) {
            throw OznParseException("++: expected one-dimensional arrays")
        }
        checkMaterializationSize(
            addExact(left.elements.size.toLong(), right.elements.size.toLong()),
            ctx.work.cancellation,
        )
        return OznValue.ArrayV(left.elements + right.elements)
    }

    private fun isSetValue(value: OznValue): Boolean = value is OznValue.SetV || value is OznValue.RangeV

    private fun setElements(value: OznValue, op: String, ctx: Context): LongArray = when (value) {
        is OznValue.SetV -> value.values.distinct().sorted().toLongArray()
        is OznValue.RangeV -> materializeRange(value, ctx.work.cancellation).toLongArray()
        else -> throw OznParseException("$op: expected set or range, got $value")
    }

    private fun evalSetBinary(op: String, left: OznValue, right: OznValue, ctx: Context): OznValue {
        val a = setElements(left, op, ctx)
        val b = setElements(right, op, ctx)
        val bSet = b.toHashSet()
        return when (op) {
            "union" -> {
                checkMaterializationSize(addExact(a.size.toLong(), b.size.toLong()), ctx.work.cancellation)
                val out = HashSet<Long>(a.size + b.size)
                for (v in a) out.add(v)
                for (v in b) out.add(v)
                OznValue.SetV(out.sorted().toLongArray())
            }
            "diff" -> OznValue.SetV(a.filter { it !in bSet }.toLongArray())
            "intersect" -> OznValue.SetV(a.filter { it in bSet }.toLongArray())
            "symdiff" -> {
                val aSet = a.toHashSet()
                val out = ArrayList<Long>()
                for (v in a) if (v !in bSet) out.add(v)
                for (v in b) if (v !in aSet) out.add(v)
                checkMaterializationSize(out.size.toLong(), ctx.work.cancellation)
                OznValue.SetV(out.sorted().toLongArray())
            }
            "subset" -> OznValue.BoolV(a.all { it in bSet })
            "superset" -> {
                val aSet = a.toHashSet()
                OznValue.BoolV(b.all { it in aSet })
            }
            else -> throw OznParseException("binary `$op`")
        }
    }

    private fun intDivMod(a: Long, b: Long, op: String): Long {
        if (b == 0L) throw OznParseException("$op by zero")
        if (op == "div" && a == Long.MIN_VALUE && b == -1L) {
            throw OznParseException("div overflows 64-bit integer")
        }
        return if (op == "div") a / b else a % b
    }

    private data class Numeric(val long: Long, val double: Double, val isFloat: Boolean)
    private fun numeric(v: OznValue): Numeric = when (v) {
        is OznValue.IntV -> Numeric(v.value, v.value.toDouble(), false)
        is OznValue.FloatV -> Numeric(v.value.toLong(), v.value, true)
        is OznValue.BoolV -> Numeric(if (v.value) 1L else 0L, if (v.value) 1.0 else 0.0, false)
        else -> throw OznParseException("expected numeric, got $v")
    }
}

private val SET_BINARY_OPS: Set<String> = setOf("union", "diff", "symdiff", "intersect", "subset", "superset")

internal sealed interface OznValue {
    data class IntV(val value: Long) : OznValue
    data class FloatV(val value: Double) : OznValue
    data class BoolV(val value: Boolean) : OznValue
    data class StringV(val value: String) : OznValue
    data class RangeV(val lo: Long, val hi: Long) : OznValue {
        val size: Int
            get() {
                if (hi < lo) return 0
                val distance = subExact(hi, lo)
                if (distance >= Int.MAX_VALUE) {
                    throw OznParseException("range cardinality exceeds supported size")
                }
                return (distance + 1).toInt()
            }
    }
    data class SetV(val values: LongArray) : OznValue {
        override fun equals(other: Any?): Boolean = other is SetV && values.contentEquals(other.values)
        override fun hashCode(): Int = values.contentHashCode()
    }
    data class ArrayV(
        val elements: List<OznValue>,
        val axes: List<RangeV> = listOf(RangeV(1, elements.size.toLong())),
    ) : OznValue
}

private fun exprReferencesAny(expr: OznExpr, names: Set<String>): Boolean {
    if (names.isEmpty()) return false
    return when (expr) {
        is OznExpr.IntLit, is OznExpr.FloatLit, is OznExpr.BoolLit, is OznExpr.StringLit -> false
        is OznExpr.Ident -> expr.name in names
        is OznExpr.Range -> exprReferencesAny(expr.lo, names) || exprReferencesAny(expr.hi, names)
        is OznExpr.ArrayLit -> expr.elements.any { exprReferencesAny(it, names) }
        is OznExpr.SetLit -> expr.elements.any { exprReferencesAny(it, names) }
        is OznExpr.Call -> expr.args.any { exprReferencesAny(it, names) }
        is OznExpr.Subscript -> exprReferencesAny(expr.target, names) ||
            expr.indices.any { exprReferencesAny(it, names) }
        is OznExpr.Unary -> exprReferencesAny(expr.operand, names)
        is OznExpr.Binary -> exprReferencesAny(expr.left, names) || exprReferencesAny(expr.right, names)
        is OznExpr.If -> expr.branches.any { (c, b) -> exprReferencesAny(c, names) || exprReferencesAny(b, names) } ||
            exprReferencesAny(expr.elseExpr, names)
        is OznExpr.Comprehension -> comprehensionReferencesAny(expr, names)
        is OznExpr.Let -> letReferencesAny(expr, names)
    }
}

private fun comprehensionReferencesAny(expr: OznExpr.Comprehension, names: Set<String>): Boolean {
    var active = names
    for (gen in expr.generators) {
        if (exprReferencesAny(gen.source, active)) return true
        active = active - gen.names.toSet()
        if (gen.where != null && exprReferencesAny(gen.where, active)) return true
    }
    return exprReferencesAny(expr.body, active)
}

private fun letReferencesAny(expr: OznExpr.Let, names: Set<String>): Boolean {
    var active = names
    for (decl in expr.decls) {
        if (decl.initializer != null && exprReferencesAny(decl.initializer, active)) return true
        active = active - decl.name
    }
    return exprReferencesAny(expr.body, active)
}
