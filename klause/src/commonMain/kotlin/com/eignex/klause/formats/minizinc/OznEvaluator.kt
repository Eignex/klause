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

    private val functions: Map<String, List<OznItem.FunDecl>> = items
        .filterIsInstance<OznItem.FunDecl>()
        .filter { it.body != null }
        .groupBy { it.name }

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
            ?.let { coerceValue(it, decl.type, ctx.work.cancellation) }
        if (!ctx.evaluatingGlobals.add(decl.name)) {
            throw OznParseException("cyclic declaration `${decl.name}`")
        }
        val topLevel = Context(ctx.bindings, HashMap(), ctx.globals, ctx.evaluatingGlobals, ctx.work)
        val value = try {
            coerceValue(eval(initializer, topLevel), decl.type, ctx.work.cancellation)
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

            OznExpr.AbsentLit -> OznValue.AbsentV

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

            is OznExpr.IndexedArrayLit -> evalIndexedArrayLit(e, ctx)

            is OznExpr.SetLit -> {
                val vals = ArrayList<Long>()
                for (elem in e.elements) {
                    val values = when (val v = unwrapOpt(eval(elem, ctx))) {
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
                    if ((unwrapOpt(eval(cond, ctx)) as OznValue.BoolV).value) {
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
                        ctx.locals[d.name] = coerceValue(v, d.type, ctx.work.cancellation)
                    }
                    eval(e.body, ctx)
                } finally {
                    ctx.locals.clear()
                    ctx.locals.putAll(saved)
                }
            }
        }
    }

    private fun evalIndexedArrayLit(lit: OznExpr.IndexedArrayLit, ctx: Context): OznValue.ArrayV {
        checkMaterializationSize(lit.entries.size.toLong(), ctx.work.cancellation)
        val dims = lit.entries.firstOrNull()?.first?.size ?: 1
        val evaluated = lit.entries.map { (idxExprs, valueExpr) ->
            LongArray(idxExprs.size) { integer(eval(idxExprs[it], ctx)) } to eval(valueExpr, ctx)
        }
        return buildIndexedArray(evaluated, dims, ::arrayCardinality)
    }

    private fun evalComprehension(c: OznExpr.Comprehension, ctx: Context): OznValue {
        val indexed = c.indices.isNotEmpty()
        val out = ArrayList<OznValue>()
        val indexedOut = if (indexed) ArrayList<Pair<LongArray, OznValue>>() else null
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
                val currentSize = indexedOut?.size ?: out.size
                if (currentSize == Int.MAX_VALUE) {
                    throw OznParseException(".ozn materialization exceeds supported size")
                }
                if (indexedOut != null) {
                    val coords = LongArray(c.indices.size) { integer(eval(c.indices[it], ctx)) }
                    indexedOut.add(coords to eval(c.body, ctx))
                } else {
                    out.add(eval(c.body, ctx))
                }
                return
            }
            val gen = c.generators[genIdx]
            val values = when (val src = unwrapOpt(eval(gen.source, ctx))) {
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
                        val whereOk = gen.where?.let { (unwrapOpt(eval(it, ctx)) as OznValue.BoolV).value } ?: true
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
        if (indexedOut != null) {
            return buildIndexedArray(indexedOut, c.indices.size, ::arrayCardinality)
        }
        return OznValue.ArrayV(out)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ThrowsCount")
    private fun evalCall(c: OznExpr.Call, ctx: Context): OznValue {
        val args = c.args.map { eval(it, ctx) }
        return when (c.name) {
            "show", "showInt", "showFloat", "show_int", "show_float",
            "format", "format_justify_string", "showDzn", "show_dzn", "showDznId", "show2dDzn",
            "show_indexed", "show2d_indexed", "showJSON", "show_json",
            ->
                OznValue.StringV(formatShowCall(c.name, args, ctx.work.cancellation))

            "fix" -> args[0]

            "occurs" -> OznValue.BoolV(singleArg(c.name, args) !is OznValue.AbsentV)

            "absent" -> OznValue.BoolV(singleArg(c.name, args) is OznValue.AbsentV)

            "deopt" -> when (val v = singleArg(c.name, args)) {
                is OznValue.AbsentV -> failOzn("deopt: absent value")
                is OznValue.OptV -> v.value
                else -> v
            }

            "to_enum" -> evalToEnum(args, ::integer)

            "length" -> OznValue.IntV(arrayElements(singleArg(c.name, args)).size.toLong())

            "string_length" -> {
                val s = unwrapOpt(singleArg(c.name, args)) as? OznValue.StringV
                    ?: failOzn("string_length: expected string")
                OznValue.IntV(unicodeCodePointCount(s.value).toLong())
            }

            "card" -> evalCard(args)

            "index_set" -> evalIndexSet(c.name, args)

            "show2d" -> OznValue.StringV(stringify2d(args[0], ctx.work.cancellation))

            "show3d" -> OznValue.StringV(stringify3d(args[0], ctx.work.cancellation))

            "array1d", "array2d", "array3d", "array4d", "array5d", "array6d" ->
                reshapeArray(c.name, args)

            "bool2int" -> {
                val b = (unwrapOpt(args[0]) as OznValue.BoolV).value
                wrapOptIf(OznValue.IntV(if (b) 1 else 0), args[0] is OznValue.OptV)
            }

            "int2float" -> {
                val f = (unwrapOpt(args[0]) as OznValue.IntV).value.toDouble()
                wrapOptIf(OznValue.FloatV(f), args[0] is OznValue.OptV)
            }

            "abs" -> {
                val res = when (val v = unwrapOpt(args[0])) {
                    is OznValue.IntV -> OznValue.IntV(if (v.value < 0) subExact(0L, v.value) else v.value)
                    is OznValue.FloatV -> OznValue.FloatV(abs(v.value))
                    else -> failOzn("abs: unsupported arg $v")
                }
                wrapOptIf(res, args[0] is OznValue.OptV)
            }

            "min" -> reduceNumeric(args, takeMin = true)

            "max" -> reduceNumeric(args, takeMin = false)

            "sum" -> {
                val list = when (val a = unwrapOpt(args[0])) {
                    is OznValue.ArrayV -> a.elements
                    else -> failOzn("sum: expected array, got $a")
                }
                if (list.isEmpty()) {
                    OznValue.IntV(0)
                } else if (unwrapOpt(list[0]) is OznValue.FloatV) {
                    OznValue.FloatV(list.sumOf { (unwrapOpt(it) as OznValue.FloatV).value })
                } else {
                    OznValue.IntV(list.fold(0L) { acc, v -> addExact(acc, integer(v)) })
                }
            }

            "product" -> {
                val list = (unwrapOpt(args[0]) as OznValue.ArrayV).elements
                if (list.isEmpty()) {
                    OznValue.IntV(1)
                } else {
                    list.fold(OznValue.IntV(1) as OznValue) { acc, elem ->
                        val v = unwrapOpt(elem)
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
                val list = (unwrapOpt(args[0]) as OznValue.ArrayV).elements
                ctx.work.charge(list.size.toLong())
                OznValue.StringV(list.joinToString("") { (unwrapOpt(it) as OznValue.StringV).value })
            }

            "join" -> {
                val sep = (unwrapOpt(args[0]) as OznValue.StringV).value
                val list = (unwrapOpt(args[1]) as OznValue.ArrayV).elements
                ctx.work.charge(list.size.toLong())
                OznValue.StringV(list.joinToString(sep) { stringifyForShow(it, ctx.work.cancellation) })
            }

            else -> when {
                c.name.startsWith("index_set_") -> evalIndexSet(c.name, args)
                c.name in functions -> evalUserFunction(c.name, args, ctx)
                else -> failOzn("unknown function `${c.name}` in .ozn output")
            }
        }
    }

    private fun evalUserFunction(name: String, args: List<OznValue>, ctx: Context): OznValue {
        val overloads = functions[name] ?: failOzn("unknown function `$name` in .ozn output")
        var chosen: OznItem.FunDecl? = null
        var bestScore = Int.MIN_VALUE
        var ambiguous = false
        for (decl in overloads) {
            val score = matchOverloadScore(decl.params, args) ?: continue
            if (chosen == null || score > bestScore) {
                bestScore = score
                chosen = decl
                ambiguous = false
            } else if (score == bestScore) {
                ambiguous = true
            }
        }
        if (ambiguous) failOzn("ambiguous overload for `$name` with ${args.size} argument(s)")
        val target = chosen ?: failOzn("no matching overload for `$name` with ${args.size} argument(s)")
        ctx.work.charge(1L)
        val locals = HashMap<String, OznValue>(target.params.size)
        for (i in target.params.indices) {
            locals[target.params[i].name] = coerceValue(args[i], target.params[i].type, ctx.work.cancellation)
        }
        val callCtx = Context(ctx.bindings, locals, ctx.globals, ctx.evaluatingGlobals, ctx.work)
        return coerceValue(eval(checkNotNull(target.body), callCtx), target.returnType, ctx.work.cancellation)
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

    private fun indexRange(value: OznValue): OznValue.RangeV = when (val raw = unwrapOpt(value)) {
        is OznValue.RangeV -> raw
        is OznValue.SetV -> {
            val sorted = raw.values.distinct().sorted()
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
        (unwrapOpt(value) as? OznValue.ArrayV)?.elements ?: throw OznParseException("expected array, got $value")

    private fun integer(value: OznValue): Long =
        (unwrapOpt(value) as? OznValue.IntV)?.value ?: throw OznParseException("expected integer, got $value")

    @Suppress("ThrowsCount") // Each check rejects a distinct invalid subscript before list access.
    private fun evalSubscript(e: OznExpr.Subscript, ctx: Context): OznValue {
        val target = unwrapOpt(eval(e.target, ctx)) as? OznValue.ArrayV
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
        val isOpt = v is OznValue.OptV
        return when (e.op) {
            "-" -> wrapOptIf(
                when (val raw = unwrapOpt(v)) {
                    is OznValue.IntV -> OznValue.IntV(subExact(0L, raw.value))
                    is OznValue.FloatV -> OznValue.FloatV(-raw.value)
                    else -> throw OznParseException("unary -: $v")
                },
                isOpt,
            )

            "+" -> v

            "not" -> wrapOptIf(OznValue.BoolV(!(unwrapOpt(v) as OznValue.BoolV).value), isOpt)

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
                (e.op == "=" || e.op == "!=") && (l is OznValue.AbsentV || r is OznValue.AbsentV) -> {
                    val eq = l is OznValue.AbsentV && r is OznValue.AbsentV
                    OznValue.BoolV(if (e.op == "=") eq else !eq)
                }
                (e.op == "=" || e.op == "!=") && isSetValue(l) && isSetValue(r) -> {
                    val eq = setElements(l, e.op, ctx).contentEquals(setElements(r, e.op, ctx))
                    OznValue.BoolV(if (e.op == "=") eq else !eq)
                }
                else -> evalNumericBinary(e.op, l, r)
            }
        }
    }

    private fun evalShortCircuitLogical(e: OznExpr.Binary, ctx: Context): OznValue {
        val l = (unwrapOpt(eval(e.left, ctx)) as OznValue.BoolV).value
        return when (e.op) {
            "/\\" -> OznValue.BoolV(l && (unwrapOpt(eval(e.right, ctx)) as OznValue.BoolV).value)
            "\\/" -> OznValue.BoolV(l || (unwrapOpt(eval(e.right, ctx)) as OznValue.BoolV).value)
            "->" -> OznValue.BoolV(!l || (unwrapOpt(eval(e.right, ctx)) as OznValue.BoolV).value)
            "<-" -> OznValue.BoolV(l || !(unwrapOpt(eval(e.right, ctx)) as OznValue.BoolV).value)
            else -> error("unreachable")
        }
    }

    private fun evalBoolBinary(op: String, left: OznValue, right: OznValue): OznValue {
        val lb = (unwrapOpt(left) as? OznValue.BoolV)?.value ?: throw OznParseException("$op: expected bool, got $left")
        val rb = (unwrapOpt(right) as? OznValue.BoolV)?.value
            ?: throw OznParseException("$op: expected bool, got $right")
        return OznValue.BoolV(if (op == "<->") lb == rb else lb != rb)
    }

    private fun evalConcat(left: OznValue, right: OznValue, ctx: Context): OznValue {
        val l = unwrapOpt(left)
        val r = unwrapOpt(right)
        return when {
            l is OznValue.StringV && r is OznValue.StringV -> OznValue.StringV(l.value + r.value)
            l is OznValue.ArrayV && r is OznValue.ArrayV -> concatenateArrays(l, r, ctx)
            else -> OznValue.StringV(
                stringifyForShow(l, ctx.work.cancellation) + stringifyForShow(r, ctx.work.cancellation),
            )
        }
    }

    private fun evalMembership(left: OznValue, right: OznValue): OznValue {
        val i = integer(left)
        return when (val set = unwrapOpt(right)) {
            is OznValue.RangeV -> OznValue.BoolV(i in set.lo..set.hi)
            is OznValue.SetV -> OznValue.BoolV(i in set.values)
            else -> throw OznParseException("in: rhs not a set/range")
        }
    }

    private fun evalNumericBinary(op: String, left: OznValue, right: OznValue): OznValue {
        val isOpt = left is OznValue.OptV || right is OznValue.OptV
        val (li, lf, isFloat) = numeric(left)
        val (ri, rf, isFloatR) = numeric(right)
        val asFloat = isFloat || isFloatR
        return when (op) {
            "+" -> wrapOptIf(if (asFloat) OznValue.FloatV(lf + rf) else OznValue.IntV(addExact(li, ri)), isOpt)

            "-" -> wrapOptIf(if (asFloat) OznValue.FloatV(lf - rf) else OznValue.IntV(subExact(li, ri)), isOpt)

            "*" -> wrapOptIf(if (asFloat) OznValue.FloatV(lf * rf) else OznValue.IntV(mulExact(li, ri)), isOpt)

            // MiniZinc `/` is always float division; integer division is the separate `div` operator.
            "/" -> wrapOptIf(OznValue.FloatV(lf / rf), isOpt)

            "div" -> wrapOptIf(OznValue.IntV(intDivMod(li, ri, "div")), isOpt)

            "mod" -> wrapOptIf(OznValue.IntV(intDivMod(li, ri, "mod")), isOpt)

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

    private fun isSetValue(value: OznValue): Boolean =
        unwrapOpt(value).let { it is OznValue.SetV || it is OznValue.RangeV }

    private fun setElements(value: OznValue, op: String, ctx: Context): LongArray = when (val raw = unwrapOpt(value)) {
        is OznValue.SetV -> raw.values.distinct().sorted().toLongArray()
        is OznValue.RangeV -> materializeRange(raw, ctx.work.cancellation).toLongArray()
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
    private fun numeric(v: OznValue): Numeric = when (val raw = unwrapOpt(v)) {
        is OznValue.IntV -> Numeric(raw.value, raw.value.toDouble(), false)
        is OznValue.FloatV -> Numeric(raw.value.toLong(), raw.value, true)
        is OznValue.BoolV -> Numeric(if (raw.value) 1L else 0L, if (raw.value) 1.0 else 0.0, false)
        else -> throw OznParseException("expected numeric, got $v")
    }
}

private val SET_BINARY_OPS: Set<String> = setOf("union", "diff", "symdiff", "intersect", "subset", "superset")

private fun failOzn(message: String): Nothing = throw OznParseException(message)

private fun singleArg(name: String, args: List<OznValue>): OznValue =
    args.singleOrNull() ?: failOzn("$name: expected 1 argument, got ${args.size}")

private fun evalToEnum(args: List<OznValue>, integer: (OznValue) -> Long): OznValue {
    if (args.size != 2) failOzn("to_enum: expected 2 arguments, got ${args.size}")
    val value = args[1]
    if (value is OznValue.AbsentV) return OznValue.AbsentV
    val i = integer(value)
    val valid = when (val domain = unwrapOpt(args[0])) {
        is OznValue.RangeV -> i in domain.lo..domain.hi
        is OznValue.SetV -> i in domain.values
        else -> failOzn("to_enum: expected enum domain set, got $domain")
    }
    if (!valid) failOzn("to_enum: value $i outside enum domain")
    return value
}

private fun evalCard(args: List<OznValue>): OznValue.IntV = when (val s = unwrapOpt(singleArg("card", args))) {
    is OznValue.SetV -> OznValue.IntV(s.values.size.toLong())
    is OznValue.RangeV -> OznValue.IntV(if (s.hi < s.lo) 0L else addExact(subExact(s.hi, s.lo), 1L))
    else -> failOzn("card: expected set or range, got $s")
}

private fun evalIndexSet(name: String, args: List<OznValue>): OznValue.RangeV {
    val arr = unwrapOpt(singleArg(name, args)) as? OznValue.ArrayV ?: failOzn("$name: expected array")
    if (name == "index_set") {
        if (arr.axes.size != 1) failOzn("index_set: expected 1D array, got ${arr.axes.size}D")
        return arr.axes[0]
    }
    val parts = name.removePrefix("index_set_").split("of")
    val dim = parts.getOrNull(0)?.toIntOrNull()
    val total = parts.getOrNull(1)?.toIntOrNull()
    if (parts.size != 2 || dim == null || total == null || dim !in 1..total) {
        failOzn("unknown function `$name` in .ozn output")
    }
    if (arr.axes.size != total) failOzn("$name: expected ${total}D array, got ${arr.axes.size}D")
    return arr.axes[dim - 1]
}

private fun buildIndexedArray(
    entries: List<Pair<LongArray, OznValue>>,
    dims: Int,
    cardinalityOf: (List<Int>) -> Long,
): OznValue.ArrayV {
    if (entries.isEmpty()) return OznValue.ArrayV(emptyList(), List(dims) { OznValue.RangeV(1, 0) })
    val lo = LongArray(dims) { Long.MAX_VALUE }
    val hi = LongArray(dims) { Long.MIN_VALUE }
    for ((coords, _) in entries) {
        if (coords.size != dims) failOzn("indexed array tuple arity mismatch: ${coords.size} != $dims")
        for (d in 0 until dims) {
            if (coords[d] < lo[d]) lo[d] = coords[d]
            if (coords[d] > hi[d]) hi[d] = coords[d]
        }
    }
    val axes = List(dims) { OznValue.RangeV(lo[it], hi[it]) }
    val cardinality = cardinalityOf(axes.map { it.size })
    if (cardinality != entries.size.toLong()) {
        failOzn("indexed array is not contiguous rectangular: $cardinality != ${entries.size}")
    }
    val placed = arrayOfNulls<OznValue>(entries.size)
    for ((coords, value) in entries) {
        var offset = 0L
        for (d in 0 until dims) {
            offset = addExact(mulExact(offset, axes[d].size.toLong()), subExact(coords[d], axes[d].lo))
        }
        val slot = offset.toInt()
        if (placed[slot] != null) failOzn("duplicate index in indexed array")
        placed[slot] = value
    }
    return OznValue.ArrayV(List(placed.size) { checkNotNull(placed[it]) }, axes)
}

private fun matchOverloadScore(params: List<OznParam>, args: List<OznValue>): Int? {
    var score: Int? = if (params.size == args.size) 0 else null
    var i = 0
    while (score != null && i < params.size) {
        val step = matchTypeScore(params[i].type, args[i])
        score = if (step == null) null else score + step
        i++
    }
    return score
}

private fun coerceValue(value: OznValue, type: OznType, cancellation: ExecutionControl): OznValue = when (type) {
    is OznType.Opt -> if (value is OznValue.AbsentV) {
        value
    } else {
        wrapOpt(coerceValue(unwrapOpt(value), type.inner, cancellation))
    }
    OznType.Float -> if (value is OznValue.IntV) OznValue.FloatV(value.value.toDouble()) else value
    is OznType.Array -> if (value is OznValue.ArrayV && needsCoercion(type.element)) {
        checkOznWork(value.elements.size.toLong(), cancellation)
        OznValue.ArrayV(value.elements.map { coerceValue(it, type.element, cancellation) }, value.axes)
    } else {
        value
    }
    else -> value
}

private fun needsCoercion(type: OznType): Boolean = when (type) {
    OznType.Float, is OznType.Opt -> true
    is OznType.Array -> needsCoercion(type.element)
    else -> false
}

private fun unicodeCodePointCount(text: String): Int {
    var count = 0
    var i = 0
    while (i < text.length) {
        if (text[i].isHighSurrogate() && i + 1 < text.length && text[i + 1].isLowSurrogate()) {
            i += 2
        } else {
            i++
        }
        count++
    }
    return count
}

private fun matchTypeScore(type: OznType, arg: OznValue): Int? = when (type) {
    is OznType.Opt -> when (arg) {
        is OznValue.AbsentV -> SCORE_OPT_MATCH
        is OznValue.OptV -> matchNonOptTypeScore(type.inner, arg.value)
        else -> matchNonOptTypeScore(type.inner, arg)?.let { it - SCORE_NON_OPT_BONUS }
    }
    else -> when (arg) {
        is OznValue.AbsentV, is OznValue.OptV -> if (type == OznType.Any) SCORE_ANY_MATCH else null
        else -> matchNonOptTypeScore(type, arg)
    }
}

private fun matchNonOptTypeScore(type: OznType, arg: OznValue): Int? = when (type) {
    is OznType.Opt -> matchTypeScore(type, arg)
    OznType.Any -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    OznType.Int -> if (arg is OznValue.IntV) SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS else null
    OznType.Float -> when (arg) {
        is OznValue.FloatV -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
        is OznValue.IntV -> SCORE_COERCED_KIND + SCORE_NON_OPT_BONUS
        else -> null
    }
    OznType.Bool -> if (arg is OznValue.BoolV) SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS else null
    OznType.String -> if (arg is OznValue.StringV) SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS else null
    is OznType.Set -> matchSetElementType(type.element, arg)
    is OznType.Array -> matchArrayElementType(type.element, arg)
}

private fun matchSetElementType(element: OznType, arg: OznValue): Int? {
    val unwrapped = if (element is OznType.Opt) element.inner else element
    val base = when {
        arg !is OznValue.SetV && arg !is OznValue.RangeV -> null
        unwrapped == OznType.Int -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
        unwrapped == OznType.Any -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
        else -> null
    }
    return base?.let { if (element is OznType.Opt) it - SCORE_NON_OPT_BONUS else it }
}

private fun matchArrayElementType(element: OznType, arg: OznValue): Int? {
    if (arg !is OznValue.ArrayV) return null
    var minElemScore = emptyElementScore(element)
    for (item in arg.elements) {
        val itemScore = matchTypeScore(element, item) ?: return null
        if (itemScore < minElemScore) minElemScore = itemScore
    }
    return minElemScore
}

private fun emptyElementScore(element: OznType): Int = when (element) {
    OznType.Any -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    is OznType.Opt -> emptyElementScore(element.inner) - SCORE_NON_OPT_BONUS
    else -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
}

private const val SCORE_ANY_MATCH = 1
private const val SCORE_OPT_MATCH = 2
private const val SCORE_NON_OPT_BONUS = 2
private const val SCORE_COERCED_KIND = 4
private const val SCORE_EXACT_KIND = 6

private fun reduceNumeric(args: List<OznValue>, takeMin: Boolean): OznValue {
    val single = if (args.size == 1) unwrapOpt(args[0]) else null
    val singleSet = single?.let { reduceSingleSet(it, takeMin) }
    return singleSet ?: reduceNumericList(
        if (single is OznValue.ArrayV) single.elements else args,
        takeMin,
    )
}

private fun reduceNumericList(list: List<OznValue>, takeMin: Boolean): OznValue {
    if (list.isEmpty()) failOzn("min/max: empty")
    val raw = list.map(::unwrapOpt)
    if (raw.all { it is OznValue.IntV }) {
        val v = if (takeMin) raw.minOf { (it as OznValue.IntV).value } else raw.maxOf { (it as OznValue.IntV).value }
        return OznValue.IntV(v)
    }
    val doubles = raw.map {
        when (it) {
            is OznValue.FloatV -> it.value
            is OznValue.IntV -> it.value.toDouble()
            else -> failOzn("min/max: expected numeric, got $it")
        }
    }
    return OznValue.FloatV(if (takeMin) doubles.min() else doubles.max())
}

private fun reduceSingleSet(arg: OznValue, takeMin: Boolean): OznValue.IntV? = when (arg) {
    is OznValue.SetV -> {
        if (arg.values.isEmpty()) failOzn("min/max: empty")
        OznValue.IntV(if (takeMin) arg.values.min() else arg.values.max())
    }
    is OznValue.RangeV -> {
        if (arg.hi < arg.lo) failOzn("min/max: empty")
        OznValue.IntV(if (takeMin) arg.lo else arg.hi)
    }
    else -> null
}

internal fun unwrapOpt(value: OznValue): OznValue = if (value is OznValue.OptV) value.value else value

private fun wrapOpt(value: OznValue): OznValue =
    if (value is OznValue.AbsentV || value is OznValue.OptV) value else OznValue.OptV(value)

private fun wrapOptIf(value: OznValue, isOpt: Boolean): OznValue = if (isOpt) wrapOpt(value) else value

internal sealed interface OznValue {
    data class IntV(val value: Long) : OznValue
    data class FloatV(val value: Double) : OznValue
    data class BoolV(val value: Boolean) : OznValue
    data class StringV(val value: String) : OznValue
    data object AbsentV : OznValue
    data class OptV(val value: OznValue) : OznValue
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
        is OznExpr.IntLit, is OznExpr.FloatLit, is OznExpr.BoolLit, is OznExpr.StringLit, OznExpr.AbsentLit -> false
        is OznExpr.Ident -> expr.name in names
        is OznExpr.Range -> exprReferencesAny(expr.lo, names) || exprReferencesAny(expr.hi, names)
        is OznExpr.ArrayLit -> expr.elements.any { exprReferencesAny(it, names) }
        is OznExpr.IndexedArrayLit -> expr.entries.any { (idx, v) ->
            idx.any { exprReferencesAny(it, names) } || exprReferencesAny(v, names)
        }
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
    return exprReferencesAny(expr.body, active) || expr.indices.any { exprReferencesAny(it, active) }
}

private fun letReferencesAny(expr: OznExpr.Let, names: Set<String>): Boolean {
    var active = names
    for (decl in expr.decls) {
        if (decl.initializer != null && exprReferencesAny(decl.initializer, active)) return true
        active = active - decl.name
    }
    return exprReferencesAny(expr.body, active)
}
