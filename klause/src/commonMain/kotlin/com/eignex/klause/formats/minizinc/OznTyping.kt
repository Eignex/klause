package com.eignex.klause.formats.minizinc

import com.eignex.klause.util.ExecutionControl

internal fun unwrapOptType(type: OznType): OznType = if (type is OznType.Opt) type.inner else type

internal fun joinOznType(a: OznType, b: OznType): OznType = when {
    a == b -> a
    a == OznType.Bottom -> b
    b == OznType.Bottom -> a
    a == OznType.Any || b == OznType.Any -> OznType.Any
    a is OznType.Opt || b is OznType.Opt -> OznType.Opt(joinOznType(unwrapOptType(a), unwrapOptType(b)))
    a is OznType.Array && b is OznType.Array -> OznType.Array(joinOznType(a.element, b.element))
    a is OznType.Set && b is OznType.Set -> OznType.Set(joinOznType(a.element, b.element))
    else -> joinScalarType(a, b)
}

private fun joinScalarType(a: OznType, b: OznType): OznType = when {
    (a == OznType.Float && (b == OznType.Int || b == OznType.Bool)) ||
        (b == OznType.Float && (a == OznType.Int || a == OznType.Bool)) -> OznType.Float
    (a == OznType.Int && b == OznType.Bool) || (b == OznType.Int && a == OznType.Bool) -> OznType.Int
    else -> OznType.Any
}

internal fun joinOznTypes(types: List<OznType>): OznType {
    var acc: OznType = OznType.Bottom
    for (type in types) acc = joinOznType(acc, type)
    return acc
}

internal fun runtimeOznType(value: OznValue): OznType = when (value) {
    is OznValue.BoolV -> OznType.Bool
    is OznValue.IntV -> OznType.Int
    is OznValue.FloatV -> OznType.Float
    is OznValue.StringV -> OznType.String
    OznValue.AbsentV -> OznType.Opt(OznType.Bottom)
    is OznValue.OptV -> OznType.Opt(runtimeOznType(value.value))
    is OznValue.RangeV, is OznValue.SetV -> OznType.Set(OznType.Int)
    is OznValue.ArrayV -> OznType.Array(joinOznTypes(value.elements.map(::runtimeOznType)))
}

internal fun refineOznType(staticType: OznType, value: OznValue): OznType = when (staticType) {
    OznType.Any, OznType.Bottom -> runtimeOznType(value)
    is OznType.Opt -> if (
        (staticType.inner == OznType.Bottom || staticType.inner == OznType.Any) && value !is OznValue.AbsentV
    ) {
        OznType.Opt(runtimeOznType(unwrapOpt(value)))
    } else {
        staticType
    }
    is OznType.Array -> if (
        (staticType.element == OznType.Bottom || staticType.element == OznType.Any) &&
            value is OznValue.ArrayV && value.elements.isNotEmpty()
    ) {
        runtimeOznType(value)
    } else {
        staticType
    }
    else -> staticType
}

internal fun coerceValue(value: OznValue, type: OznType, cancellation: ExecutionControl): OznValue = when (type) {
    is OznType.Opt -> if (value is OznValue.AbsentV) {
        value
    } else {
        wrapOpt(coerceValue(unwrapOpt(value), type.inner, cancellation))
    }
    OznType.Int -> if (value is OznValue.BoolV) OznValue.IntV(if (value.value) 1L else 0L) else value
    OznType.Float -> when (value) {
        is OznValue.IntV -> OznValue.FloatV(value.value.toDouble())
        is OznValue.BoolV -> OznValue.FloatV(if (value.value) 1.0 else 0.0)
        else -> value
    }
    is OznType.Array -> if (value is OznValue.ArrayV && arrayNeedsCoercion(value.elements, type.element)) {
        checkOznWork(value.elements.size.toLong(), cancellation)
        OznValue.ArrayV(value.elements.map { coerceValue(it, type.element, cancellation) }, value.axes)
    } else {
        value
    }
    else -> value
}

internal fun coerceHomogeneousElements(
    elements: List<OznValue>,
    cancellation: ExecutionControl,
): List<OznValue> {
    val common = if (elements.size <= 1) OznType.Any else joinOznTypes(elements.map(::runtimeOznType))
    return if (elements.size <= 1 || !arrayNeedsCoercion(elements, common)) {
        elements
    } else {
        checkOznWork(elements.size.toLong(), cancellation)
        elements.map { coerceValue(it, common, cancellation) }
    }
}

private fun arrayNeedsCoercion(elements: List<OznValue>, elementType: OznType): Boolean =
    elements.any { valueNeedsCoercion(it, elementType) }

private fun valueNeedsCoercion(value: OznValue, type: OznType): Boolean = when (type) {
    is OznType.Opt -> value !is OznValue.AbsentV &&
        (value !is OznValue.OptV || valueNeedsCoercion(value.value, type.inner))
    OznType.Int -> value is OznValue.BoolV
    OznType.Float -> value is OznValue.IntV || value is OznValue.BoolV
    is OznType.Array -> value is OznValue.ArrayV && arrayNeedsCoercion(value.elements, type.element)
    else -> false
}

internal fun matchOverloadScore(params: List<OznParam>, argTypes: List<OznType>): Int? {
    var score: Int? = if (params.size == argTypes.size) 0 else null
    var i = 0
    while (score != null && i < params.size) {
        val step = matchStaticTypeScore(params[i].type, argTypes[i])
        score = if (step == null) null else score + step
        i++
    }
    return score
}

private fun matchStaticTypeScore(param: OznType, arg: OznType): Int? = when (param) {
    OznType.Any -> if (arg is OznType.Opt) SCORE_ANY_MATCH else SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    is OznType.Opt -> when {
        arg is OznType.Opt && arg.inner == OznType.Bottom -> SCORE_OPT_MATCH
        arg is OznType.Opt -> matchNonOptStaticScore(param.inner, arg.inner)
        else -> matchNonOptStaticScore(param.inner, arg)?.let { it - SCORE_NON_OPT_BONUS }
    }
    else -> if (arg is OznType.Opt) null else matchNonOptStaticScore(param, arg)
}

@Suppress("CyclomaticComplexMethod")
private fun matchNonOptStaticScore(param: OznType, arg: OznType): Int? = when (param) {
    is OznType.Opt -> matchStaticTypeScore(param, arg)
    OznType.Any -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    OznType.Bottom -> null
    OznType.Bool -> if (arg == OznType.Bool || arg == OznType.Bottom) SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS else null
    OznType.Int -> when (arg) {
        OznType.Int, OznType.Bottom -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
        OznType.Bool -> SCORE_COERCED_KIND + SCORE_NON_OPT_BONUS
        else -> null
    }
    OznType.Float -> when (arg) {
        OznType.Float, OznType.Bottom -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
        OznType.Int -> SCORE_COERCED_KIND + SCORE_NON_OPT_BONUS
        OznType.Bool -> SCORE_DOUBLE_COERCED_KIND + SCORE_NON_OPT_BONUS
        else -> null
    }
    OznType.String -> if (arg == OznType.String || arg == OznType.Bottom) {
        SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
    } else {
        null
    }
    is OznType.Set -> matchContainerTypeScore(param.element, if (arg is OznType.Set) arg.element else null)
    is OznType.Array -> matchContainerTypeScore(param.element, if (arg is OznType.Array) arg.element else null)
}

private fun matchContainerTypeScore(paramElem: OznType, argElem: OznType?): Int? = when (argElem) {
    null -> null
    OznType.Bottom -> emptyElementScore(paramElem)
    else -> matchStaticTypeScore(paramElem, argElem)
}

private fun emptyElementScore(element: OznType): Int = when (element) {
    OznType.Any -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    is OznType.Opt -> emptyElementScore(element.inner) - SCORE_NON_OPT_BONUS
    else -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
}

internal class OznTypeInferrer(
    private val decls: Map<String, OznItem.VarDecl>,
    private val functions: Map<String, List<OznItem.FunDecl>>,
) {
    fun infer(
        expr: OznExpr,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType = when (expr) {
        is OznExpr.IntLit -> OznType.Int
        is OznExpr.FloatLit -> OznType.Float
        is OznExpr.BoolLit -> OznType.Bool
        is OznExpr.StringLit -> OznType.String
        OznExpr.AbsentLit -> OznType.Opt(OznType.Bottom)
        is OznExpr.Range, is OznExpr.SetLit -> OznType.Set(OznType.Int)
        is OznExpr.Ident -> localTypes[expr.name]?.takeIf { it != OznType.Any }
            ?: locals[expr.name]?.let(::runtimeOznType)
            ?: decls[expr.name]?.type?.takeIf { it != OznType.Any }
            ?: resolveBinding(expr.name)?.let(::runtimeOznType)
            ?: OznType.Any
        is OznExpr.ArrayLit -> OznType.Array(
            joinOznTypes(expr.elements.map { infer(it, localTypes, locals, resolveBinding) }),
        )
        is OznExpr.IndexedArrayLit -> OznType.Array(
            joinOznTypes(expr.entries.map { infer(it.second, localTypes, locals, resolveBinding) }),
        )
        is OznExpr.Comprehension -> inferComprehension(expr, localTypes, locals, resolveBinding)
        is OznExpr.Call -> inferCall(expr, localTypes, locals, resolveBinding)
        is OznExpr.Subscript -> inferSubscript(expr, localTypes, locals, resolveBinding)
        is OznExpr.Unary -> inferUnary(expr, localTypes, locals, resolveBinding)
        is OznExpr.Binary -> inferBinary(expr, localTypes, locals, resolveBinding)
        is OznExpr.If -> joinOznTypes(
            expr.branches.map { infer(it.second, localTypes, locals, resolveBinding) } +
                infer(expr.elseExpr, localTypes, locals, resolveBinding),
        )
        is OznExpr.Let -> inferLet(expr, localTypes, locals, resolveBinding)
    }

    private fun inferComprehension(
        expr: OznExpr.Comprehension,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType {
        if (expr.isSet) return OznType.Set(OznType.Int)
        val inner = HashMap(localTypes)
        val innerLocals = HashMap(locals)
        for (gen in expr.generators) {
            val elemType = iterableElementType(infer(gen.source, inner, innerLocals, resolveBinding))
            for (name in gen.names) {
                inner[name] = elemType
                innerLocals.remove(name)
            }
        }
        return OznType.Array(infer(expr.body, inner, innerLocals, resolveBinding))
    }

    private fun inferLet(
        expr: OznExpr.Let,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType {
        val inner = HashMap(localTypes)
        val innerLocals = HashMap(locals)
        for (d in expr.decls) {
            inner[d.name] = if (d.type != OznType.Any) {
                d.type
            } else {
                d.initializer?.let { infer(it, inner, innerLocals, resolveBinding) } ?: OznType.Any
            }
            innerLocals.remove(d.name)
        }
        return infer(expr.body, inner, innerLocals, resolveBinding)
    }

    private fun inferSubscript(
        expr: OznExpr.Subscript,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType {
        val target = infer(expr.target, localTypes, locals, resolveBinding)
        val raw = unwrapOptType(target)
        val elem = if (raw is OznType.Array) raw.element else OznType.Any
        return if (target is OznType.Opt) liftOptType(elem) else elem
    }

    private fun inferUnary(
        expr: OznExpr.Unary,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType {
        val operand = infer(expr.operand, localTypes, locals, resolveBinding)
        return when (expr.op) {
            "not" -> if (operand is OznType.Opt) OznType.Opt(OznType.Bool) else OznType.Bool
            else -> promoteBoolToInt(operand)
        }
    }

    private fun inferBinary(
        expr: OznExpr.Binary,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType {
        val lt = infer(expr.left, localTypes, locals, resolveBinding)
        val rt = infer(expr.right, localTypes, locals, resolveBinding)
        val opt = lt is OznType.Opt || rt is OznType.Opt
        return when (expr.op) {
            "+", "-", "*" -> promoteBoolToInt(joinOznType(lt, rt))
            "/" -> if (opt) OznType.Opt(OznType.Float) else OznType.Float
            "div", "mod" -> if (opt) OznType.Opt(OznType.Int) else OznType.Int
            "++" -> if (lt is OznType.Array && rt is OznType.Array) {
                OznType.Array(joinOznType(lt.element, rt.element))
            } else {
                OznType.String
            }
            "union", "diff", "symdiff", "intersect" -> OznType.Set(OznType.Int)
            else -> OznType.Bool
        }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun inferCall(
        expr: OznExpr.Call,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType {
        val argTypes = expr.args.map { infer(it, localTypes, locals, resolveBinding) }
        return when (expr.name) {
            in STRING_BUILTINS -> OznType.String
            "occurs", "absent" -> OznType.Bool
            "length", "string_length", "card" -> OznType.Int
            "index_set" -> OznType.Set(OznType.Int)
            "deopt" -> argTypes.singleOrNull()?.let(::unwrapOptType) ?: OznType.Any
            "fix", "abs" -> argTypes.singleOrNull() ?: OznType.Any
            "bool2int" -> if (argTypes.singleOrNull() is OznType.Opt) OznType.Opt(OznType.Int) else OznType.Int
            "int2float" -> if (argTypes.singleOrNull() is OznType.Opt) OznType.Opt(OznType.Float) else OznType.Float
            "to_enum" -> if (argTypes.getOrNull(1) is OznType.Opt) OznType.Opt(OznType.Int) else OznType.Int
            "array1d", "array2d", "array3d", "array4d", "array5d", "array6d" -> argTypes.lastOrNull() ?: OznType.Any
            "min", "max", "sum", "product" -> inferReductionType(argTypes)
            else -> inferFallbackCall(expr.name, argTypes)
        }
    }

    private fun inferReductionType(argTypes: List<OznType>): OznType {
        if (argTypes.size == 1) {
            return when (val single = unwrapOptType(argTypes[0])) {
                is OznType.Set -> OznType.Int
                is OznType.Array -> unwrapOptType(single.element)
                else -> single
            }
        }
        return unwrapOptType(joinOznTypes(argTypes))
    }

    private fun inferFallbackCall(name: String, argTypes: List<OznType>): OznType {
        val overloads = functions[name]
        return when {
            name.startsWith("index_set_") -> OznType.Set(OznType.Int)
            overloads == null -> OznType.Any
            else -> resolveUniqueReturnType(overloads, argTypes)
        }
    }

    private fun resolveUniqueReturnType(overloads: List<OznItem.FunDecl>, argTypes: List<OznType>): OznType {
        var chosen: OznItem.FunDecl? = null
        var bestScore = Int.MIN_VALUE
        var ambiguous = false
        for (decl in overloads) {
            val score = matchOverloadScore(decl.params, argTypes) ?: continue
            if (chosen == null || score > bestScore) {
                bestScore = score
                chosen = decl
                ambiguous = false
            } else if (score == bestScore) {
                ambiguous = true
            }
        }
        val arityMatched = overloads.filter { it.params.size == argTypes.size }
        return when {
            !ambiguous && chosen != null -> chosen.returnType
            arityMatched.isNotEmpty() && arityMatched.all { it.returnType == arityMatched[0].returnType } ->
                arityMatched[0].returnType
            else -> OznType.Any
        }
    }
}

private fun promoteBoolToInt(type: OznType): OznType = when (type) {
    OznType.Bool -> OznType.Int
    is OznType.Opt -> if (type.inner == OznType.Bool) OznType.Opt(OznType.Int) else type
    else -> type
}

internal fun iterableElementType(sourceType: OznType): OznType = when (val raw = unwrapOptType(sourceType)) {
    is OznType.Array -> raw.element
    is OznType.Set -> if (raw.element == OznType.Bottom) OznType.Int else raw.element
    else -> OznType.Int
}

private fun liftOptType(type: OznType): OznType = if (type is OznType.Opt) type else OznType.Opt(type)

private val STRING_BUILTINS: Set<String> = setOf(
    "show", "showInt", "showFloat", "show_int", "show_float", "format", "format_justify_string",
    "showDzn", "show_dzn", "showDznId", "show2dDzn", "show_indexed", "show2d_indexed",
    "showJSON", "show_json", "show2d", "show3d", "concat", "join",
)

private const val SCORE_ANY_MATCH = 1
private const val SCORE_OPT_MATCH = 2
private const val SCORE_NON_OPT_BONUS = 2
private const val SCORE_DOUBLE_COERCED_KIND = 3
private const val SCORE_COERCED_KIND = 4
private const val SCORE_EXACT_KIND = 6
