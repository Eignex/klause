package com.eignex.klause.formats.minizinc

import com.eignex.klause.util.ExecutionControl

internal data class ResolvedOverload(
    val declaration: OznItem.FunDecl,
    val score: Int,
    val paramTypes: List<OznType>,
    val returnType: OznType,
)

internal fun unwrapOptType(type: OznType): OznType = if (type is OznType.Opt) type.inner else type

internal fun joinOznType(a: OznType, b: OznType): OznType = when {
    a == b -> a
    a == OznType.Bottom -> b
    b == OznType.Bottom -> a
    a == OznType.Any || b == OznType.Any -> OznType.Any
    a is OznType.Opt || b is OznType.Opt -> OznType.Opt(joinOznType(unwrapOptType(a), unwrapOptType(b)))
    a is OznType.Array && b is OznType.Array -> if (a.rank != null && b.rank != null && a.rank != b.rank) {
        OznType.Any
    } else {
        OznType.Array(joinOznType(a.element, b.element), rank = a.rank ?: b.rank)
    }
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
    is OznValue.ArrayV -> OznType.Array(joinOznTypes(value.elements.map(::runtimeOznType)), value.axes.size)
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
    is OznType.Array -> if (value is OznValue.ArrayV) {
        val unknownElem = staticType.element == OznType.Bottom || staticType.element == OznType.Any
        val elem = if (unknownElem && value.elements.isNotEmpty()) {
            joinOznTypes(value.elements.map(::runtimeOznType))
        } else {
            staticType.element
        }
        OznType.Array(elem, staticType.rank ?: value.axes.size, staticType.rankVar)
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

internal fun bestOverload(
    overloads: List<OznItem.FunDecl>,
    argTypes: List<OznType>,
    onAmbiguous: () -> Unit = {},
    resolveType: (OznType) -> OznType,
): ResolvedOverload? {
    var chosen: ResolvedOverload? = null
    var ambiguous = false
    for (decl in overloads) {
        val resolved = resolveOverload(decl, argTypes, resolveType) ?: continue
        if (chosen == null || resolved.score > chosen.score) {
            chosen = resolved
            ambiguous = false
        } else if (resolved.score == chosen.score) {
            ambiguous = true
        }
    }
    if (!ambiguous) return chosen
    onAmbiguous()
    return null
}

private fun resolveOverload(
    decl: OznItem.FunDecl,
    argTypes: List<OznType>,
    resolveType: (OznType) -> OznType,
): ResolvedOverload? {
    if (decl.params.size != argTypes.size) return null
    val resolvedParams = decl.params.map { resolveType(it.type) }
    val bindings = HashMap<String, OznType>()
    val rankBindings = HashMap<String, Int>()
    val bound = resolvedParams.indices.all {
        collectTypeVarBindings(resolvedParams[it], argTypes[it], bindings, rankBindings)
    }
    val instantiated = if (bound) resolvedParams.map { substituteTypeVars(it, bindings, rankBindings) } else emptyList()
    val verified = bound && instantiated.indices.all { matchStaticTypeScore(instantiated[it], argTypes[it]) != null }
    val score = if (verified) matchTypeListScore(resolvedParams, argTypes) else null
    return score?.let {
        val result = substituteTypeVars(resolveType(decl.returnType), bindings, rankBindings)
        ResolvedOverload(decl, it, instantiated, result)
    }
}

private fun collectTypeVarBindings(
    param: OznType,
    arg: OznType,
    bindings: MutableMap<String, OznType>,
    rankBindings: MutableMap<String, Int>,
): Boolean = when (param) {
    is OznType.TypeVar -> bindTypeVar(param, arg, bindings)
    is OznType.Opt -> if (arg is OznType.Opt && arg.inner == OznType.Bottom) {
        true
    } else {
        collectTypeVarBindings(param.inner, unwrapOptType(arg), bindings, rankBindings)
    }
    is OznType.Array -> collectArrayBindings(param, arg as? OznType.Array, bindings, rankBindings)
    is OznType.Set -> collectContainerBindings(param.element, (arg as? OznType.Set)?.element, bindings, rankBindings)
    else -> true
}

private fun collectArrayBindings(
    param: OznType.Array,
    arg: OznType.Array?,
    bindings: MutableMap<String, OznType>,
    rankBindings: MutableMap<String, Int>,
): Boolean {
    if (arg == null) return false
    val rankOk = when {
        param.rank != null && arg.rank != null -> param.rank == arg.rank
        param.rankVar != null && arg.rank != null -> {
            val prev = rankBindings[param.rankVar]
            if (prev == null) {
                rankBindings[param.rankVar] = arg.rank
                true
            } else {
                prev == arg.rank
            }
        }
        else -> true
    }
    return rankOk && collectContainerBindings(param.element, arg.element, bindings, rankBindings)
}

private fun collectContainerBindings(
    paramElem: OznType,
    argElem: OznType?,
    bindings: MutableMap<String, OznType>,
    rankBindings: MutableMap<String, Int>,
): Boolean = when (argElem) {
    null -> false
    OznType.Bottom -> true
    else -> collectTypeVarBindings(paramElem, argElem, bindings, rankBindings)
}

private fun bindTypeVar(
    param: OznType.TypeVar,
    arg: OznType,
    bindings: MutableMap<String, OznType>,
): Boolean {
    if (!param.allowOpt && arg is OznType.Opt) return false
    val prev = bindings[param.name]
    val joined = if (prev == null) arg else joinOznType(prev, arg)
    val compatible = prev == null || joined != OznType.Any || prev == OznType.Any || arg == OznType.Any
    if (compatible) bindings[param.name] = joined
    return compatible
}

private fun substituteTypeVars(
    type: OznType,
    bindings: Map<String, OznType>,
    rankBindings: Map<String, Int>,
): OznType = when (type) {
    is OznType.TypeVar -> bindings[type.name] ?: OznType.Any
    is OznType.Opt -> liftOptType(substituteTypeVars(type.inner, bindings, rankBindings))
    is OznType.Array -> OznType.Array(
        substituteTypeVars(type.element, bindings, rankBindings),
        rank = type.rank ?: type.rankVar?.let { rankBindings[it] },
    )
    is OznType.Set -> OznType.Set(substituteTypeVars(type.element, bindings, rankBindings))
    else -> type
}

private fun matchTypeListScore(paramTypes: List<OznType>, argTypes: List<OznType>): Int? {
    var score: Int? = if (paramTypes.size == argTypes.size) 0 else null
    var i = 0
    while (score != null && i < paramTypes.size) {
        val step = matchStaticTypeScore(paramTypes[i], argTypes[i])
        score = if (step == null) null else score + step
        i++
    }
    return score
}

private fun matchStaticTypeScore(param: OznType, arg: OznType): Int? = when (param) {
    OznType.Any -> if (arg is OznType.Opt) SCORE_ANY_MATCH else SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    is OznType.TypeVar -> when {
        !param.allowOpt && arg is OznType.Opt -> null
        arg is OznType.Opt -> SCORE_ANY_MATCH
        else -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    }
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
    OznType.Any, is OznType.TypeVar -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    OznType.Bottom, is OznType.Domain -> null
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
    is OznType.Set -> matchContainerTypeScore(param.element, (arg as? OznType.Set)?.element)
    is OznType.Array -> matchArrayTypeScore(param, arg as? OznType.Array)
}

private fun matchArrayTypeScore(param: OznType.Array, arg: OznType.Array?): Int? {
    if (arg == null) return null
    val rankCompatible = param.rank == null || arg.rank == null || param.rank == arg.rank
    val elemScore = if (rankCompatible) matchContainerTypeScore(param.element, arg.element) else null
    return elemScore?.let { if (param.rank != null) it + SCORE_RANK_MATCH else it }
}

private fun matchContainerTypeScore(paramElem: OznType, argElem: OznType?): Int? = when (argElem) {
    null -> null
    OznType.Bottom -> emptyElementScore(paramElem)
    else -> matchStaticTypeScore(paramElem, argElem)
}

private fun emptyElementScore(element: OznType): Int = when (element) {
    OznType.Any, is OznType.TypeVar -> SCORE_ANY_MATCH + SCORE_NON_OPT_BONUS
    is OznType.Opt -> emptyElementScore(element.inner) - SCORE_NON_OPT_BONUS
    else -> SCORE_EXACT_KIND + SCORE_NON_OPT_BONUS
}

internal class OznTypeInferrer(
    private val decls: Map<String, OznItem.VarDecl>,
    private val functions: Map<String, List<OznItem.FunDecl>>,
) {
    private class TypeScope(
        val localTypes: Map<String, OznType>,
        val locals: Map<String, OznValue>,
        val resolveBinding: (String) -> OznValue?,
        val resolving: MutableSet<String> = HashSet(),
    )

    fun resolveType(
        type: OznType,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType = resolveType(type, TypeScope(localTypes, locals, resolveBinding))

    fun infer(
        expr: OznExpr,
        localTypes: Map<String, OznType>,
        locals: Map<String, OznValue>,
        resolveBinding: (String) -> OznValue?,
    ): OznType = infer(expr, TypeScope(localTypes, locals, resolveBinding))

    private fun resolveType(type: OznType, scope: TypeScope): OznType = when (type) {
        is OznType.Domain -> resolveDomainType(type.expr, scope)
        is OznType.Opt -> liftOptType(resolveType(type.inner, scope))
        is OznType.Array -> OznType.Array(resolveType(type.element, scope), type.rank, type.rankVar)
        is OznType.Set -> OznType.Set(resolveType(type.element, scope))
        else -> type
    }

    private fun infer(expr: OznExpr, scope: TypeScope): OznType = when (expr) {
        is OznExpr.IntLit -> OznType.Int
        is OznExpr.FloatLit -> OznType.Float
        is OznExpr.BoolLit -> OznType.Bool
        is OznExpr.StringLit -> OznType.String
        OznExpr.AbsentLit -> OznType.Opt(OznType.Bottom)
        is OznExpr.Range -> inferRangeType(expr, scope)
        is OznExpr.SetLit -> inferSetLitType(expr, scope)
        is OznExpr.Ident -> inferIdentType(expr.name, scope)
        is OznExpr.ArrayLit -> OznType.Array(joinOznTypes(expr.elements.map { infer(it, scope) }), rank = 1)
        is OznExpr.IndexedArrayLit -> OznType.Array(
            joinOznTypes(expr.entries.map { infer(it.second, scope) }),
            rank = expr.entries.firstOrNull()?.first?.size ?: 1,
        )
        is OznExpr.Comprehension -> inferComprehension(expr, scope)
        is OznExpr.Call -> inferCall(expr, scope)
        is OznExpr.Subscript -> inferSubscript(expr, scope)
        is OznExpr.Unary -> inferUnary(expr, scope)
        is OznExpr.Binary -> inferBinary(expr, scope)
        is OznExpr.If -> joinOznTypes(expr.branches.map { infer(it.second, scope) } + infer(expr.elseExpr, scope))
        is OznExpr.Let -> inferLet(expr, scope)
    }

    private fun resolveDomainType(expr: OznExpr, scope: TypeScope): OznType {
        val domainType = when (expr) {
            is OznExpr.Range -> unwrapOptType(joinOznType(infer(expr.lo, scope), infer(expr.hi, scope)))
            is OznExpr.SetLit -> unwrapOptType(joinOznTypes(expr.elements.map { infer(it, scope) }))
                .let { if (it == OznType.Bottom) OznType.Int else it }
            else -> (unwrapOptType(infer(expr, scope)) as? OznType.Set)?.element
        }
        return if (domainType == OznType.Int || domainType == OznType.Float || domainType == OznType.Bool) {
            domainType
        } else {
            throw OznParseException("cannot resolve scalar domain type in .ozn declaration")
        }
    }

    private fun inferRangeType(expr: OznExpr.Range, scope: TypeScope): OznType {
        val elem = unwrapOptType(joinOznType(infer(expr.lo, scope), infer(expr.hi, scope)))
        return OznType.Set(if (elem == OznType.Float) OznType.Float else OznType.Int)
    }

    private fun inferSetLitType(expr: OznExpr.SetLit, scope: TypeScope): OznType {
        val elem = unwrapOptType(joinOznTypes(expr.elements.map { infer(it, scope) }))
        return OznType.Set(if (elem == OznType.Float) OznType.Float else OznType.Int)
    }

    private fun inferIdentType(name: String, scope: TypeScope): OznType {
        val local = scope.localTypes[name]?.takeIf { it != OznType.Any } ?: scope.locals[name]?.let(::runtimeOznType)
        val decl = if (local == null) decls[name] else null
        return when {
            local != null -> local
            decl != null && decl.type != OznType.Any -> {
                if (!scope.resolving.add(name)) throw OznParseException("cyclic type declaration `$name`")
                try {
                    val topScope = TypeScope(emptyMap(), emptyMap(), scope.resolveBinding, scope.resolving)
                    resolveType(decl.type, topScope)
                } finally {
                    scope.resolving.remove(name)
                }
            }
            else -> scope.resolveBinding(name)?.let(::runtimeOznType) ?: OznType.Any
        }
    }

    private fun inferComprehension(expr: OznExpr.Comprehension, scope: TypeScope): OznType {
        if (expr.isSet) return OznType.Set(OznType.Int)
        val inner = HashMap(scope.localTypes)
        val innerLocals = HashMap(scope.locals)
        val innerScope = TypeScope(inner, innerLocals, scope.resolveBinding, scope.resolving)
        for (gen in expr.generators) {
            val elemType = iterableElementType(infer(gen.source, innerScope))
            for (name in gen.names) {
                inner[name] = elemType
                innerLocals.remove(name)
            }
        }
        return OznType.Array(
            infer(expr.body, innerScope),
            rank = if (expr.indices.isNotEmpty()) expr.indices.size else 1,
        )
    }

    private fun inferLet(expr: OznExpr.Let, scope: TypeScope): OznType {
        val inner = HashMap(scope.localTypes)
        val innerLocals = HashMap(scope.locals)
        val innerScope = TypeScope(inner, innerLocals, scope.resolveBinding, scope.resolving)
        for (d in expr.decls) {
            inner[d.name] = if (d.type != OznType.Any) {
                resolveType(d.type, innerScope)
            } else {
                d.initializer?.let { infer(it, innerScope) } ?: OznType.Any
            }
            innerLocals.remove(d.name)
        }
        return infer(expr.body, innerScope)
    }

    private fun inferSubscript(expr: OznExpr.Subscript, scope: TypeScope): OznType {
        val target = infer(expr.target, scope)
        val raw = unwrapOptType(target)
        val elem = if (raw is OznType.Array) raw.element else OznType.Any
        return if (target is OznType.Opt) liftOptType(elem) else elem
    }

    private fun inferUnary(expr: OznExpr.Unary, scope: TypeScope): OznType {
        val operand = infer(expr.operand, scope)
        return when (expr.op) {
            "not" -> if (operand is OznType.Opt) OznType.Opt(OznType.Bool) else OznType.Bool
            else -> promoteBoolToInt(operand)
        }
    }

    private fun inferBinary(expr: OznExpr.Binary, scope: TypeScope): OznType {
        val lt = infer(expr.left, scope)
        val rt = infer(expr.right, scope)
        val opt = lt is OznType.Opt || rt is OznType.Opt
        return when (expr.op) {
            "+", "-", "*" -> promoteBoolToInt(joinOznType(lt, rt))
            "/" -> if (opt) OznType.Opt(OznType.Float) else OznType.Float
            "div", "mod" -> if (opt) OznType.Opt(OznType.Int) else OznType.Int
            "++" -> if (lt is OznType.Array && rt is OznType.Array) {
                OznType.Array(joinOznType(lt.element, rt.element), rank = 1)
            } else {
                OznType.String
            }
            "union", "diff", "symdiff", "intersect" -> OznType.Set(OznType.Int)
            else -> OznType.Bool
        }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun inferCall(expr: OznExpr.Call, scope: TypeScope): OznType {
        val argTypes = expr.args.map { infer(it, scope) }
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
            "array1d", "array2d", "array3d", "array4d", "array5d", "array6d" -> {
                val dims = expr.name[5].digitToInt()
                val elem = (argTypes.lastOrNull()?.let(::unwrapOptType) as? OznType.Array)?.element ?: OznType.Any
                OznType.Array(elem, rank = dims)
            }
            "min", "max", "sum", "product" -> inferReductionType(argTypes)
            else -> inferFallbackCall(expr.name, argTypes, scope)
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

    private fun inferFallbackCall(name: String, argTypes: List<OznType>, scope: TypeScope): OznType {
        val overloads = functions[name]
        return when {
            name.startsWith("index_set_") -> OznType.Set(OznType.Int)
            overloads == null -> OznType.Any
            else -> resolveUniqueReturnType(overloads, argTypes, scope)
        }
    }

    private fun resolveUniqueReturnType(
        overloads: List<OznItem.FunDecl>,
        argTypes: List<OznType>,
        scope: TypeScope,
    ): OznType {
        val topScope = TypeScope(emptyMap(), emptyMap(), scope.resolveBinding, scope.resolving)
        bestOverload(overloads, argTypes) { resolveType(it, topScope) }?.let { return it.returnType }
        val arityMatched = overloads.filter { it.params.size == argTypes.size }
        return when {
            arityMatched.isNotEmpty() && arityMatched.all { it.returnType == arityMatched[0].returnType } ->
                resolveType(arityMatched[0].returnType, topScope)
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

internal val STRING_BUILTINS: Set<String> = setOf(
    "show", "showInt", "showFloat", "show_int", "show_float", "format", "format_justify_string",
    "showDzn", "show_dzn", "showDznId", "show2dDzn", "show_indexed", "show2d_indexed",
    "showJSON", "show_json", "show2d", "show3d", "concat", "join",
)

private const val SCORE_RANK_MATCH = 1
private const val SCORE_ANY_MATCH = 1
private const val SCORE_OPT_MATCH = 2
private const val SCORE_NON_OPT_BONUS = 2
private const val SCORE_DOUBLE_COERCED_KIND = 3
private const val SCORE_COERCED_KIND = 4
private const val SCORE_EXACT_KIND = 6
