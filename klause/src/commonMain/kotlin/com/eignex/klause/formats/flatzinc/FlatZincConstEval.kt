package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.flatzinc.FlatZincCompiler.ParamValue
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.BigFraction

internal fun FlatZincCompiler.evaluateParam(e: FznExpr, declaredType: FznType): ParamValue = when (e) {
    is FznExpr.BoolLit -> ParamValue.Bool(e.value)

    is FznExpr.IntLit -> ParamValue.Int(e.value)

    is FznExpr.FloatLit -> ParamValue.Float(e.value)

    is FznExpr.IntSetLit -> ParamValue.IntSet(FlatZincIntSet.ofValues(e.values))

    is FznExpr.IntRangeLit -> ParamValue.IntSet(FlatZincIntSet.range(e.lo, e.hi))

    is FznExpr.ArrayLit -> {
        val elem = (declaredType as? FznType.Array)?.element ?: FznType.IntAny
        val arr = compileParamArray("<inline>", elem, e)
        ParamValue.Array(arr)
    }

    is FznExpr.Ident -> params[e.name] ?: failHere("undefined parameter `${e.name}`")

    else -> unsupportedHere("unsupported parameter initializer: ${e::class.simpleName}")
}

internal fun FlatZincCompiler.compileParamArray(name: String, elem: FznType, lit: FznExpr.ArrayLit): FlatZincArray =
    when (elem) {
        FznType.Bool -> FlatZincArray.BoolParam(
            name,
            BooleanArray(lit.elements.size) {
                (lit.elements[it] as? FznExpr.BoolLit)?.value
                    ?: failHere("bool array `$name`: element ${it + 1} not a bool literal")
            },
        )

        is FznType.IntRange, is FznType.IntSet, FznType.IntAny -> {
            FlatZincArray.IntParam(
                name,
                LongArray(lit.elements.size) {
                    evalIntConst(lit.elements[it])
                },
            )
        }

        is FznType.FloatRange, FznType.FloatAny -> {
            FlatZincArray.FloatParam(
                name,
                DoubleArray(lit.elements.size) {
                    evalFloatConst(lit.elements[it])
                },
            )
        }

        is FznType.SetOfInt -> FlatZincArray.IntSetParam(
            name,
            lit.elements.map { resolveCompactSet(it) },
        )

        is FznType.Array -> unsupportedHere("nested arrays not supported")
    }

internal fun FlatZincCompiler.evalIntConst(e: FznExpr): Long = when (e) {
    is FznExpr.IntLit -> e.value

    is FznExpr.BoolLit -> if (e.value) 1L else 0L

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Int -> p.value
        is ParamValue.Bool -> if (p.value) 1L else 0L
        null -> failHere("`${e.name}` is not a constant int")
        else -> failHere("`${e.name}` is not an int")
    }

    is FznExpr.ArrayAccess -> {
        val arr = arrays[e.name] as? FlatZincArray.IntParam
            ?: failHere("`${e.name}` is not an int parameter array")
        arr.values[arrayOffset(arr.values.size, e.index, e.name)]
    }

    else -> failHere("expected int constant, got ${e::class.simpleName}")
}

// 1-based index to 0-based offset, with a located diagnostic rather than an index crash.
internal fun FlatZincCompiler.arrayOffset(size: Int, index: Int, name: String): Int {
    if (index < 1 || index > size) failHere("array `$name` index $index out of bounds (1..$size)")
    return index - 1
}

internal fun FlatZincCompiler.evalIntConstOrNull(e: FznExpr): Long? = when (e) {
    is FznExpr.IntLit -> e.value

    is FznExpr.BoolLit -> if (e.value) 1L else 0L

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Int -> p.value
        is ParamValue.Bool -> if (p.value) 1L else 0L
        else -> null
    }

    is FznExpr.ArrayAccess -> (arrays[e.name] as? FlatZincArray.IntParam)?.values?.getOrNull(e.index - 1)

    else -> null
}

internal fun FlatZincCompiler.evalFloatConst(e: FznExpr): Double = when (e) {
    is FznExpr.FloatLit -> e.value

    is FznExpr.IntLit -> exactFloatInteger(e.value)

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Float -> p.value
        is ParamValue.Int -> exactFloatInteger(p.value)
        null -> failHere("`${e.name}` is not a constant float")
        else -> failHere("`${e.name}` is not a float")
    }

    is FznExpr.ArrayAccess -> {
        when (val arr = arrays[e.name]) {
            is FlatZincArray.FloatParam -> arr.values[arrayOffset(arr.values.size, e.index, e.name)]
            is FlatZincArray.IntParam -> exactFloatInteger(arr.values[arrayOffset(arr.values.size, e.index, e.name)])
            else -> failHere("`${e.name}` is not a numeric parameter array")
        }
    }

    else -> failHere("expected float constant, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.checkedIntConstant(value: Long): Int {
    if (value !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
        unsupportedHere("integer parameter $value must fit in 32-bit integers")
    }
    return value.toInt()
}

internal fun FlatZincCompiler.evalIntConstArray(e: FznExpr): IntArray = when (e) {
    is FznExpr.ArrayLit -> IntArray(e.elements.size) { checkedIntConstant(evalIntConst(e.elements[it])) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.IntParam -> IntArray(arr.values.size) { checkedIntConstant(arr.values[it]) }
        else -> failHere("`${e.name}` is not an int parameter array")
    }

    else -> failHere("expected int array, got ${e::class.simpleName}")
}

// Linear coefficients may exceed 32-bit range.
internal fun FlatZincCompiler.evalIntConstArrayLong(e: FznExpr): LongArray = when (e) {
    is FznExpr.ArrayLit -> LongArray(e.elements.size) { evalIntConst(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.IntParam -> arr.values.copyOf()
        else -> failHere("`${e.name}` is not an int parameter array")
    }

    else -> failHere("expected int array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.tryEvalIntConstArray(e: FznExpr): IntArray? = when (e) {
    is FznExpr.ArrayLit -> {
        val out = IntArray(e.elements.size)
        var ok = true
        for (i in e.elements.indices) {
            val v = evalIntConstOrNull(e.elements[i]) ?: run {
                ok = false
                0L
            }
            out[i] = checkedIntConstant(v)
            if (!ok) break
        }
        if (ok) out else null
    }

    is FznExpr.Ident -> (arrays[e.name] as? FlatZincArray.IntParam)?.values
        ?.let { v -> IntArray(v.size) { checkedIntConstant(v[it]) } }

    else -> null
}

// For durations and rectangle sizes past 32-bit range, where the caller must tell a constant array from a
// variable one.
internal fun FlatZincCompiler.tryEvalIntConstArrayLong(e: FznExpr): LongArray? = when (e) {
    is FznExpr.ArrayLit -> {
        val out = LongArray(e.elements.size)
        var ok = true
        for (i in e.elements.indices) {
            val v = evalIntConstOrNull(e.elements[i]) ?: run {
                ok = false
                0L
            }
            out[i] = v
            if (!ok) break
        }
        if (ok) out else null
    }

    is FznExpr.Ident -> (arrays[e.name] as? FlatZincArray.IntParam)?.values?.copyOf()

    else -> null
}

internal fun FlatZincCompiler.evalFloatConstArray(e: FznExpr): DoubleArray = when (e) {
    is FznExpr.ArrayLit -> DoubleArray(e.elements.size) { evalFloatConst(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.FloatParam -> arr.values
        is FlatZincArray.IntParam -> DoubleArray(arr.values.size) { exactFloatInteger(arr.values[it]) }
        else -> failHere("`${e.name}` is not a float parameter array")
    }

    else -> failHere("expected float array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalBoolVarArray(e: FznExpr): IntArray = when (e) {
    is FznExpr.ArrayLit -> IntArray(e.elements.size) { resolveBoolLit(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.BoolParam -> IntArray(arr.values.size) { resolveBoolLit(FznExpr.BoolLit(arr.values[it])) }

        is FlatZincArray.Vars -> {
            require(arr.elementKind == FlatZincArray.Vars.ElementKind.Bool) {
                "`${e.name}` is not a bool var array"
            }
            IntArray(arr.varIds.size) { Lit.make(arr.varIds[it], true) }
        }

        else -> failHere("`${e.name}` is not a bool var array")
    }

    else -> failHere("expected bool var array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalBoolConstArray(e: FznExpr): BooleanArray = when (e) {
    is FznExpr.ArrayLit -> BooleanArray(e.elements.size) {
        (e.elements[it] as? FznExpr.BoolLit)?.value
            ?: failHere("expected bool literal in const array, got ${e.elements[it]::class.simpleName}")
    }

    is FznExpr.Ident -> (arrays[e.name] as? FlatZincArray.BoolParam)?.values
        ?: failHere("`${e.name}` is not a bool parameter array")

    else -> failHere("expected bool const array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalIntVarArray(e: FznExpr): IntArray = when (e) {
    is FznExpr.ArrayLit -> IntArray(e.elements.size) { resolveIntVar(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.Vars -> {
            require(
                arr.elementKind == FlatZincArray.Vars.ElementKind.Int ||
                    arr.elementKind == FlatZincArray.Vars.ElementKind.Float,
            ) {
                "`${e.name}` is not an int var array"
            }
            arr.varIds.copyOf()
        }

        // A par array in a var-array position becomes fixed singleton vars so the global sees uniform ids.
        is FlatZincArray.IntParam -> IntArray(arr.values.size) {
            val v = arr.values[it]
            allocInt("__const_int_${v}_${intVars.size}", v, v)
        }

        else -> failHere("`${e.name}` is not an int var array")
    }

    else -> failHere("expected int var array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.resolveBoolLit(e: FznExpr): Int = when (e) {
    is FznExpr.Ident -> {
        val id = boolVars[e.name] ?: failHere("undefined bool var `${e.name}`")
        Lit.make(id, true)
    }

    is FznExpr.BoolLit -> {
        val name = "__const_${if (e.value) "T" else "F"}_${boolVars.size}"
        val id = allocBool(name)
        factors.add(Clause(intArrayOf(Lit.make(id, e.value))))
        Lit.make(id, true)
    }

    is FznExpr.ArrayAccess -> {
        val arr = arrays[e.name] as? FlatZincArray.Vars
            ?: failHere("`${e.name}` is not a var array")
        require(arr.elementKind == FlatZincArray.Vars.ElementKind.Bool) {
            "`${e.name}` is not a bool var array"
        }
        Lit.make(arr.varIds[arrayOffset(arr.varIds.size, e.index, e.name)], true)
    }

    else -> failHere("expected bool var or literal, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.resolveIntVar(e: FznExpr): Int = when (e) {
    is FznExpr.Ident -> intVars[e.name] ?: (params[e.name] as? ParamValue.Int)?.let { p ->
        allocInt("__const_int_${p.value}_${intVars.size}", p.value, p.value)
    } ?: failHere("undefined int var `${e.name}`")

    is FznExpr.IntLit -> {
        val name = "__const_int_${e.value}_${intVars.size}"
        allocInt(name, e.value, e.value)
    }

    is FznExpr.ArrayAccess -> when (val arr = arrays[e.name]) {
        is FlatZincArray.Vars -> arr.varIds[arrayOffset(arr.varIds.size, e.index, e.name)]
        is FlatZincArray.IntParam -> {
            val v = arr.values[arrayOffset(arr.values.size, e.index, e.name)]
            allocInt("__const_int_${v}_${intVars.size}", v, v)
        }
        else -> failHere("`${e.name}` is not an int array")
    }

    else -> failHere("expected int var, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.resolveVarRef(e: FznExpr, declaredElement: FznType): Int = when (declaredElement) {
    FznType.Bool -> {
        val lit = resolveBoolLit(e)
        Lit.variable(lit)
    }

    is FznType.IntRange, is FznType.IntSet -> resolveIntVar(e).also { restrictIntDomain(it, declaredElement) }

    FznType.IntAny -> resolveIntVar(e)

    is FznType.FloatRange, FznType.FloatAny -> resolveFloatElement(e, "__float_${floatVars.size}").varId

    is FznType.SetOfInt -> unsupportedHere("set-of-int element refs not supported")

    is FznType.Array -> unsupportedHere("nested arrays not supported")
}

internal fun exactBinary64OrNull(value: Long): Double? {
    val converted = value.toDouble()
    return converted.takeIf { BigFraction.ofDouble(it) == BigFraction.ofLong(value) }
}

internal fun FlatZincCompiler.exactFloatInteger(value: Long): Double = exactBinary64OrNull(value)
    ?: unsupportedHere("Integer literal in float arithmetic is not exactly representable in binary64")
