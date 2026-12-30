package com.eignex.klause.formats.minizinc

internal enum class OznParamKind {
    ANY,
    INT,
    FLOAT,
    BOOL,
    STRING,
    SET,
    ARRAY,
}

internal data class OznParam(val name: String, val kind: OznParamKind, val isOpt: Boolean = false)

// A declared type is not retained for variables: the evaluator drives everything off the initializer.
internal sealed interface OznItem {
    data class VarDecl(val name: String, val initializer: OznExpr?) : OznItem
    data class FunDecl(
        val name: String,
        val params: List<OznParam>,
        val body: OznExpr?,
        val returnKind: OznParamKind = OznParamKind.ANY,
    ) : OznItem
    data class Output(val items: List<OznExpr>) : OznItem
}

internal sealed interface OznExpr {
    data class IntLit(val value: Long) : OznExpr
    data class FloatLit(val value: Double) : OznExpr
    data class BoolLit(val value: Boolean) : OznExpr
    data class StringLit(val value: String) : OznExpr
    data object AbsentLit : OznExpr
    data class Ident(val name: String) : OznExpr
    data class Range(val lo: OznExpr, val hi: OznExpr) : OznExpr

    data class ArrayLit(val elements: List<OznExpr>) : OznExpr
    data class IndexedArrayLit(val entries: List<Pair<List<OznExpr>, OznExpr>>) : OznExpr

    data class SetLit(val elements: List<OznExpr>) : OznExpr

    data class Comprehension(
        val body: OznExpr,
        val generators: List<Generator>,
        val isSet: Boolean,
        val indices: List<OznExpr> = emptyList(),
    ) : OznExpr

    data class Generator(val names: List<String>, val source: OznExpr, val where: OznExpr?)

    data class Call(val name: String, val args: List<OznExpr>) : OznExpr

    data class Subscript(val target: OznExpr, val indices: List<OznExpr>) : OznExpr
    data class Unary(val op: String, val operand: OznExpr) : OznExpr
    data class Binary(val op: String, val left: OznExpr, val right: OznExpr) : OznExpr

    data class If(val branches: List<Pair<OznExpr, OznExpr>>, val elseExpr: OznExpr) : OznExpr

    data class Let(val decls: List<OznItem.VarDecl>, val body: OznExpr) : OznExpr
}
