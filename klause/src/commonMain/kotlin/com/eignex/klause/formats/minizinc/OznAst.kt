package com.eignex.klause.formats.minizinc

internal sealed interface OznType {
    data object Any : OznType
    data object Bottom : OznType
    data object Int : OznType
    data object Float : OznType
    data object Bool : OznType
    data object String : OznType
    data class Set(val element: OznType) : OznType
    data class Array(
        val element: OznType,
        val rank: kotlin.Int? = null,
        val rankVar: kotlin.String? = null,
    ) : OznType
    data class Opt(val inner: OznType) : OznType
    data class TypeVar(val name: kotlin.String, val allowOpt: Boolean = false) : OznType
    data class Domain(val expr: OznExpr) : OznType
}

internal data class OznParam(val name: String, val type: OznType)

internal sealed interface OznItem {
    data class VarDecl(
        val name: String,
        val initializer: OznExpr?,
        val type: OznType = OznType.Any,
    ) : OznItem
    data class FunDecl(
        val name: String,
        val params: List<OznParam>,
        val body: OznExpr?,
        val returnType: OznType = OznType.Any,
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
