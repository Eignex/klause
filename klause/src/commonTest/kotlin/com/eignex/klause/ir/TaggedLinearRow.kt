package com.eignex.klause.ir

// A row over any mix of tagged references, such as a Boolean literal beside a real column.
internal class TaggedLinearRow(
    private val refs: IntArray,
    override val constants: LinearConstants,
    override val relation: LinearOp,
    override val activator: Int = LinearRow.ALWAYS,
) : LinearRow {
    override val size: Int get() = refs.size
    override fun ref(k: Int): Int = refs[k]
}
