package com.eignex.klause.util

// Evaluates a source graph bottom-up on an explicit stack, so its depth cannot exhaust the call stack.
// `combine` receives the operand values in order. The receiver keeps every finished value, which lets
// shared nodes and later roots reuse them.
internal inline fun <N, V> MutableMap<N, V>.postOrder(
    root: N,
    step: () -> Unit,
    children: (N) -> List<N>,
    combine: (N, List<V>) -> V,
): V = postOrder(root, { it }, step, children, combine)

internal inline fun <K, N, V> MutableMap<K, V>.postOrder(
    root: N,
    key: (N) -> K,
    step: () -> Unit,
    children: (N) -> List<N>,
    combine: (N, List<V>) -> V,
): V {
    val work = ArrayDeque<Pair<N, Boolean>>()
    work.addLast(root to false)
    while (work.isNotEmpty()) {
        step()
        val (node, ready) = work.removeLast()
        val nodeKey = key(node)
        if (nodeKey in this) continue
        val operands = children(node)
        if (!ready && operands.isNotEmpty()) {
            work.addLast(node to true)
            for (operand in operands.asReversed()) work.addLast(operand to false)
            continue
        }
        this[nodeKey] = combine(node, operands.map { getValue(key(it)) })
    }
    return getValue(key(root))
}

// The same walk for a single root.
internal inline fun <N, V> foldGraph(
    root: N,
    step: () -> Unit,
    children: (N) -> List<N>,
    combine: (N, List<V>) -> V,
): V = HashMap<N, V>().postOrder(root, step, children, combine)

// The same walk for trees whose occurrences must be evaluated separately.
internal inline fun <N, V> foldTree(
    root: N,
    step: () -> Unit,
    children: (N) -> List<N>,
    combine: (N, List<V>) -> V,
): V {
    val work = ArrayDeque<Pair<N, Boolean>>()
    val values = ArrayDeque<V>()
    work.addLast(root to false)
    while (work.isNotEmpty()) {
        step()
        val (node, ready) = work.removeLast()
        val operands = children(node)
        if (!ready && operands.isNotEmpty()) {
            work.addLast(node to true)
            for (operand in operands.asReversed()) work.addLast(operand to false)
            continue
        }
        values.addLast(combine(node, List(operands.size) { values.removeLast() }.reversed()))
    }
    return values.single()
}
