package com.eignex.klause.solver.source

// One way an option is used: the scope that accepts it, and for a plain field the edit it makes.
internal interface ExecutionOptionUse<in T> {
    val scope: ExecutionOptionScope
}

// A params type whose fields options set.
internal class ExecutionOptionTarget<P>(val scope: ExecutionOptionScope) {
    // `check` rejects a value when a plan reads the option, `edit` writes it to each params object the plan builds.
    fun <T> sets(check: ((T) -> Unit)? = null, edit: P.(T) -> P): ExecutionOptionUse<T> =
        ExecutionOptionEdit(this, check, edit)
}

internal class ExecutionOptionEdit<P, in T>(
    val target: ExecutionOptionTarget<P>,
    val check: ((T) -> Unit)?,
    val edit: P.(T) -> P,
) : ExecutionOptionUse<T> {
    override val scope: ExecutionOptionScope get() = target.scope
}

// The edit the set options make to `target`, or null when none is set. Reads every option it may apply; one used in
// the scope `except` stays unread, so `finish` still rejects it.
internal fun <P> ExecutionOptionReader.edit(
    target: ExecutionOptionTarget<P>,
    except: ExecutionOptionScope? = null,
): ((P) -> P)? {
    val edits = ExecutionOption.entries
        .filter { except == null || except !in it.scopes }
        .mapNotNull { bound(it, target) }
    if (edits.isEmpty()) return null
    return { base -> edits.fold(base) { params, edit -> edit(params) } }
}

private fun <P, T> ExecutionOptionReader.bound(
    option: ExecutionOption<T>,
    target: ExecutionOptionTarget<P>,
): ((P) -> P)? {
    val use = option.editOf(target) ?: return null
    val value = this[option] ?: return null
    use.check?.invoke(value)
    return { params -> use.edit(params, value) }
}
