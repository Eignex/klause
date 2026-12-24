package com.eignex.klause.solver.source

// The edit each option of `scope` makes to the params type `P`, listed by `declare`. Every option of the scope needs
// exactly one edit, so an option without one fails here instead of doing nothing.
internal class ExecutionOptionEdits<P>(
    private val scope: ExecutionOptionScope,
    declare: ExecutionOptionEdits<P>.() -> Unit,
) {
    private val declared = linkedMapOf<String, Edit<P, *>>()

    // In option declaration order, whatever the order of the list.
    private val edits: List<Edit<P, *>>

    init {
        declare()
        val unmatched = declared.toMutableMap()
        edits = scope.keys.map { id -> checkNotNull(unmatched.remove(id)) { "option `$id` has no $scope edit" } }
        check(unmatched.isEmpty()) { "options outside $scope have an edit: ${unmatched.keys}" }
    }

    // Declares the field this option writes. `validate` rejects a value when a plan reads the option.
    fun <T> ExecutionOption<T>.sets(validate: ((T) -> Unit)? = null, edit: P.(T) -> P) {
        check(declared.put(id, Edit(this, validate, edit)) == null) { "option `$id` has two $scope edits" }
    }

    // The edit the set options of `reader` make, or null when none is set. An option that is also in `except` stays
    // unread, so `finish` still rejects it.
    fun read(reader: ExecutionOptionReader, except: ExecutionOptionScope? = null): ((P) -> P)? {
        val set = edits.filter { except == null || except !in it.option.scopes }.mapNotNull { it.read(reader) }
        if (set.isEmpty()) return null
        return { base -> set.fold(base) { params, edit -> edit(params) } }
    }

    private class Edit<P, T>(
        val option: ExecutionOption<T>,
        private val validate: ((T) -> Unit)?,
        private val edit: P.(T) -> P,
    ) {
        fun read(reader: ExecutionOptionReader): ((P) -> P)? {
            val value = reader[option] ?: return null
            validate?.invoke(value)
            return { params -> params.edit(value) }
        }
    }
}
