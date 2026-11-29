predicate fzn_tree(
  array[int] of int: from, array[int] of int: to, var int: r,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  if length(ns) = 0 then
    false
  else
    let { int: offset = min(index_set(ns)) } in
    r in index_set(ns) /\
    klause_tree([u - offset + 1 | u in from], [v - offset + 1 | v in to],
                r - offset + 1, array1d(ns), array1d(es))
  endif;
