predicate fzn_dag(
  array[int] of int: from, array[int] of int: to,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  let { array[index_set(ns)] of var 0..length(ns) - 1: rank } in
  forall(n in index_set(ns))(not ns[n] -> rank[n] = 0) /\
  forall(e in index_set(es))(es[e] -> rank[from[e]] < rank[to[e]]);
