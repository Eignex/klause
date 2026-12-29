include "tree.mzn";
include "klause_path_degrees.mzn";

predicate fzn_dpath(
  int: N, int: E, array[int] of int: from, array[int] of int: to, var int: source, var int: sink,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  tree(N, E, from, to, source, ns, es) /\
  klause_path_degrees(from, to, source, sink, ns, es);
