include "tree.mzn";
include "klause_path_degrees.mzn";

predicate fzn_dpath(
  array[int] of int: from, array[int] of int: to, var int: source, var int: sink,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  tree(from, to, source, ns, es) /\
  klause_path_degrees(from, to, source, sink, ns, es);
