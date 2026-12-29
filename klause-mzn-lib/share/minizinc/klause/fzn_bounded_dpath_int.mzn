include "path.mzn";
include "klause_edge_weight.mzn";

predicate fzn_bounded_dpath(
  int: N, int: E, array[int] of int: from, array[int] of int: to, array[int] of int: w,
  var int: source, var int: sink, array[int] of var bool: ns, array[int] of var bool: es,
  var int: weight_bound
) =
  dpath(N, E, from, to, source, sink, ns, es) /\
  klause_edge_weight(w, es, weight_bound);
