include "tree.mzn";
include "arg_max.mzn";
include "klause_edge_weight.mzn";

predicate fzn_steiner(
  int: N, int: E, array[int] of int: from, array[int] of int: to, array[int] of int: w,
  array[int] of var bool: ns, array[int] of var bool: es, var int: weight_bound
) =
  if N = 0 then
    false
  else
    tree(N, E, from, to, arg_max(ns), ns, es) /\
    klause_edge_weight(w, es, weight_bound)
  endif;
