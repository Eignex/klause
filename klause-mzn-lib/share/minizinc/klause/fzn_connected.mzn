include "tree.mzn";
include "subgraph.mzn";
include "arg_max.mzn";

predicate fzn_connected(
  array[int] of int: from, array[int] of int: to,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  if length(ns) = 0 then
    false
  else
    % Only the spanning tree must be acyclic. Extra edges still need both endpoints.
    let { array[index_set(es)] of var bool: spanning } in
    subgraph(from, to, ns, es) /\
    forall(e in index_set(es))(spanning[e] -> es[e]) /\
    tree(from, to, arg_max(ns), ns, spanning)
  endif;
