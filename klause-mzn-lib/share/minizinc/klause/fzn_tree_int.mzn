predicate fzn_tree(
  int: N, int: E, array[int] of int: from, array[int] of int: to, var int: r,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  r in 1..N /\ klause_tree(from, to, r, ns, es);
