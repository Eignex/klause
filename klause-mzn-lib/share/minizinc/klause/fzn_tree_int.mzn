predicate fzn_tree(
  int: N, int: E, array[int] of int: from, array[int] of int: to, var int: r,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  let {
    set of int: valid = {e | e in 1..E where from[e] in 1..N /\ to[e] in 1..N};
  } in
  r in 1..N /\
  forall(e in 1..E diff valid)(not es[e]) /\
  klause_tree([from[e] | e in valid], [to[e] | e in valid], r, ns, [es[e] | e in valid]);
