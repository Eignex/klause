% Tree connectivity excludes detached cycles. The degrees orient the tree from source to sink.
predicate klause_path_degrees(
  array[int] of int: from, array[int] of int: to, var int: source, var int: sink,
  array[int] of var bool: ns, array[int] of var bool: es
) =
  sink in index_set(ns) /\
  forall(n in index_set(ns))(
    sum(e in index_set(es) where to[e] = n)(es[e]) + bool2int(n = source) = bool2int(ns[n]) /\
    sum(e in index_set(es) where from[e] = n)(es[e]) + bool2int(n = sink) = bool2int(ns[n])
  );
