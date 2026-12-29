predicate klause_edge_weight(array[int] of int: w, array[int] of var bool: es, var int: weight) =
  if length(es) = 0 then
    weight = 0
  elseif has_bounds(weight) then
    bool_lin_eq(array1d(w), array1d(es), weight)
  else
    weight = sum(e in index_set(es))(w[e] * es[e])
  endif;
