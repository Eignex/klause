% Solver files shadow versioned standard redefinitions by basename.
% Array min/max remain bodyless, mapping directly to their native extrema;
% other predicates retain their decompositions. A body would override a bare
% declaration from redefinitions.mzn.

predicate bool_clause_reif(array [int] of var bool: as, array [int] of var bool: bs, var bool: b) =
  clause(as, bs ++ [b]) /\
    forall (i in index_set(as)) (as[i] -> b) /\
    forall (i in index_set(bs)) (bs[i] \/ b);

% Float array min/max are native, so each operand is one candidate of a single extremum.
predicate array_float_maximum(var float: m, array [int] of var float: x);
predicate array_float_minimum(var float: m, array [int] of var float: x);
