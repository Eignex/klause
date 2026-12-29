predicate fzn_network_flow_cost(
  array[int, 1..2] of int: arcs, array[int] of int: balance, array[int] of int: weight,
  array[int] of var int: flow, var int: total_cost
) =
  total_cost = sum(e in index_set(flow))(weight[e] * flow[e]) /\
  forall(n in index_set(balance))(
    let {
      % A loop contributes to cost but cancels out of the incidence row.
      set of int: incident = {e | e in index_set(flow) where (arcs[e, 1] = n) != (arcs[e, 2] = n)};
    } in
    if card(incident) = 0 then
      balance[n] = 0
    else
      int_lin_eq([if arcs[e, 1] = n then 1 else -1 endif | e in incident],
                 [flow[e] | e in incident], balance[n])
    endif
  );
