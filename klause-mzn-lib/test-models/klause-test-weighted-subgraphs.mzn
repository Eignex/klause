include "globals.mzn";

array[1..3] of int: from = [1, 2, 3];
array[1..3] of int: to = [2, 3, 1];
array[1..3] of int: weight = [4, -1, 2];
array[1..3] of var bool: ns;
array[1..3] of var bool: es;

% The selected graph contains a cycle. Its path and tree certificates do not.
constraint connected(from, to, ns, es);
constraint forall(e in 1..3)(es[e]);

array[1..3] of var bool: path_edges;
var -1..6: cost;
constraint bounded_dpath(from, to, weight, 1, 3, ns, path_edges, cost);
constraint dag(from, to, ns, path_edges);
constraint network_flow_cost([|1, 2 | 2, 3 | 3, 1|], [1, 0, -1], weight,
                             [bool2int(e) | e in path_edges], cost);

array[1..3] of var bool: subtree;
array[1..3] of var bool: branches;
constraint steiner(3, 3, from, to, weight, subtree, branches, -1);
constraint bounded_dpath(3, 3, from, to, weight, 2, 3, subtree, branches, -1);

solve satisfy;
