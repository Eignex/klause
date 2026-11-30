include "disjunctive.mzn";

set of int: Jobs = 1..8;
array[Jobs] of int: weight = [3, 5, 7, 4, 6, 3, 4, 8];
array[Jobs] of int: duration = [1000 * weight[j] | j in Jobs];
array[Jobs] of int: transfer = [2000, 4000, 1000, 3000, 4000, 2000, 1000, 3000];
array[Jobs] of var 0..1000000: start;
array[Jobs] of var 0..1000000: ready;

constraint disjunctive(start, duration);
constraint forall (j in Jobs) (ready[j] >= start[j] + duration[j] + transfer[j]);
solve minimize sum (j in Jobs) (weight[j] * ready[j]);
