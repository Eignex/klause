include "globals.mzn";

array[1..3] of var opt 0..2: start;
array[1..3] of var 2..3: duration;
constraint occurs(start[1]) /\ occurs(start[2]);
constraint disjunctive(start, duration);
solve satisfy;
