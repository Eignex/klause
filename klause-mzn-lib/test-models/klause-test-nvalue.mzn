include "nvalue.mzn";

array[1..3] of var {1, 8}: group;
var 0..3: count_groups;
var bool: empty_has_value = nvalue(1, []);
constraint nvalue(count_groups, group);
constraint group[1] != group[2];
constraint nvalue(0, []);
solve satisfy;
