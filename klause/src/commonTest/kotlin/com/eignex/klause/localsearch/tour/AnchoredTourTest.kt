package com.eignex.klause.localsearch.tour

import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class AnchoredTourTest {

    @Test
    fun `respects a pinned event time when completing a fixed tour`() {
        val program = parseFlatZinc(WAITING_TOUR)
        val arrival = program.intVarsByName.getValue("t1")
        val objective = program.intVarsByName.getValue("t2")
        val tour = assertNotNull(recognizeAnchoredTour(program.problem, objective, ExecutionControl.Never))

        val completed = assertNotNull(tour.pins(intArrayOf(0, 1, 2), program.problem.finiteIntDomains(),
            Assumptions.None.withInt(arrival, 1), ExecutionControl.Never))

        assertEquals(1L, completed.intValueOrNull(arrival))
        assertEquals(21L, completed.intValueOrNull(objective))
    }

    @Test
    fun `preserves a deduced lower bound in a completed tour`() {
        val program = parseFlatZinc(WAITING_TOUR)
        val arrival = program.intVarsByName.getValue("t1")
        val objective = program.intVarsByName.getValue("t2")
        val tour = assertNotNull(recognizeAnchoredTour(program.problem, objective, ExecutionControl.Never))

        val completed = assertNotNull(tour.pins(intArrayOf(0, 1, 2), program.problem.finiteIntDomains(),
            Assumptions.None.withTightenedMin(arrival, 13), ExecutionControl.Never))

        assertEquals(13L, completed.intValueOrNull(arrival))
    }

    @Test
    fun `declines a flattened travel lookup that can cross into the next vertex row`() {
        val program = parseFlatZinc(WAITING_TOUR.replace("var 0..19: t1", "var 20..20: t1"))
        val objective = program.intVarsByName.getValue("t2")

        val tour = recognizeAnchoredTour(program.problem, objective, ExecutionControl.Never)

        assertNull(tour)
    }
}

private val WAITING_TOUR = """
    var 1..3: n0;
    var 1..3: n1;
    var 1..3: p1;
    var 1..3: p2;
    var 2..2: r1;
    var 1..3: visit1;
    var 0..19: t1 :: output_var;
    var 0..30: t2 :: output_var;
    var 0..30: dep1;
    var 0..30: dep2;
    var 0..2: b1;
    var 0..2: b2;
    var 1..6: i1;
    var 1..6: i2;
    var 0..20: time1;
    var 0..20: time2;
    var 0..1: d1;
    var 0..1: d2;
    array[1..3] of var int: next = [n0,n1,1];
    array[1..3] of var int: prev = [3,p1,p2];
    array[1..3] of var int: rank = [1,r1,3];
    array[1..3] of var int: order = [1,visit1,3];
    array[1..3] of var int: times = [0,t1,t2];
    constraint klause_inverse_offsets(next,1,prev,1);
    constraint klause_inverse_offsets(rank,1,order,1);
    constraint array_var_int_element(p1,rank,1);
    constraint array_var_int_element(p2,rank,2);
    constraint array_var_int_element(p1,times,dep1);
    constraint array_var_int_element(p2,times,dep2);
    constraint int_div(dep1,10,b1);
    constraint int_div(dep2,10,b2);
    constraint int_lin_eq([1,2,-1],[b1,p1,i1],1);
    constraint int_lin_eq([1,2,-1],[b2,p2,i2],1);
    constraint array_int_element(i1,[1,1,0,0,0,0],time1);
    constraint array_int_element(i2,[0,0,20,1,0,0],time2);
    constraint array_int_element(p1,[0,0,1],d1);
    constraint array_int_element(p2,[0,0,1],d2);
    constraint int_lin_le([-1,1,1,1],[t1,d1,dep1,time1],0);
    constraint int_lin_le([-1,1,1,1],[t2,d2,dep2,time2],0);
    solve minimize t2;
""".trimIndent()
