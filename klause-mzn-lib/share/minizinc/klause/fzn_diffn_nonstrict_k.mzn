predicate klause_diffn_nonstrict_k(int: dimensions, array[int] of var int: origins,
                            array[int] of var int: lengths);

predicate fzn_diffn_nonstrict_k(array[int, int] of var int: box_posn,
                         array[int, int] of var int: box_size) =
    let {
        int: boxes = card(index_set_1of2(box_posn));
        int: dimensions = card(index_set_2of2(box_posn));
    } in
    if boxes < 2 then true
    elseif dimensions = 0 then false
    else klause_diffn_nonstrict_k(dimensions, array1d(box_posn), array1d(box_size))
    endif;
