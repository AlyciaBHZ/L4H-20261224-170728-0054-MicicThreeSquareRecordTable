import FastRange
namespace Micic.Center
theorem ok524082688p0 : check 524082688 544 1088 17408 39492 201 5 3192576 = true := by decide +kernel
theorem ok524082688p1 : check 524082689 544 1088 17408 39493 200 8 3192576 = true := by decide +kernel
theorem win524082688 : region 524082688 530467840 :=
  spanOK (base:=466616320) (k:=524082688) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok524082688p0 ok524082688p1
end Micic.Center
