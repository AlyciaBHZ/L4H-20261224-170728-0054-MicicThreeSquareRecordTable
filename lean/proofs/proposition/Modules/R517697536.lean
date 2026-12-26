import FastRange
namespace Micic.Center
theorem ok517697536p0 : check 517697536 544 1088 17408 39250 201 5 3192576 = true := by decide +kernel
theorem ok517697536p1 : check 517697537 544 1088 17408 39249 202 8 3192576 = true := by decide +kernel
theorem win517697536 : region 517697536 524082688 :=
  spanOK (base:=466616320) (k:=517697536) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok517697536p0 ok517697536p1
end Micic.Center
