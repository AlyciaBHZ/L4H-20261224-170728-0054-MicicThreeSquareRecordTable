import FastRange
namespace Micic.Center
theorem ok504927232p0 : check 504927232 544 1088 17408 38758 204 5 3192576 = true := by decide +kernel
theorem ok504927232p1 : check 504927233 544 1088 17408 38759 204 8 3192576 = true := by decide +kernel
theorem win504927232 : region 504927232 511312384 :=
  spanOK (base:=466616320) (k:=504927232) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok504927232p0 ok504927232p1
end Micic.Center
