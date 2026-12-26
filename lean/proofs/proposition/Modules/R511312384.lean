import FastRange
namespace Micic.Center
theorem ok511312384p0 : check 511312384 544 1088 17408 39004 203 5 3192576 = true := by decide +kernel
theorem ok511312384p1 : check 511312385 544 1088 17408 39005 203 8 3192576 = true := by decide +kernel
theorem win511312384 : region 511312384 517697536 :=
  spanOK (base:=466616320) (k:=511312384) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok511312384p0 ok511312384p1
end Micic.Center
