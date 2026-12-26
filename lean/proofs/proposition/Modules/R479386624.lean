import FastRange
namespace Micic.Center
theorem ok479386624p0 : check 479386624 544 1088 17408 37756 210 5 3192576 = true := by decide +kernel
theorem ok479386624p1 : check 479386625 544 1088 17408 37757 209 8 3192576 = true := by decide +kernel
theorem win479386624 : region 479386624 485771776 :=
  spanOK (base:=466616320) (k:=479386624) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok479386624p0 ok479386624p1
end Micic.Center
