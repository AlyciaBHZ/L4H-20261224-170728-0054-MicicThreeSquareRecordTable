import FastRange
namespace Micic.Center
theorem ok466616320p0 : check 466616320 544 1088 17408 37246 212 5 3192576 = true := by decide +kernel
theorem ok466616320p1 : check 466616321 544 1088 17408 37245 213 8 3192576 = true := by decide +kernel
theorem win466616320 : region 466616320 473001472 :=
  spanOK (base:=466616320) (k:=466616320) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok466616320p0 ok466616320p1
end Micic.Center
