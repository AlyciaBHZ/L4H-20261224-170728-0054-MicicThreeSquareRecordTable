import FastRange
namespace Micic.Center
theorem ok473001472p0 : check 473001472 544 1088 17408 37502 211 5 3192576 = true := by decide +kernel
theorem ok473001472p1 : check 473001473 544 1088 17408 37503 211 8 3192576 = true := by decide +kernel
theorem win473001472 : region 473001472 479386624 :=
  spanOK (base:=466616320) (k:=473001472) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok473001472p0 ok473001472p1
end Micic.Center
