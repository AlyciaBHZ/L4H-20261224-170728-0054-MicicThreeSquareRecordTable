import FastRange
namespace Micic.Center
theorem ok536852992p0 : check 536852992 544 1088 17408 39974 198 5 3192576 = true := by decide +kernel
theorem ok536852992p1 : check 536852993 544 1088 17408 39975 198 8 3192576 = true := by decide +kernel
theorem win536852992 : region 536852992 543238144 :=
  spanOK (base:=466616320) (k:=536852992) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok536852992p0 ok536852992p1
end Micic.Center
