import FastRange
namespace Micic.Center
theorem ok530467840p0 : check 530467840 544 1088 17408 39734 199 5 3192576 = true := by decide +kernel
theorem ok530467840p1 : check 530467841 544 1088 17408 39735 199 8 3192576 = true := by decide +kernel
theorem win530467840 : region 530467840 536852992 :=
  spanOK (base:=466616320) (k:=530467840) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok530467840p0 ok530467840p1
end Micic.Center
