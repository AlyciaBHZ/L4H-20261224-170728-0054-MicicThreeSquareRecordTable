import FastRange
namespace Micic.Center
theorem ok492156928p0 : check 492156928 544 1088 17408 38260 207 5 3192576 = true := by decide +kernel
theorem ok492156928p1 : check 492156929 544 1088 17408 38261 207 8 3192576 = true := by decide +kernel
theorem win492156928 : region 492156928 498542080 :=
  spanOK (base:=466616320) (k:=492156928) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok492156928p0 ok492156928p1
end Micic.Center
