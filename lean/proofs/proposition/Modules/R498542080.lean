import FastRange
namespace Micic.Center
theorem ok498542080p0 : check 498542080 544 1088 17408 38510 206 5 3192576 = true := by decide +kernel
theorem ok498542080p1 : check 498542081 544 1088 17408 38511 205 8 3192576 = true := by decide +kernel
theorem win498542080 : region 498542080 504927232 :=
  spanOK (base:=466616320) (k:=498542080) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok498542080p0 ok498542080p1
end Micic.Center
