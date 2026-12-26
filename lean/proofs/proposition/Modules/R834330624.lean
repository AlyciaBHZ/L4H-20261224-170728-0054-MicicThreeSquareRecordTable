import FastRange
namespace Micic.Center
theorem ok834330624p0 : check 834330624 640 1280 24576 49856 198 5 3682304 = true := by decide +kernel
theorem ok834330624p1 : check 834330625 640 1280 24576 49855 198 8 3682304 = true := by decide +kernel
theorem win834330624 : region 834330624 841695232 :=
  spanOK (base:=620756992) (k:=834330624) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok834330624p0 ok834330624p1
end Micic.Center
