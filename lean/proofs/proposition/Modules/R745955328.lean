import FastRange
namespace Micic.Center
theorem ok745955328p0 : check 745955328 640 1280 24576 47122 209 5 3682304 = true := by decide +kernel
theorem ok745955328p1 : check 745955329 640 1280 24576 47121 210 8 3682304 = true := by decide +kernel
theorem win745955328 : region 745955328 753319936 :=
  spanOK (base:=620756992) (k:=745955328) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok745955328p0 ok745955328p1
end Micic.Center
