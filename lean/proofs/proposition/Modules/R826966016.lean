import FastRange
namespace Micic.Center
theorem ok826966016p0 : check 826966016 640 1280 24576 49634 198 5 3682304 = true := by decide +kernel
theorem ok826966016p1 : check 826966017 640 1280 24576 49633 199 8 3682304 = true := by decide +kernel
theorem win826966016 : region 826966016 834330624 :=
  spanOK (base:=620756992) (k:=826966016) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok826966016p0 ok826966016p1
end Micic.Center
