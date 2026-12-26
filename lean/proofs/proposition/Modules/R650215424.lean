import FastRange
namespace Micic.Center
theorem ok650215424p0 : check 650215424 640 1280 24576 43968 224 5 3682304 = true := by decide +kernel
theorem ok650215424p1 : check 650215425 640 1280 24576 43969 224 8 3682304 = true := by decide +kernel
theorem win650215424 : region 650215424 657580032 :=
  spanOK (base:=620756992) (k:=650215424) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok650215424p0 ok650215424p1
end Micic.Center
