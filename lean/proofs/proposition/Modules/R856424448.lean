import FastRange
namespace Micic.Center
theorem ok856424448p0 : check 856424448 640 1280 24576 50516 195 5 3682304 = true := by decide +kernel
theorem ok856424448p1 : check 856424449 640 1280 24576 50515 196 8 3682304 = true := by decide +kernel
theorem win856424448 : region 856424448 863789056 :=
  spanOK (base:=620756992) (k:=856424448) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok856424448p0 ok856424448p1
end Micic.Center
